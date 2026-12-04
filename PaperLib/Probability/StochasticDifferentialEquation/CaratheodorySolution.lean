module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Control.ExitTimeVerification
public import PaperLib.Probability.Martingale.DoobMeyer.CadlagModification
public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.DriftShift
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Process.Predictable

/-!
# Multidimensional Carathéodory SDEs, Weak Monotonicity, and Girsanov Control Transfer

This module defines canonical shared carriers and regularity predicates for multidimensional Itô
stochastic differential equations on a finite horizon $[0, T]$ with Carathéodory coefficients,
local weak monotonicity (Osgood moduli), coercive $C^2$ Lyapunov bounds, and predictable $L^2$
drift controls, and proves under standard Lean axioms:

1. Measurability of continuous sample-path extraction into $C([0, T], \mathbb{R}^m)$ on a
   usual-conditions filtration (`measurable_continuousPathOnIcc`).
2. Multidimensional Girsanov drift-shift transfer
   (`IsCaratheodoryStrongSDE.toControlled_of_girsanov`) converting a strong SDE solution driven by
   the Girsanov-shifted Brownian motion $B_t + \int_0^{t \wedge T} v(s)\,\mathrm{d}s$ under the
   equivalent Girsanov measure into a strong controlled SDE solution on the original probability
   space.
3. Exact zero-coefficient base-case solvability (`isCaratheodoryStrongSDE_const_of_zero`) and a
   finite-time blowup sharpness counterexample (`not_exists_caratheodoryStrongSDE_quadratic_blowup`)
   refuting global solvability when the coercive Lyapunov bound is omitted.

## Main declarations

* `ProbabilityTheory.sdeMatVec`, `ProbabilityTheory.sdeFrobeniusSq`
* `ProbabilityTheory.IsCaratheodoryCoeff`, `ProbabilityTheory.caratheodoryBallSup`
* `ProbabilityTheory.HasLocalWeakMonotonicity`, `ProbabilityTheory.HasCoerciveLyapunovBound`
* `ProbabilityTheory.IsBoundedPredictableControl`
* `ProbabilityTheory.IsCaratheodoryStrongSDE`, `ProbabilityTheory.IsControlledCaratheodorySDE`
* `ProbabilityTheory.continuousPathOnIcc`, `ProbabilityTheory.measurable_continuousPathOnIcc`
* `ProbabilityTheory.IsCaratheodoryStrongSDE.toControlled_of_girsanov`
* `ProbabilityTheory.isCaratheodoryStrongSDE_const_of_zero`
* `ProbabilityTheory.not_exists_caratheodoryStrongSDE_quadratic_blowup`
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology TauCeti TauCeti.Probability
open PaperLib.MeasureTheory.Filtration
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Matrix–Vector Action, Frobenius Norm Squared, and Carathéodory Hypotheses -/

/-- Matrix–vector action $A \cdot v \in \mathbb{R}^d$ of a $d \times m$ real matrix on
`EuclideanSpace ℝ (Fin m)`. -/
def sdeMatVec {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A.mulVec v.ofLp)

lemma sdeMatVec_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    sdeMatVec A v = WithLp.toLp 2 (A.mulVec v.ofLp) := by rfl

@[simp]
lemma sdeMatVec_apply {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin d) :
    sdeMatVec A v i = ∑ j : Fin m, A i j * v j := by
  simp [sdeMatVec, Matrix.mulVec, dotProduct]

/-- Squared Hilbert–Schmidt (Frobenius) norm $\sum_{i, j} A_{ij}^2$ of a $d \times m$ real
matrix. -/
def sdeFrobeniusSq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin m, (A i j) ^ 2

lemma sdeFrobeniusSq_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    sdeFrobeniusSq A = ∑ i : Fin d, ∑ j : Fin m, (A i j) ^ 2 := by rfl

@[simp]
lemma sdeFrobeniusSq_zero {d m : ℕ} : sdeFrobeniusSq (0 : Matrix (Fin d) (Fin m) ℝ) = 0 := by
  simp [sdeFrobeniusSq]

lemma sdeFrobeniusSq_nonneg {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) : 0 ≤ sdeFrobeniusSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma continuous_sdeFrobeniusSq {d m : ℕ} : Continuous (sdeFrobeniusSq (d := d) (m := m)) := by
  unfold sdeFrobeniusSq
  refine continuous_finsetSum _ fun i _ ↦ ?_
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_apply j).comp (continuous_apply i)).pow 2

lemma norm_sdeMatVec_sq_le {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖sdeMatVec A v‖ ^ 2 ≤ sdeFrobeniusSq A * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sdeFrobeniusSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, sdeMatVec_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v j)

/-- Carathéodory regularity of time-dependent SDE coefficients $(b, \sigma)$ on $[0, T]$: joint
Borel measurability on $\mathbb{R}_{\ge 0} \times \mathbb{R}^d$ and continuity in
$x \in \mathbb{R}^d$ for each $t \in [0, T]$. -/
structure IsCaratheodoryCoeff {d m : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) : Prop where
  /-- Joint Borel measurability of the drift $b$. -/
  measurable_b : Measurable (Function.uncurry b)
  /-- Joint Borel measurability of the dispersion $\sigma$. -/
  measurable_sigma : Measurable (Function.uncurry σ)
  /-- Spatial continuity of $b(t, \cdot)$ for $t \le T$. -/
  continuous_b : ∀ t ≤ T, Continuous (b t)
  /-- Spatial continuity of $\sigma(t, \cdot)$ for $t \le T$. -/
  continuous_sigma : ∀ t ≤ T, Continuous (σ t)

@[simp]
lemma isCaratheodoryCoeff_iff {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ} :
    IsCaratheodoryCoeff T b σ ↔
      Measurable (Function.uncurry b) ∧
      Measurable (Function.uncurry σ) ∧
      (∀ t ≤ T, Continuous (b t)) ∧
      (∀ t ≤ T, Continuous (σ t)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Supremum $\sup_{\|x\| \le R} (\|b(s, x)\| + \|\sigma(s, x)\|_{\mathrm{HS}}^2)$ over the closed
Euclidean ball of radius $R$. -/
noncomputable def caratheodoryBallSup {d m : ℕ}
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (R : ℝ) (s : ℝ≥0) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖b s x‖ + sdeFrobeniusSq (σ s x)) ''
    Metric.closedBall 0 R)

lemma caratheodoryBallSup_def {d m : ℕ}
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (R : ℝ) (s : ℝ≥0) :
    caratheodoryBallSup b σ R s =
      sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖b s x‖ + sdeFrobeniusSq (σ s x)) ''
        Metric.closedBall 0 R) := by rfl

lemma le_caratheodoryBallSup {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} {s : ℝ≥0} (hs : s ≤ T)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖b s x‖ + sdeFrobeniusSq (σ s x) ≤ caratheodoryBallSup b σ R s := by
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖b s y‖ + sdeFrobeniusSq (σ s y)) :=
    (hreg.continuous_b s hs).norm.add (continuous_sdeFrobeniusSq.comp (hreg.continuous_sigma s hs))
  have hbdd : BddAbove
      ((fun y : EuclideanSpace ℝ (Fin d) ↦ ‖b s y‖ + sdeFrobeniusSq (σ s y)) ''
        Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).image hc |>.bddAbove
  exact le_csSup hbdd ⟨x, by simpa [Metric.mem_closedBall] using hx, rfl⟩

/-- Local weak monotonicity on balls $\|x\| \vee \|y\| \le R$ for $\|x - y\| \le \varepsilon_0$
($0 < \varepsilon_0 < 1$) with nonnegative integrable weight $g$ on $[0, T]$ and continuous
monotone Osgood moduli $\eta_R : [0, 1) \to \mathbb{R}_{\ge 0}$ satisfying $\eta_R(0) = 0$ and
$\int_{0^+} \eta_R(u)^{-1}\,\mathrm{d}u = +\infty$. -/
structure HasLocalWeakMonotonicity {d m : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (g : ℝ≥0 → ℝ) (ε₀ : ℝ) (ηMod : ℝ → ℝ → ℝ) : Prop where
  /-- Nonnegativity of the time weight $g$ on $[0, T]$. -/
  g_nonneg : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, 0 ≤ g s
  /-- Integrability of $g$ on $[0, T]$. -/
  integrable_g : IntegrableOn g (Set.Icc 0 T) nnvolume
  /-- Threshold $\varepsilon_0 \in (0, 1)$. -/
  eps0_mem : ε₀ ∈ Set.Ioo (0 : ℝ) 1
  /-- Continuity of $\eta_R$ on $[0, 1)$ for every $R > 0$. -/
  continuousOn_eta : ∀ R : ℝ, 0 < R → ContinuousOn (ηMod R) (Set.Ico 0 1)
  /-- Monotonicity of $\eta_R$ on $[0, 1)$ for every $R > 0$. -/
  monotoneOn_eta : ∀ R : ℝ, 0 < R → MonotoneOn (ηMod R) (Set.Ico 0 1)
  /-- Nonnegativity of $\eta_R$ on $[0, 1)$ for every $R > 0$. -/
  eta_nonneg : ∀ R : ℝ, 0 < R → ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ ηMod R u
  /-- Vanishing at the origin $\eta_R(0) = 0$ for every $R > 0$. -/
  eta_zero : ∀ R : ℝ, 0 < R → ηMod R 0 = 0
  /-- Osgood divergence $\int_0^a \eta_R(u)^{-1}\,\mathrm{d}u = \infty$ for $a \in (0, 1)$. -/
  lintegral_inv_eta_top : ∀ R : ℝ, 0 < R → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
    ∫⁻ u in Set.Ioo 0 a, (ENNReal.ofReal (ηMod R u))⁻¹ = ⊤
  /-- Coupled drift–dispersion monotonicity bound on balls. -/
  weak_monotone : ∀ R : ℝ, 0 < R → ∀ x y : EuclideanSpace ℝ (Fin d),
    max ‖x‖ ‖y‖ ≤ R → ‖x - y‖ ≤ ε₀ → ∀ s ∈ Set.Icc (0 : ℝ≥0) T,
      (2 : ℝ) * inner ℝ (x - y) (b s x - b s y) + sdeFrobeniusSq (σ s x - σ s y) ≤
        g s * ηMod R (‖x - y‖ ^ 2)

@[simp]
lemma hasLocalWeakMonotonicity_iff {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {g : ℝ≥0 → ℝ} {ε₀ : ℝ} {ηMod : ℝ → ℝ → ℝ} :
    HasLocalWeakMonotonicity T b σ g ε₀ ηMod ↔
      (∀ s ∈ Set.Icc (0 : ℝ≥0) T, 0 ≤ g s) ∧
      IntegrableOn g (Set.Icc 0 T) nnvolume ∧
      ε₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ R : ℝ, 0 < R → ContinuousOn (ηMod R) (Set.Ico 0 1)) ∧
      (∀ R : ℝ, 0 < R → MonotoneOn (ηMod R) (Set.Ico 0 1)) ∧
      (∀ R : ℝ, 0 < R → ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ ηMod R u) ∧
      (∀ R : ℝ, 0 < R → ηMod R 0 = 0) ∧
      (∀ R : ℝ, 0 < R → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        ∫⁻ u in Set.Ioo 0 a, (ENNReal.ofReal (ηMod R u))⁻¹ = ⊤) ∧
      (∀ R : ℝ, 0 < R → ∀ x y : EuclideanSpace ℝ (Fin d),
        max ‖x‖ ‖y‖ ≤ R → ‖x - y‖ ≤ ε₀ → ∀ s ∈ Set.Icc (0 : ℝ≥0) T,
          (2 : ℝ) * inner ℝ (x - y) (b s x - b s y) + sdeFrobeniusSq (σ s x - σ s y) ≤
            g s * ηMod R (‖x - y‖ ^ 2)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- Coercive $C^2$ non-explosion Lyapunov bound for the Itô generator
$\langle b(s, x), \nabla V(x) \rangle + \frac{1}{2} \mathrm{trace}(\nabla^2 V(x) \sigma \sigma^T)
\le f(s)(1 + \gamma(V(x)))$ with $\int_0^\infty (\gamma(r) + 1)^{-1}\,\mathrm{d}r = +\infty$. -/
structure HasCoerciveLyapunovBound {d m : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (f : ℝ≥0 → ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ → ℝ) : Prop where
  /-- Nonnegativity of $f$ on $[0, T]$. -/
  f_nonneg : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, 0 ≤ f s
  /-- Integrability of $f$ on $[0, T]$. -/
  integrable_f : IntegrableOn f (Set.Icc 0 T) nnvolume
  /-- $C^2$ regularity of $V$ on $\mathbb{R}^d$. -/
  contDiff_V : ContDiff ℝ 2 V
  /-- Nonnegativity of $V$. -/
  V_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ V x
  /-- Coercivity $\lim_{\|x\| \to \infty} V(x) = +\infty$. -/
  tendsto_V_cobounded : Tendsto V (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop
  /-- Continuity of $\gamma$ on $[0, \infty)$. -/
  continuousOn_gamma : ContinuousOn γ (Set.Ici 0)
  /-- Monotonicity of $\gamma$ on $[0, \infty)$. -/
  monotoneOn_gamma : MonotoneOn γ (Set.Ici 0)
  /-- Nonnegativity of $\gamma$ on $[0, \infty)$. -/
  gamma_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ γ r
  /-- Divergence $\int_0^\infty (\gamma(r) + 1)^{-1}\,\mathrm{d}r = +\infty$. -/
  tendsto_integral_inv_gamma :
    Tendsto (fun y : ℝ ↦ ∫ r in (0 : ℝ)..y, (γ r + 1)⁻¹) atTop atTop
  /-- Generator bound on $[0, T] \times \mathbb{R}^d$. -/
  generator_le : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ x : EuclideanSpace ℝ (Fin d),
    inner ℝ (b s x) (gradient V x) +
      (1 / 2 : ℝ) * Matrix.trace (hessianMatrix V x * σ s x * (σ s x).transpose) ≤
        f s * (1 + γ (V x))

@[simp]
lemma hasCoerciveLyapunovBound_iff {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {f : ℝ≥0 → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ} :
    HasCoerciveLyapunovBound T b σ f V γ ↔
      (∀ s ∈ Set.Icc (0 : ℝ≥0) T, 0 ≤ f s) ∧
      IntegrableOn f (Set.Icc 0 T) nnvolume ∧
      ContDiff ℝ 2 V ∧
      (∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ V x) ∧
      Tendsto V (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop ∧
      ContinuousOn γ (Set.Ici 0) ∧
      MonotoneOn γ (Set.Ici 0) ∧
      (∀ r : ℝ, 0 ≤ r → 0 ≤ γ r) ∧
      Tendsto (fun y : ℝ ↦ ∫ r in (0 : ℝ)..y, (γ r + 1)⁻¹) atTop atTop ∧
      (∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ x : EuclideanSpace ℝ (Fin d),
        inner ℝ (b s x) (gradient V x) +
          (1 / 2 : ℝ) * Matrix.trace (hessianMatrix V x * σ s x * (σ s x).transpose) ≤
            f s * (1 + γ (V x))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
     ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-! ### 2. Predictable Controls, Strong SDE Solutions, and Continuous Path Extraction -/

/-- Predictable $\mathbb{R}^m$-valued control on $[0, T]$ with almost-sure $L^2$ energy bounded by
$N$. -/
structure IsBoundedPredictableControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (m : ℕ) (T : ℝ≥0) (N : ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Coordinatewise strong predictability with respect to $\mathcal{F}$. -/
  isStronglyPredictable : ∀ k : Fin m, IsStronglyPredictable ℱ (fun t ω ↦ v t ω k)
  /-- Almost-sure pathwise $L^2([0, T])$ membership. -/
  ae_memLp : ∀ᵐ ω ∂P, MemLp (fun s ↦ v s ω) 2 (nnvolume.restrict (Set.Icc 0 T))
  /-- Almost-sure energy bound $\int_0^T \|v(s, \omega)\|^2\,\mathrm{d}s \le N$. -/
  ae_energy_le : ∀ᵐ ω ∂P, ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume ≤ N

@[simp]
lemma isBoundedPredictableControl_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ} {T : ℝ≥0} {N : ℝ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} :
    IsBoundedPredictableControl ℱ P m T N v ↔
      (∀ k : Fin m, IsStronglyPredictable ℱ (fun t ω ↦ v t ω k)) ∧
      (∀ᵐ ω ∂P, MemLp (fun s ↦ v s ω) 2 (nnvolume.restrict (Set.Icc 0 T))) ∧
      (∀ᵐ ω ∂P, ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume ≤ N) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Strong solution on $[0, T]$ of the multidimensional Itô SDE
$X_t = x_0 + \int_0^t b(s, X_s)\,\mathrm{d}s + \int_0^t \sigma(s, X_s)\,\mathrm{d}B_s$. -/
structure IsCaratheodoryStrongSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {d m : ℕ}
    (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Adaptedness of $X$ to $\mathcal{F}$. -/
  adapted : Adapted ℱ X
  /-- Everywhere continuous sample paths. -/
  continuous_paths : ∀ ω : Ω, Continuous (fun t ↦ X t ω)
  /-- Almost-sure pathwise drift integrability on $[0, T]$. -/
  ae_integrable_drift : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s (X s ω)) (Set.Icc 0 T) nnvolume
  /-- Coordinatewise local Brownian integrability of $\sigma$ stopped at $T$. -/
  locallyBrownianIntegrable_sigma : ∀ (i : Fin d) (k : Fin m),
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ s (X s ω) i k else 0)
  /-- Almost-sure coordinatewise integral equation on $[0, T]$. -/
  ae_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
    X t ω i = x₀ i +
      (∫ s in Set.Icc 0 t, b s (X s ω) i ∂nnvolume) +
      ∑ k : Fin m,
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (X s ω') i k else 0) t ω

@[simp]
lemma isCaratheodoryStrongSDE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {d m : ℕ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsCaratheodoryStrongSDE ℱ P B hB T b σ x₀ X ↔
      Adapted ℱ X ∧
      (∀ ω : Ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s (X s ω)) (Set.Icc 0 T) nnvolume) ∧
      (∀ (i : Fin d) (k : Fin m),
        LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ s (X s ω) i k else 0)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
        X t ω i = x₀ i +
          (∫ s in Set.Icc 0 t, b s (X s ω) i ∂nnvolume) +
          ∑ k : Fin m,
            (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
              (fun s ω' ↦ if s ≤ T then σ s (X s ω') i k else 0) t ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Strong solution on $[0, T]$ of the controlled multidimensional Itô SDE
$Y_t = x_0 + \int_0^t b(s, Y_s)\,\mathrm{d}s + \int_0^t \sigma(s, Y_s) v(s)\,\mathrm{d}s +
\int_0^t \sigma(s, Y_s)\,\mathrm{d}B_s$. -/
structure IsControlledCaratheodorySDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {d m : ℕ}
    (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Adaptedness of $Y$ to $\mathcal{F}$. -/
  adapted : Adapted ℱ Y
  /-- Everywhere continuous sample paths. -/
  continuous_paths : ∀ ω : Ω, Continuous (fun t ↦ Y t ω)
  /-- Almost-sure pathwise drift integrability on $[0, T]$. -/
  ae_integrable_drift : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s (Y s ω)) (Set.Icc 0 T) nnvolume
  /-- Almost-sure pathwise controlled-drift integrability on $[0, T]$. -/
  ae_integrable_control :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ sdeMatVec (σ s (Y s ω)) (v s ω)) (Set.Icc 0 T) nnvolume
  /-- Coordinatewise local Brownian integrability of $\sigma$ stopped at $T$. -/
  locallyBrownianIntegrable_sigma : ∀ (i : Fin d) (k : Fin m),
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ s (Y s ω) i k else 0)
  /-- Almost-sure coordinatewise controlled SDE integral equation on $[0, T]$. -/
  ae_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
    Y t ω i = x₀ i +
      (∫ s in Set.Icc 0 t, b s (Y s ω) i ∂nnvolume) +
      (∫ s in Set.Icc 0 t, sdeMatVec (σ s (Y s ω)) (v s ω) i ∂nnvolume) +
      ∑ k : Fin m,
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (Y s ω') i k else 0) t ω

@[simp]
lemma isControlledCaratheodorySDE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {d m : ℕ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsControlledCaratheodorySDE ℱ P B hB T b σ x₀ v Y ↔
      Adapted ℱ Y ∧
      (∀ ω : Ω, Continuous (fun t ↦ Y t ω)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s (Y s ω)) (Set.Icc 0 T) nnvolume) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ sdeMatVec (σ s (Y s ω)) (v s ω)) (Set.Icc 0 T) nnvolume) ∧
      (∀ (i : Fin d) (k : Fin m),
        LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ s (Y s ω) i k else 0)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
        Y t ω i = x₀ i +
          (∫ s in Set.Icc 0 t, b s (Y s ω) i ∂nnvolume) +
          (∫ s in Set.Icc 0 t, sdeMatVec (σ s (Y s ω)) (v s ω) i ∂nnvolume) +
          ∑ k : Fin m,
            (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
              (fun s ω' ↦ if s ≤ T then σ s (Y s ω') i k else 0) t ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Extraction of a sample path in $C([0, T], \mathbb{R}^m)$ from a coordinate process
`W : Fin m → ℝ≥0 → Ω → ℝ`, returning `0` on the null event where sample-path continuity fails. -/
noncomputable def continuousPathOnIcc {Ω : Type*} {m : ℕ} (T : ℝ≥0)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) := by
  classical
  exact if h : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 (fun k ↦ W k t.1 ω))
    then ⟨fun t ↦ WithLp.toLp 2 (fun k ↦ W k t.1 ω), h⟩
    else 0

lemma continuousPathOnIcc_def {Ω : Type*} {m : ℕ} (T : ℝ≥0)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    continuousPathOnIcc T W ω = by
      classical
      exact if h : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 (fun k ↦ W k t.1 ω))
        then ⟨fun t ↦ WithLp.toLp 2 (fun k ↦ W k t.1 ω), h⟩
        else 0 := by rfl

lemma continuousPathOnIcc_apply_of_continuous {Ω : Type*} {m : ℕ} (T : ℝ≥0)
    {W : Fin m → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : ∀ k : Fin m, Continuous (fun t ↦ W k t ω)) (t : Set.Icc (0 : ℝ≥0) T) :
    continuousPathOnIcc T W ω t = WithLp.toLp 2 (fun k ↦ W k t.1 ω) := by
  have hcont : Continuous (fun s : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 (fun k ↦ W k s.1 ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
      (continuous_pi fun k ↦ (hc k).comp continuous_subtype_val)
  simp [continuousPathOnIcc, hcont]

/-- On a filtration satisfying the usual conditions, `continuousPathOnIcc T W` is Borel measurable
whenever each coordinate $W_k$ is $\mathcal{F}$-adapted and $P$-almost surely continuous. -/
theorem measurable_continuousPathOnIcc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {m : ℕ} (T : ℝ≥0) {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ k : Fin m, Adapted ℱ (W k))
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) :
    Measurable (continuousPathOnIcc T W) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, measurable_iff_comap_le]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_le_iff]
  intro t
  rw [← measurable_iff_comap_le]
  change Measurable (fun ω : Ω ↦ continuousPathOnIcc T W ω t)
  let A : Set Ω :=
    {ω | Continuous (fun s : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 (fun k ↦ W k s.1 ω))}
  have hAc_null : P Aᶜ = 0 := by
    have hsub : Aᶜ ⊆ {ω | ∀ k : Fin m, Continuous (fun s ↦ W k s ω)}ᶜ := by
      intro ω hω hc
      apply hω
      exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
        (continuous_pi fun k ↦ (hc k).comp continuous_subtype_val)
    exact measure_mono_null hsub (ae_all_iff.mpr hW_cont)
  have hA_meas : MeasurableSet A :=
    MeasurableSet.of_compl (ℱ.le ⊥ _ (hℱ.measurableSet_of_null hAc_null))
  have hm_vec : Measurable (fun ω : Ω ↦ WithLp.toLp 2 (fun k ↦ W k t.1 ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ (hW_ad k t.1).mono (ℱ.le t.1) le_rfl)
  have heq : (fun ω : Ω ↦ continuousPathOnIcc T W ω t) =
      A.indicator (fun ω ↦ WithLp.toLp 2 (fun k ↦ W k t.1 ω)) := by
    ext ω
    by_cases hω : ω ∈ A
    · simp [A] at hω
      simp [continuousPathOnIcc, hω, A]
    · have hnot : ¬ Continuous
          (fun s : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 (fun k ↦ W k s.1 ω)) := hω
      simp [continuousPathOnIcc, hnot, A]
  rw [heq]
  exact hm_vec.indicator hA_meas

/-! ### 3. Girsanov Drift-Shift Transfer to Controlled SDEs -/

private lemma locallyBrownianIntegrable_neg_stoppedControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ} {T : ℝ≥0} {N : ℝ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) (k : Fin m) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then -v s ω k else 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then -v s ω k else 0) := by
    have heq : Function.uncurry (fun s ω ↦ if s ≤ T then -v s ω k else 0) =
        (Set.Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ -v p.1 p.2 k) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [hs]
    change StronglyMeasurable[ℱ.predictable] _
    rw [heq]
    have hset : MeasurableSet[ℱ.predictable] (Set.Iic T ×ˢ (Set.univ : Set Ω)) := by
      have hcompl : (Set.Iic T ×ˢ (Set.univ : Set Ω)) =
          (Set.Ioi T ×ˢ (Set.univ : Set Ω))ᶜ := by
        ext ⟨s, ω⟩; simp [not_lt]
      rw [hcompl]
      exact (measurableSet_predictable_Ioi_prod (i := T) MeasurableSet.univ).compl
    exact (hv.isStronglyPredictable k).neg.indicator hset
  refine ⟨hpred, hv.ae_memLp.mono fun ω hω U ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc U, ← nnvolume_def]
  have hcoord : MemLp (fun s : ℝ≥0 ↦ -v s ω k) 2 (nnvolume.restrict (Set.Icc 0 T)) := by
    simpa [Function.comp_def, Pi.neg_def] using
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp_memLp' hω).neg
  have hind : MemLp ((Set.Icc (0 : ℝ≥0) T).indicator (fun s ↦ -v s ω k)) 2
      (nnvolume.restrict (Set.Ioc 0 U)) := by
    have h1 : MemLp ((Set.Icc (0 : ℝ≥0) T).indicator (fun s ↦ -v s ω k)) 2 nnvolume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hcoord
    exact h1.mono_measure Measure.restrict_le_self
  have heq_ind : (Set.Icc (0 : ℝ≥0) T).indicator (fun s ↦ -v s ω k) =
      fun s ↦ if s ≤ T then -v s ω k else 0 := by
    ext s
    by_cases hs : s ≤ T
    · have hmem : s ∈ Set.Icc (0 : ℝ≥0) T := ⟨bot_le, hs⟩
      simp [hs, hmem]
    · have hnmem : s ∉ Set.Icc (0 : ℝ≥0) T := fun h ↦ hs h.2
      simp [hs, hnmem]
  rwa [heq_ind] at hind

private lemma integrable_novikov_of_boundedPredictableControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {T : ℝ≥0} {N : ℝ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) :
    let H : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦ if s ≤ T then -v s ω k else 0
    Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * multiItoQuadVar H T ω)) P := by
  intro H
  have hH (k : Fin m) : LocallyBrownianIntegrable ℱ P (H k) :=
    locallyBrownianIntegrable_neg_stoppedControl hv k
  have hae_le : ∀ᵐ ω ∂P,
      Real.exp ((1 / 2 : ℝ) * multiItoQuadVar H T ω) ≤ Real.exp ((1 / 2 : ℝ) * max N 0) := by
    filter_upwards [hv.ae_memLp, hv.ae_energy_le] with ω hlp hle
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [multiItoQuadVar_apply]
    have hsum_eq : (∑ k : Fin m, itoQuadVar (H k) T ω) =
        ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume := by
      have hcoord_int (k : Fin m) :
          IntegrableOn (fun s ↦ (v s ω k) ^ 2) (Set.Icc 0 T) nnvolume := by
        simpa [IntegrableOn, Function.comp_def] using
          ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp_memLp'
            hlp).integrable_sq
      calc
        ∑ k : Fin m, itoQuadVar (H k) T ω
            = ∑ k : Fin m, ∫ s in Set.Ioc 0 T, (H k s ω) ^ 2 ∂nnvolume := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp [itoQuadVar_apply]
        _ = ∑ k : Fin m, ∫ s in Set.Icc 0 T, (v s ω k) ^ 2 ∂nnvolume := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← restrict_Ioc_eq_restrict_Icc]
              refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
              simp [H, hs.2]
        _ = ∫ s in Set.Icc 0 T, (∑ k : Fin m, (v s ω k) ^ 2) ∂nnvolume :=
              (integral_finsetSum Finset.univ fun k _ ↦ hcoord_int k).symm
        _ = ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume := by
              refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq]
              simp [Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    exact hle.trans (le_max_left N 0)
  have hae_meas : AEStronglyMeasurable
      (fun ω ↦ Real.exp ((1 / 2 : ℝ) * multiItoQuadVar H T ω)) P := by
    have hm_qv : ∀ k : Fin m, StronglyMeasurable (itoQuadVar (H k) T) := fun k ↦
      ((isStronglyPredictable_itoQuadVar (hH k).isStronglyPredictable).stronglyAdapted T).mono
        (ℱ.le T)
    have hm_sum : StronglyMeasurable (multiItoQuadVar H T) := by
      rw [multiItoQuadVar_def]
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ hm_qv k
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
      hm_sum |>.aestronglyMeasurable
  exact Integrable.mono' (integrable_const (Real.exp ((1 / 2 : ℝ) * max N 0))) hae_meas
    (hae_le.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω)

/-- **Multidimensional Girsanov Controlled-SDE Transfer**: if $v$ is a bounded-energy predictable
control on $[0, T]$, then $B^v_k(t) := B_k(t) + \int_0^{t \wedge T} v_k(s)\,\mathrm{d}s$ is a
filtered independent pre-Brownian motion with continuous paths under the equivalent Girsanov
probability measure $Q$, and every strong SDE solution $Y$ driven by $B^v$ under $Q$ is a strong
solution of the controlled SDE driven by $(v, B)$ under $P$. -/
theorem IsCaratheodoryStrongSDE.toControlled_of_girsanov
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {d m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0} {N : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) :
    let H : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦ if s ≤ T then -v s ω k else 0
    let Q : Measure Ω := girsanovMeasure P (indepStochasticExp hB H) T
    let Bv : Fin m → ℝ≥0 → Ω → ℝ := fun k ↦ girsanovDrift (B k) (H k) T
    ∃ (_ : IsProbabilityMeasure Q) (_ : Q ≪ P) (_ : P ≪ Q)
      (hBv : IsFilteredIndepPreBrownian ℱ Bv Q),
      (∀ k : Fin m, ∀ᵐ ω ∂Q, Continuous (fun t ↦ Bv k t ω)) ∧
      (∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
        IsCaratheodoryStrongSDE ℱ Q Bv hBv T b σ x₀ Y →
          IsControlledCaratheodorySDE ℱ P B hB T b σ x₀ v Y) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let H : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦ if s ≤ T then -v s ω k else 0
  let Q : Measure Ω := girsanovMeasure P (indepStochasticExp hB H) T
  let Bv : Fin m → ℝ≥0 → Ω → ℝ := fun k ↦ girsanovDrift (B k) (H k) T
  have hH (k : Fin m) : LocallyBrownianIntegrable ℱ P (H k) :=
    locallyBrownianIntegrable_neg_stoppedControl hv k
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * multiItoQuadVar H T ω)) P :=
    integrable_novikov_of_boundedPredictableControl hv
  obtain ⟨hProbQ, hQP, hPQ, hBv⟩ :=
    hB.isFilteredIndepPreBrownian_girsanovDrift_of_novikov hB_cont hH hNov
  have hBv_cont (k : Fin m) : ∀ᵐ ω ∂Q, Continuous (fun t ↦ Bv k t ω) :=
    hQP (ae_continuous_girsanovDrift (hB_cont k) (hH k) T)
  refine ⟨hProbQ, hQP, hPQ, hBv, hBv_cont, fun Y hY ↦ ?_⟩
  have hK_P (i : Fin d) (k : Fin m) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ s (Y s ω) i k else 0) :=
    (hY.locallyBrownianIntegrable_sigma i k).mono_ac hPQ
  have hctrl_int : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ sdeMatVec (σ s (Y s ω)) (v s ω)) (Set.Icc 0 T) nnvolume := by
    filter_upwards [hv.ae_memLp] with ω hlp
    have hY_cont : ContinuousOn (fun s ↦ Y s ω) (Set.Icc 0 T) :=
      (hY.continuous_paths ω).continuousOn
    have hK_cpct : IsCompact ((fun s ↦ Y s ω) '' Set.Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn hY_cont
    obtain ⟨R₀, hR₀⟩ := hK_cpct.isBounded.subset_closedBall 0
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hYR : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ‖Y s ω‖ ≤ R := fun s hs ↦ by
      have hmem : Y s ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
        hR₀ ⟨s, hs, rfl⟩
      have hnorm : ‖Y s ω‖ ≤ R₀ := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hmem
      exact hnorm.trans (le_max_left R₀ 1)
    have hmeas_sv : AEStronglyMeasurable (fun s ↦ sdeMatVec (σ s (Y s ω)) (v s ω))
        (nnvolume.restrict (Set.Icc 0 T)) := by
      have hm_sig : Measurable (fun s : ℝ≥0 ↦ σ s (Y s ω)) :=
        hreg.measurable_sigma.comp (measurable_id.prodMk (hY.continuous_paths ω).measurable)
      have hcoord (i : Fin d) : AEStronglyMeasurable
          (fun s : ℝ≥0 ↦ ∑ j : Fin m, σ s (Y s ω) i j * v s ω j)
          (nnvolume.restrict (Set.Icc 0 T)) := by
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
        have h1 : AEStronglyMeasurable (fun s : ℝ≥0 ↦ σ s (Y s ω) i j)
            (nnvolume.restrict (Set.Icc 0 T)) :=
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm_sig)).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun s : ℝ≥0 ↦ v s ω j)
            (nnvolume.restrict (Set.Icc 0 T)) :=
          (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hlp.aestronglyMeasurable
        exact h1.mul h2
      have hsum_meas : AEStronglyMeasurable
          (fun s : ℝ≥0 ↦ ∑ i : Fin d,
            (∑ j : Fin m, σ s (Y s ω) i j * v s ω j) • EuclideanSpace.single i (1 : ℝ))
          (nnvolume.restrict (Set.Icc 0 T)) :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
      refine hsum_meas.congr (.of_forall fun s ↦ ?_)
      ext i
      simp [sdeMatVec_apply, Pi.single_apply]
    have hdom_int : IntegrableOn
        (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * caratheodoryBallSup b σ R s + (1 / 2 : ℝ) * ‖v s ω‖ ^ 2)
        (Set.Icc 0 T) nnvolume := by
      have h1 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * caratheodoryBallSup b σ R s)
          (Set.Icc 0 T) nnvolume := (hball R hR_pos).const_mul (1 / 2)
      have h2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ‖v s ω‖ ^ 2) (Set.Icc 0 T) nnvolume := by
        have hv2 : Integrable (fun s ↦ ‖v s ω‖ ^ 2) (nnvolume.restrict (Set.Icc 0 T)) :=
          hlp.integrable_norm_pow (by norm_num)
        exact hv2.const_mul (1 / 2)
      exact h1.add h2
    refine Integrable.mono' hdom_int hmeas_sv ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hcs := norm_sdeMatVec_sq_le (σ s (Y s ω)) (v s ω)
    have hfs_le : sdeFrobeniusSq (σ s (Y s ω)) ≤ caratheodoryBallSup b σ R s :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (le_caratheodoryBallSup hreg hs.2 (hYR s hs))
    have hsqrt : ‖sdeMatVec (σ s (Y s ω)) (v s ω)‖ ≤
        Real.sqrt (sdeFrobeniusSq (σ s (Y s ω))) * ‖v s ω‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (v s ω)),
        ← Real.sqrt_mul (sdeFrobeniusSq_nonneg _)]
      exact Real.sqrt_le_sqrt hcs
    have hamgm : Real.sqrt (sdeFrobeniusSq (σ s (Y s ω))) * ‖v s ω‖ ≤
        (1 / 2 : ℝ) * sdeFrobeniusSq (σ s (Y s ω)) + (1 / 2 : ℝ) * ‖v s ω‖ ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (sdeFrobeniusSq (σ s (Y s ω))) - ‖v s ω‖) ^ 2 := sq_nonneg _
      have hsq_eq : (Real.sqrt (sdeFrobeniusSq (σ s (Y s ω)))) ^ 2 =
          sdeFrobeniusSq (σ s (Y s ω)) := Real.sq_sqrt (sdeFrobeniusSq_nonneg _)
      nlinarith
    linarith
  have hshift_indist (i : Fin d) (k : Fin m) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (hBv.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (Y s ω') i k else 0) t ω =
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (Y s ω') i k else 0) t ω -
          ∫ s in Set.Ioc 0 (min t T),
            (if s ≤ T then σ s (Y s ω) i k else 0) * H k s ω ∂nnvolume :=
    hPQ (localItoIntegral_girsanovDrift_indist
      (hB.coord_isFilteredPreBrownianReal k) (hB_cont k) (hH k) hQP
      (hBv.coord_isFilteredPreBrownianReal k) (hK_P i k))
  refine ⟨hY.adapted, hY.continuous_paths, hPQ hY.ae_integrable_drift, hctrl_int, hK_P, ?_⟩
  filter_upwards [hPQ hY.ae_eq, hv.ae_memLp,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hshift_indist i k]
    with ω hYeq hlp hsh t ht i
  rw [hYeq t ht i]
  have hY_cont : ContinuousOn (fun s ↦ Y s ω) (Set.Icc 0 T) :=
    (hY.continuous_paths ω).continuousOn
  have hK_cpct : IsCompact ((fun s ↦ Y s ω) '' Set.Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn (hY_cont.mono (Set.Icc_subset_Icc_right ht))
  obtain ⟨R₀, hR₀⟩ := hK_cpct.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hcoord_int (k : Fin m) :
      IntegrableOn (fun s : ℝ≥0 ↦ σ s (Y s ω) i k * v s ω k) (Set.Icc 0 t) nnvolume := by
    have hm_mat : Measurable (fun s : ℝ≥0 ↦ σ s (Y s ω)) :=
      hreg.measurable_sigma.comp (measurable_id.prodMk (hY.continuous_paths ω).measurable)
    have hm_sig : Measurable (fun s : ℝ≥0 ↦ σ s (Y s ω) i k) :=
      (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hm_mat)
    have hlp_t : MemLp (fun s ↦ v s ω) 2 (nnvolume.restrict (Set.Icc 0 t)) :=
      hlp.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_right ht) le_rfl)
    have hmeas_p : AEStronglyMeasurable (fun s : ℝ≥0 ↦ σ s (Y s ω) i k * v s ω k)
        (nnvolume.restrict (Set.Icc 0 t)) :=
      hm_sig.aestronglyMeasurable.mul
        ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable hlp_t.aestronglyMeasurable)
    have hdom : IntegrableOn
        (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * caratheodoryBallSup b σ R s + (1 / 2 : ℝ) * ‖v s ω‖ ^ 2)
        (Set.Icc 0 t) nnvolume := by
      have h1 := ((hball R hR_pos).mono_set (Set.Icc_subset_Icc_right ht)).const_mul (1 / 2 : ℝ)
      have h2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ‖v s ω‖ ^ 2) (Set.Icc 0 t) nnvolume :=
        (hlp_t.integrable_norm_pow (by norm_num)).const_mul (1 / 2)
      exact h1.add h2
    refine Integrable.mono' hdom hmeas_p ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hYR : ‖Y s ω‖ ≤ R := by
      have hmem : Y s ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
        hR₀ ⟨s, hs, rfl⟩
      have hnorm : ‖Y s ω‖ ≤ R₀ := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hmem
      exact hnorm.trans (le_max_left R₀ 1)
    have hsig_sq : (σ s (Y s ω) i k) ^ 2 ≤ sdeFrobeniusSq (σ s (Y s ω)) := by
      rw [sdeFrobeniusSq]
      have hrow : (σ s (Y s ω) i k) ^ 2 ≤ ∑ j : Fin m, (σ s (Y s ω) i j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
      exact hrow.trans (Finset.single_le_sum (fun i' _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
    have hfs : sdeFrobeniusSq (σ s (Y s ω)) ≤ caratheodoryBallSup b σ R s :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans
        (le_caratheodoryBallSup hreg (hs.2.trans ht) hYR)
    have hv_sq : (v s ω k) ^ 2 ≤ ‖v s ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖v s ω j‖)) (Finset.mem_univ k)
    rw [Real.norm_eq_abs, abs_mul]
    have hprod : |σ s (Y s ω) i k| * |v s ω k| ≤
        (1 / 2 : ℝ) * (σ s (Y s ω) i k) ^ 2 + (1 / 2 : ℝ) * (v s ω k) ^ 2 := by
      have : 0 ≤ (|σ s (Y s ω) i k| - |v s ω k|) ^ 2 := sq_nonneg _
      have ha : |σ s (Y s ω) i k| ^ 2 = (σ s (Y s ω) i k) ^ 2 := sq_abs _
      have hb : |v s ω k| ^ 2 = (v s ω k) ^ 2 := sq_abs _
      nlinarith
    linarith
  have hterm_eq (k : Fin m) :
      (hBv.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ if s ≤ T then σ s (Y s ω') i k else 0) t ω =
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ if s ≤ T then σ s (Y s ω') i k else 0) t ω +
        ∫ s in Set.Icc 0 t, σ s (Y s ω) i k * v s ω k ∂nnvolume := by
    rw [hsh i k t, min_eq_left ht, ← restrict_Ioc_eq_restrict_Icc]
    have hint_neg :
        ∫ s in Set.Ioc 0 t,
          (if s ≤ T then σ s (Y s ω) i k else 0) * H k s ω ∂nnvolume =
        -(∫ s in Set.Ioc 0 t, σ s (Y s ω) i k * v s ω k ∂nnvolume) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hsT : s ≤ T := hs.2.trans ht
      simp [H, hsT]
    rw [hint_neg, sub_neg_eq_add]
  have hsum_ito :
      (∑ k : Fin m,
        (hBv.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (Y s ω') i k else 0) t ω) =
      (∑ k : Fin m,
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (Y s ω') i k else 0) t ω) +
        ∫ s in Set.Icc 0 t, sdeMatVec (σ s (Y s ω)) (v s ω) i ∂nnvolume := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm_eq k, Finset.sum_add_distrib]
    congr 1
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hcoord_int k]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    simp [sdeMatVec_apply]
  rw [hsum_ito]
  ring

/-! ### 4. Unconditional Base Case and Quadratic-Blowup Sharpness Counterexample -/

/-- **Unconditional Zero-Coefficient Base Case**: for identically zero drift and dispersion, the
constant process $X_t(\omega) = x_0$ is a strong solution of the Carathéodory SDE on $[0, T]$. -/
theorem isCaratheodoryStrongSDE_const_of_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {d m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsCaratheodoryStrongSDE ℱ P B hB T
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) x₀ (fun _ _ ↦ x₀) := by
  refine ⟨fun _ ↦ measurable_const, fun _ ↦ continuous_const,
    .of_forall fun _ ↦ integrableOn_zero, fun i k ↦ ?_, ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hzero_lbi : LocallyBrownianIntegrable ℱ P 0 :=
      ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ by
        rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]; exact MemLp.zero⟩
    have heq : (fun s (_ : Ω) ↦ if s ≤ T then (0 : Matrix (Fin d) (Fin m) ℝ) i k else 0) = 0 := by
      ext s ω; simp
    rwa [heq]
  · have hzero (k : Fin m) :
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral 0 ≡ᵐ[P] 0 :=
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_indist (hB_cont k)
    filter_upwards [ae_all_iff.mpr hzero] with ω h0 t _ i
    have heq_fn (k : Fin m) :
        (fun s (_ : Ω) ↦ if s ≤ T then (0 : Matrix (Fin d) (Fin m) ℝ) i k else 0) = 0 := by
      ext s ω'; simp
    have hsum_zero : (∑ k : Fin m,
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then (0 : Matrix (Fin d) (Fin m) ℝ) i k else 0) t ω) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [heq_fn k]
      exact h0 k t
    rw [hsum_zero]
    simp

/-- **Quadratic-Blowup Sharpness Counterexample**: without a coercive non-explosion Lyapunov bound,
the smooth locally Lipschitz 1D equation $\mathrm{d}X_t = X_t^2\,\mathrm{d}t$ with $X_0 = 1$
satisfies `IsCaratheodoryCoeff`, local ball integrability, and `HasLocalWeakMonotonicity` on
$[0, 2]$, yet admits **no** global continuous strong solution on $[0, 2]$ on any filtered Brownian
probability space. -/
theorem not_exists_caratheodoryStrongSDE_quadratic_blowup :
    let b : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 (fun i ↦ (x i) ^ 2)
    let σ : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    IsCaratheodoryCoeff 2 b σ ∧
    (∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 2) nnvolume) ∧
    HasLocalWeakMonotonicity 2 b σ (fun _ ↦ 4) (1 / 2) (fun R u ↦ R * u) ∧
    (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
      {B : Fin 1 → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P),
      (∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) →
      ¬ ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
        IsCaratheodoryStrongSDE ℱ P B hB 2 b σ x₀ X) := by
  intro b σ x₀
  have hcb : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ b 0 x) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun i ↦ ((EuclideanSpace.proj i).continuous).pow 2)
  have hreg : IsCaratheodoryCoeff 2 b σ :=
    ⟨hcb.measurable.comp measurable_snd, measurable_const,
      fun _ _ ↦ hcb, fun _ _ ↦ continuous_const⟩
  have hball : ∀ R : ℝ, 0 < R →
      IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 2) nnvolume := by
    intro R hR
    have hc_const : ∃ C : ℝ, ∀ s : ℝ≥0, caratheodoryBallSup b σ R s = C :=
      ⟨caratheodoryBallSup b σ R 0, fun _ ↦ rfl⟩
    obtain ⟨C, hC⟩ := hc_const
    rw [show caratheodoryBallSup b σ R = fun _ ↦ C from funext hC]
    exact integrableOn_const (by simp [nnvolume_Icc])
  have hmono : HasLocalWeakMonotonicity 2 b σ (fun _ ↦ 4) (1 / 2) (fun R u ↦ R * u) := by
    refine ⟨fun _ _ ↦ by norm_num, integrableOn_const (by simp [nnvolume_Icc]),
      by constructor <;> norm_num, fun R _ ↦ (continuous_const.mul continuous_id).continuousOn,
      fun R hR x _ y _ hxy ↦ mul_le_mul_of_nonneg_left hxy hR.le,
      fun R hR u hu ↦ mul_nonneg hR.le hu.1, fun R _ ↦ by ring,
      fun R hR a ha ↦ ?_, fun R hR x y hxy _ s _ ↦ ?_⟩
    · rw [eq_top_iff]
      refine le_of_forall_lt fun M hM ↦ ?_
      rcases eq_or_ne M ⊤ with rfl | hM_ne
      · exact absurd hM (lt_irrefl _)
      lift M to ℝ≥0 using hM_ne
      let K : ℝ := (M : ℝ) + 1
      let c : ℝ := min (a / 2) (a * Real.exp (-R * K))
      have hc_pos : 0 < c := lt_min (half_pos ha.1) (mul_pos ha.1 (Real.exp_pos _))
      have hc_lt_a : c < a := (min_le_left _ _).trans_lt (half_lt_self ha.1)
      have hsub : ∫⁻ u in Set.Ioo c a, (ENNReal.ofReal (R * u))⁻¹ ≤
          ∫⁻ u in Set.Ioo 0 a, (ENNReal.ofReal (R * u))⁻¹ :=
        lintegral_mono_set fun u hu ↦ ⟨lt_trans hc_pos hu.1, hu.2⟩
      have hint : IntervalIntegrable (fun u : ℝ ↦ (R * u)⁻¹) volume c a := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hc_lt_a.le]
        exact (continuousOn_const.mul continuousOn_id).inv₀ fun u hu ↦
          (mul_pos hR (lt_of_lt_of_le hc_pos hu.1)).ne'
      have hftc : ∫ u in c..a, (R * u)⁻¹ = R⁻¹ * (Real.log a - Real.log c) := by
        have hder : ∀ u ∈ Set.uIcc c a,
            HasDerivAt (fun t : ℝ ↦ R⁻¹ * Real.log t) (R * u)⁻¹ u := by
          intro u hu
          rw [Set.uIcc_of_le hc_lt_a.le] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hc_pos hu.1
          refine ((Real.hasDerivAt_log hu_pos.ne').const_mul R⁻¹).congr_deriv ?_
          field_simp [hR.ne', hu_pos.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
        ring
      have h_eq : ∫⁻ u in Set.Ioo c a, (ENNReal.ofReal (R * u))⁻¹ =
          ENNReal.ofReal (∫ u in c..a, (R * u)⁻¹) := by
        rw [intervalIntegral.integral_of_le hc_lt_a.le, ← restrict_Ioo_eq_restrict_Ioc]
        have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo c a)] fun u : ℝ ↦ (R * u)⁻¹ :=
          ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
            have : 0 < u := lt_trans hc_pos hu.1
            positivity
        have hcongr : ∫⁻ u in Set.Ioo c a, (ENNReal.ofReal (R * u))⁻¹ =
            ∫⁻ u in Set.Ioo c a, ENNReal.ofReal (R * u)⁻¹ :=
          setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            have : 0 < u := lt_trans hc_pos hu.1
            exact (ENNReal.ofReal_inv_of_pos (mul_pos hR this)).symm
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc_lt_a.le).mp hint |>.mono_set
            Set.Ioo_subset_Ioc_self) hnn]
      have hK_le : K ≤ ∫ u in c..a, (R * u)⁻¹ := by
        rw [hftc]
        have hc_le : c ≤ a * Real.exp (-R * K) := min_le_right _ _
        have hlogc : Real.log c ≤ Real.log a - R * K := by
          have h1 := Real.log_le_log hc_pos hc_le
          rw [Real.log_mul ha.1.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
          linarith
        calc
          K = R⁻¹ * (R * K) := by field_simp [hR.ne']
          _ ≤ R⁻¹ * (Real.log a - Real.log c) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hR.le)
      have hgt : (M : ℝ≥0∞) < ENNReal.ofReal (∫ u in c..a, (R * u)⁻¹) := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff']
        exact ⟨(by dsimp [K]; linarith : (M : ℝ) < K).trans_le hK_le,
          (by positivity : (0 : ℝ) < K).trans_le hK_le⟩
      exact hgt.trans_le (h_eq ▸ hsub)
    · have hx_norm : |x 0| ≤ R := by
        have h1 : ‖x‖ ≤ R := (le_max_left _ _).trans hxy
        have h2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [EuclideanSpace.norm_sq_eq] at h2
        have h3 : (x 0) ^ 2 ≤ R ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using h2
        exact abs_le_of_sq_le_sq h3 hR.le
      have hy_norm : |y 0| ≤ R := by
        have h1 : ‖y‖ ≤ R := (le_max_right _ _).trans hxy
        have h2 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [EuclideanSpace.norm_sq_eq] at h2
        have h3 : (y 0) ^ 2 ≤ R ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using h2
        exact abs_le_of_sq_le_sq h3 hR.le
      have hdiff_sq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have hinn : inner ℝ (x - y) (b s x - b s y) = (x 0 - y 0) * ((x 0) ^ 2 - (y 0) ^ 2) := by
        rw [PiLp.inner_apply]
        simp [b, mul_comm]
      have hsum_abs : |x 0 + y 0| ≤ 2 * R := by
        calc
          |x 0 + y 0| ≤ |x 0| + |y 0| := abs_add_le _ _
          _ ≤ R + R := add_le_add hx_norm hy_norm
          _ = 2 * R := by ring
      have hsum_le : x 0 + y 0 ≤ 2 * R := (le_abs_self _).trans hsum_abs
      rw [hinn, show σ s x - σ s y = 0 by simp [σ], sdeFrobeniusSq_zero, add_zero, hdiff_sq]
      nlinarith [sq_nonneg (x 0 - y 0)]
  refine ⟨hreg, hball, hmono, ?_⟩
  intro Ω mΩ ℱ P B hB hB_cont ⟨X, hX⟩
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have h0_ito : (hB.coord_isFilteredPreBrownianReal 0).localItoIntegral 0 ≡ᵐ[P] 0 :=
    (hB.coord_isFilteredPreBrownianReal 0).localItoIntegral_zero_indist (hB_cont 0)
  have hae : ∀ᵐ ω ∂P, ∀ t ≤ (2 : ℝ≥0),
      X t ω 0 = 1 + ∫ s in Set.Icc 0 t, (X s ω 0) ^ 2 ∂nnvolume := by
    filter_upwards [hX.ae_eq, h0_ito] with ω heq h0 t ht
    have h1 := heq t ht 0
    have hfn : (fun s (ω' : Ω) ↦ if s ≤ (2 : ℝ≥0) then σ s (X s ω') 0 0 else 0) = 0 := by
      ext s ω'; simp [σ]
    simpa [x₀, b, hfn, h0 t] using h1
  obtain ⟨ω, hω⟩ := hae.exists
  let u : ℝ → ℝ := fun t ↦ X t.toNNReal ω 0
  have h_toNN : Continuous Real.toNNReal :=
    (continuous_id.max continuous_const).subtype_mk fun x ↦ le_max_right x 0
  have hu_cont : Continuous u :=
    ((EuclideanSpace.proj 0).continuous.comp (hX.continuous_paths ω)).comp h_toNN
  have hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) 2, u t = 1 + ∫ s in (0 : ℝ)..t, (u s) ^ 2 := by
    intro t ht
    have ht_nn : t.toNNReal ≤ 2 := by
      rw [Real.toNNReal_le_iff_le_coe]
      simpa using ht.2
    have h1 := hω t.toNNReal ht_nn
    dsimp [u]
    rw [h1, intervalIntegral.integral_of_le ht.1, restrict_Ioc_eq_restrict_Icc]
    congr 1
    have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
      NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
    have hmap_int := hemb.setIntegral_map (μ := nnvolume) (fun r : ℝ ↦ (u r) ^ 2) (Set.Icc 0 t)
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc 0 t = Set.Icc 0 t.toNNReal := by
      ext q
      simp [Real.le_toNNReal_iff_coe_le ht.1]
    have hinter : Set.Icc (0 : ℝ) t ∩ Set.Ici 0 = Set.Icc 0 t :=
      Set.inter_eq_left.mpr fun _ hr ↦ hr.1
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc, hinter, hpre] at hmap_int
    rw [hmap_int]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    simp [u]
  have hu_ge_one : ∀ t ∈ Set.Icc (0 : ℝ) 2, 1 ≤ u t := fun t ht ↦ by
    rw [hu_eq t ht, intervalIntegral.integral_of_le ht.1]
    have hnn : 0 ≤ ∫ s in Set.Ioc 0 t, (u s) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun s _ ↦ sq_nonneg _
    linarith
  let w : ℝ → ℝ := fun t ↦ 1 + ∫ s in (0 : ℝ)..t, (u s) ^ 2
  have hw_eq : ∀ t ∈ Set.Icc (0 : ℝ) 2, w t = u t := fun t ht ↦ (hu_eq t ht).symm
  have hw_deriv : ∀ t : ℝ, HasDerivAt w ((u t) ^ 2) t := fun t ↦ by
    dsimp only [w]
    simpa using (intervalIntegral.integral_hasDerivAt_right
      ((hu_cont.pow 2).intervalIntegrable 0 t)
      ((hu_cont.pow 2).stronglyMeasurableAtFilter volume (𝓝 t))
      (hu_cont.pow 2).continuousAt).const_add 1
  have hinv_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt (fun r : ℝ ↦ -(w r)⁻¹) (1 : ℝ) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
    have hwt : w t = u t := hw_eq t ht
    have hpos : 0 < w t := lt_of_lt_of_le zero_lt_one (hwt ▸ hu_ge_one t ht)
    refine ((hw_deriv t).inv hpos.ne').neg.congr_deriv ?_
    rw [hwt]
    field_simp [hpos.ne', (lt_of_lt_of_le zero_lt_one (hu_ge_one t ht)).ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hinv_deriv
    (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 2) (c := (1 : ℝ)))
  have hw0 : w 0 = 1 := by simp [w]
  have hw2_ge : 1 ≤ w 2 := hw_eq 2 ⟨by norm_num, le_rfl⟩ ▸ hu_ge_one 2 ⟨by norm_num, le_rfl⟩
  have hw2_inv_pos : 0 < (w 2)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hw2_ge)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hw0, inv_one] at hftc
  linarith

end ProbabilityTheory


