module

public import PaperLib.Probability.Control.FiniteFuelSingular
public import PaperLib.Geometry.IsotropicConvex.GaussianHeatFlow

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.BrownianMotion.RunningMaximum

/-!
# Singular Control Verification Candidates and One-Step Inequalities

Verification candidate predicates, deterministic diagonal singular-control step inequalities,
measurable slice zero-extensions, and one-step conditional Brownian inequalities on a filtered
probability space $(\Omega, \mathcal{F}, \mathbb{P})$ driven by a filtered pre-Brownian motion $W$
(`TauCeti.Probability.IsFilteredPreBrownianReal`).

Given a piecewise-$C^2$ candidate value function $\tilde{Q}(x, c)$ on $\mathbb{R} \times [0, c_0)$
satisfying $0 \le \tilde{Q}(x, c) \le \delta x^2$, the variational inequality
$\alpha \tilde{Q}(z, c) \le \frac{1}{2} \tilde{Q}_{xx}(z, c) + \lambda z^2$ off a finite set
$S_c \subset \mathbb{R}$, and the two-sided gradient bound $|\tilde{Q}_x| + \tilde{Q}_c \le 1$ on
$\mathbb{R} \times (0, c_0)$, this module establishes:

1. The deterministic diagonal control-step inequality along $(x + d^+ - d^-, c - (d^+ + d^-))$
   handling the zero-fuel boundary $c = 0$ without differentiability at $c = 0$.
2. The one-step conditional Brownian inequality on $[t_1, t_2]$ via increment independence,
   Tonelli's theorem, and `ProbabilityTheory.discounted_gaussianHeatSemigroup_sub_ge_quad`.
3. The combined one-step finite-fuel stochastic control inequality for an admissible control
   $(\xi^+, \xi^-)$, together with running-maximum $L^2$ domination and horizon-monotonicity
   helpers ready for dyadic telescoping in
   `PaperLib.Probability.Control.SingularVerification`.

An analogous zero-fuel predicate `IsZeroFuelVerificationCandidate` covers the boundary $c = 0$
without requiring any fuel derivative or gradient bound.

## Main declarations

* `ProbabilityTheory.IsZeroFuelVerificationCandidate` (`isZeroFuelVerificationCandidate_iff`,
  `IsZeroFuelVerificationCandidate.delta_nonneg`,
  `IsZeroFuelVerificationCandidate.heatSemigroup_bound`): zero-fuel candidate predicate.
* `ProbabilityTheory.IsTwoSidedVerificationCandidate` (`isTwoSidedVerificationCandidate_iff`,
  `IsTwoSidedVerificationCandidate.toZeroFuel`, `IsTwoSidedVerificationCandidate.delta_nonneg`,
  `IsTwoSidedVerificationCandidate.heatSemigroup_bound`,
  `IsTwoSidedVerificationCandidate.of_even_halfspace`,
  `IsTwoSidedVerificationCandidate.of_even_halfspace_nonneg_deriv`): two-sided finite-fuel
  candidate predicate and even-symmetry constructors.
* `ProbabilityTheory.twoSided_control_step_le`: deterministic diagonal control-step inequality.
* `ProbabilityTheory.sliceExtendZero` (`_def`, `_of_mem`, `_of_notMem`,
  `measurable_sliceExtendZero`, `sliceExtendZero_bounds`): measurable slice zero-extension of a
  two-variable candidate.
* `ProbabilityTheory.integrable_sq_of_hasLaw_gaussian`: centered Gaussian second-moment identity.
* `ProbabilityTheory.brownian_step_le_of_heat`, `ProbabilityTheory.twoSided_brownian_step_le`,
  `ProbabilityTheory.zeroFuel_brownian_step_le`: one-step conditional Brownian inequalities.
* `ProbabilityTheory.controlledPosition_sq_le`,
  `ProbabilityTheory.integrable_controlledPosition_sq`,
  `ProbabilityTheory.integrable_discounted_sliceExtendZero`,
  `ProbabilityTheory.finiteFuel_oneStep_le`: $L^2$ bounds and combined one-step finite-fuel
  stochastic control inequality.
* `ProbabilityTheory.stieltjesDiscountedCostENNReal_le_add_diff`,
  `ProbabilityTheory.runningQuadraticCostENNReal_mono_horizon`,
  `ProbabilityTheory.integrable_control_coord`,
  `ProbabilityTheory.brownianRunningSupSq` (`_def`, `integrable_brownianRunningSupSq`):
  horizon-monotonicity and running-maximum $L^2$ domination helpers.
* `ProbabilityTheory.exists_nontrivial_isTwoSidedVerificationCandidate`,
  `ProbabilityTheory.exists_not_isTwoSidedVerificationCandidate`,
  `ProbabilityTheory.exists_nontrivial_isZeroFuelVerificationCandidate`,
  `ProbabilityTheory.exists_not_isZeroFuelVerificationCandidate`: positive and negative witnesses.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Verification Candidate Predicates -/

section Candidates

variable {α lam delta c₀ : ℝ} {Q₀ : ℝ → ℝ} {Qtilde : ℝ → ℝ → ℝ}

/-- A pure zero-fuel candidate value function `Q₀ : ℝ → ℝ` for the discounted optimal stopping
problem with running cost `lam * x ^ 2` and terminal obstacle `delta * x ^ 2`. No fuel derivative
or gradient constraint is required. -/
structure IsZeroFuelVerificationCandidate (α lam delta : ℝ) (Q₀ : ℝ → ℝ) : Prop where
  /-- Nonnegativity on `ℝ`. -/
  nonneg : ∀ x, 0 ≤ Q₀ x
  /-- Global differentiability on `ℝ`. -/
  diff : Differentiable ℝ Q₀
  /-- Continuity of the first derivative. -/
  cont_deriv : Continuous (deriv Q₀)
  /-- Linear growth bound on the first derivative. -/
  growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |deriv Q₀ z| ≤ K * (1 + |z|)
  /-- Quadratic terminal obstacle upper bound. -/
  obstacle : ∀ x, Q₀ x ≤ delta * x ^ 2
  /-- Piecewise-$C^2$ variational inequality off a finite exception set `S`. -/
  variational : ∃ S : Finset ℝ,
    (∀ z ∉ (S : Set ℝ), DifferentiableAt ℝ (deriv Q₀) z) ∧
    ContinuousOn (deriv (deriv Q₀)) (S : Set ℝ)ᶜ ∧
    (∀ R > 0, ∃ M, ∀ z ∈ Set.Icc (-R) R, z ∉ (S : Set ℝ) →
      |deriv (deriv Q₀) z| ≤ M) ∧
    ∀ z ∉ (S : Set ℝ), α * Q₀ z ≤ (1 / 2 : ℝ) * deriv (deriv Q₀) z + lam * z ^ 2

theorem isZeroFuelVerificationCandidate_iff :
    IsZeroFuelVerificationCandidate α lam delta Q₀ ↔
      (∀ x, 0 ≤ Q₀ x) ∧ Differentiable ℝ Q₀ ∧ Continuous (deriv Q₀) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ z, |deriv Q₀ z| ≤ K * (1 + |z|)) ∧
      (∀ x, Q₀ x ≤ delta * x ^ 2) ∧
      (∃ S : Finset ℝ,
        (∀ z ∉ (S : Set ℝ), DifferentiableAt ℝ (deriv Q₀) z) ∧
        ContinuousOn (deriv (deriv Q₀)) (S : Set ℝ)ᶜ ∧
        (∀ R > 0, ∃ M, ∀ z ∈ Set.Icc (-R) R, z ∉ (S : Set ℝ) →
          |deriv (deriv Q₀) z| ≤ M) ∧
        ∀ z ∉ (S : Set ℝ),
          α * Q₀ z ≤ (1 / 2 : ℝ) * deriv (deriv Q₀) z + lam * z ^ 2) :=
  ⟨fun h ↦ ⟨h.nonneg, h.diff, h.cont_deriv, h.growth, h.obstacle, h.variational⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Nonnegativity of `delta` follows automatically from `nonneg` and `obstacle` at `x = 1`. -/
theorem IsZeroFuelVerificationCandidate.delta_nonneg
    (hQ : IsZeroFuelVerificationCandidate α lam delta Q₀) : 0 ≤ delta := by
  have := hQ.nonneg 1; have := hQ.obstacle 1; linarith

/-- One-step discounted heat-semigroup inequality for a zero-fuel candidate. -/
theorem IsZeroFuelVerificationCandidate.heatSemigroup_bound
    (hQ : IsZeroFuelVerificationCandidate α lam delta Q₀) {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    -lam * ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (y ^ 2 + s) ≤
      Real.exp (-α * h) * gaussianHeatSemigroup h Q₀ y - Q₀ y := by
  obtain ⟨K, _, hK⟩ := hQ.growth; obtain ⟨S, hd2, hc2, hb2, hv⟩ := hQ.variational
  exact discounted_gaussianHeatSemigroup_sub_ge_quad hh (A := 0) (B := delta) (K := K) hQ.diff
    hQ.cont_deriv (fun z ↦ by rw [abs_of_nonneg (hQ.nonneg z), zero_add]; exact hQ.obstacle z)
    hK hd2 hc2 hb2 hv y

/-- A two-sided finite-fuel verification candidate `Qtilde : ℝ → ℝ → ℝ` on `ℝ × [0, c₀)`
satisfying joint continuity on `ℝ × [0, c₀)`, Fréchet differentiability on `ℝ × (0, c₀)`,
spatial $C^1$ piecewise-$C^2$ regularity with linear gradient growth, the quadratic obstacle
bound, the variational inequality, and the two-sided fuel-gradient constraint
`|Qtilde_x| + Qtilde_c ≤ 1`. -/
structure IsTwoSidedVerificationCandidate
    (α lam delta c₀ : ℝ) (Qtilde : ℝ → ℝ → ℝ) : Prop where
  /-- Strictly positive fuel domain upper bound `c₀`. -/
  c₀_pos : 0 < c₀
  /-- Nonnegativity on `ℝ × [0, c₀)`. -/
  nonneg : ∀ c ∈ Set.Ico 0 c₀, ∀ x, 0 ≤ Qtilde x c
  /-- Joint continuity on `ℝ × [0, c₀)`. -/
  cont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀)
  /-- Joint Fréchet differentiability on `ℝ × (0, c₀)`. -/
  fderiv_on : ∀ c ∈ Set.Ioo 0 c₀, ∀ x, DifferentiableAt ℝ (Function.uncurry Qtilde) (x, c)
  /-- Spatial differentiability for every `c ∈ [0, c₀)`. -/
  diff_x : ∀ c ∈ Set.Ico 0 c₀, Differentiable ℝ (fun z ↦ Qtilde z c)
  /-- Continuity of the spatial derivative for every `c ∈ [0, c₀)`. -/
  cont_deriv_x : ∀ c ∈ Set.Ico 0 c₀, Continuous (deriv (fun z ↦ Qtilde z c))
  /-- Linear growth bound on the spatial derivative for every `c ∈ [0, c₀)`. -/
  growth_x : ∀ c ∈ Set.Ico 0 c₀,
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |deriv (fun y ↦ Qtilde y c) z| ≤ K * (1 + |z|)
  /-- Quadratic terminal obstacle upper bound on `ℝ × [0, c₀)`. -/
  obstacle : ∀ c ∈ Set.Ico 0 c₀, ∀ x, Qtilde x c ≤ delta * x ^ 2
  /-- Piecewise-$C^2$ variational inequality off a finite set `S` for each `c ∈ [0, c₀)`. -/
  variational : ∀ c ∈ Set.Ico 0 c₀, ∃ S : Finset ℝ,
    (∀ z ∉ (S : Set ℝ), DifferentiableAt ℝ (deriv (fun y ↦ Qtilde y c)) z) ∧
    ContinuousOn (deriv (deriv (fun y ↦ Qtilde y c))) (S : Set ℝ)ᶜ ∧
    (∀ R > 0, ∃ M, ∀ z ∈ Set.Icc (-R) R, z ∉ (S : Set ℝ) →
      |deriv (deriv (fun y ↦ Qtilde y c)) z| ≤ M) ∧
    ∀ z ∉ (S : Set ℝ),
      α * Qtilde z c ≤ (1 / 2 : ℝ) * deriv (deriv (fun y ↦ Qtilde y c)) z + lam * z ^ 2
  /-- Two-sided singular control gradient bound on `ℝ × (0, c₀)`. -/
  grad_bound : ∀ c ∈ Set.Ioo 0 c₀, ∀ x,
    |deriv (fun z ↦ Qtilde z c) x| + deriv (fun u ↦ Qtilde x u) c ≤ 1

theorem isTwoSidedVerificationCandidate_iff :
    IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde ↔
      0 < c₀ ∧ (∀ c ∈ Set.Ico 0 c₀, ∀ x, 0 ≤ Qtilde x c) ∧
      ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀) ∧
      (∀ c ∈ Set.Ioo 0 c₀, ∀ x, DifferentiableAt ℝ (Function.uncurry Qtilde) (x, c)) ∧
      (∀ c ∈ Set.Ico 0 c₀, Differentiable ℝ (fun z ↦ Qtilde z c)) ∧
      (∀ c ∈ Set.Ico 0 c₀, Continuous (deriv (fun z ↦ Qtilde z c))) ∧
      (∀ c ∈ Set.Ico 0 c₀,
        ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |deriv (fun y ↦ Qtilde y c) z| ≤ K * (1 + |z|)) ∧
      (∀ c ∈ Set.Ico 0 c₀, ∀ x, Qtilde x c ≤ delta * x ^ 2) ∧
      (∀ c ∈ Set.Ico 0 c₀, ∃ S : Finset ℝ,
        (∀ z ∉ (S : Set ℝ), DifferentiableAt ℝ (deriv (fun y ↦ Qtilde y c)) z) ∧
        ContinuousOn (deriv (deriv (fun y ↦ Qtilde y c))) (S : Set ℝ)ᶜ ∧
        (∀ R > 0, ∃ M, ∀ z ∈ Set.Icc (-R) R, z ∉ (S : Set ℝ) →
          |deriv (deriv (fun y ↦ Qtilde y c)) z| ≤ M) ∧
        ∀ z ∉ (S : Set ℝ),
          α * Qtilde z c ≤
            (1 / 2 : ℝ) * deriv (deriv (fun y ↦ Qtilde y c)) z + lam * z ^ 2) ∧
      (∀ c ∈ Set.Ioo 0 c₀, ∀ x,
        |deriv (fun z ↦ Qtilde z c) x| + deriv (fun u ↦ Qtilde x u) c ≤ 1) :=
  ⟨fun h ↦ ⟨h.c₀_pos, h.nonneg, h.cont, h.fderiv_on, h.diff_x, h.cont_deriv_x, h.growth_x,
    h.obstacle, h.variational, h.grad_bound⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- Every fixed-fuel slice `x ↦ Qtilde x c` (`c ∈ [0, c₀)`) is a zero-fuel candidate. -/
theorem IsTwoSidedVerificationCandidate.toZeroFuel
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde) {c : ℝ}
    (hc : c ∈ Set.Ico 0 c₀) :
    IsZeroFuelVerificationCandidate α lam delta (fun x ↦ Qtilde x c) :=
  ⟨hQ.nonneg c hc, hQ.diff_x c hc, hQ.cont_deriv_x c hc, hQ.growth_x c hc, hQ.obstacle c hc,
   hQ.variational c hc⟩

/-- Nonnegativity of `delta` follows from any two-sided verification candidate. -/
theorem IsTwoSidedVerificationCandidate.delta_nonneg
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde) : 0 ≤ delta :=
  (hQ.toZeroFuel ⟨le_rfl, hQ.c₀_pos⟩).delta_nonneg

/-- One-step discounted heat-semigroup inequality along any fixed fuel slice `c ∈ [0, c₀)`. -/
theorem IsTwoSidedVerificationCandidate.heatSemigroup_bound
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde)
    {c : ℝ} (hc : c ∈ Set.Ico 0 c₀) {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    -lam * ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (y ^ 2 + s) ≤
      Real.exp (-α * h) * gaussianHeatSemigroup h (fun z ↦ Qtilde z c) y - Qtilde y c :=
  (hQ.toZeroFuel hc).heatSemigroup_bound hh y

/-- Constructor for `IsTwoSidedVerificationCandidate` when `Qtilde` is spatially even on
`ℝ × (0, c₀)` and every fixed-fuel slice satisfies `IsZeroFuelVerificationCandidate`, requiring
the gradient bound only on `[0, ∞) × (0, c₀)`. -/
theorem IsTwoSidedVerificationCandidate.of_even_halfspace (hc₀ : 0 < c₀)
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ c ∈ Set.Ioo 0 c₀, ∀ x,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (x, c))
    (hslice : ∀ c ∈ Set.Ico 0 c₀,
      IsZeroFuelVerificationCandidate α lam delta (fun z ↦ Qtilde z c))
    (heven : ∀ c ∈ Set.Ioo 0 c₀, ∀ x, Qtilde (-x) c = Qtilde x c)
    (hgrad_pos : ∀ c ∈ Set.Ioo 0 c₀, ∀ x, 0 ≤ x →
      |deriv (fun z ↦ Qtilde z c) x| + deriv (fun u ↦ Qtilde x u) c ≤ 1) :
    IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde where
  c₀_pos := hc₀; nonneg c hc := (hslice c hc).nonneg; cont := hcont; fderiv_on := hfderiv
  diff_x c hc := (hslice c hc).diff; cont_deriv_x c hc := (hslice c hc).cont_deriv
  growth_x c hc := (hslice c hc).growth; obstacle c hc := (hslice c hc).obstacle
  variational c hc := (hslice c hc).variational
  grad_bound c hc x := by
    rcases le_total 0 x with hx | hx
    · exact hgrad_pos c hc x hx
    · have hcomp :=
        (((hslice c ⟨hc.1.le, hc.2⟩).diff (-x)).hasDerivAt).comp x (hasDerivAt_neg x)
      have hdx : deriv (fun z ↦ Qtilde z c) x = -deriv (fun z ↦ Qtilde z c) (-x) := by
        have heq : (fun z ↦ Qtilde z c) = (fun z ↦ Qtilde z c) ∘ Neg.neg := by
          ext z; exact (heven c hc z).symm
        rw [congrArg (fun f ↦ deriv f x) heq, hcomp.deriv]; ring
      have hdc : deriv (fun u ↦ Qtilde x u) c = deriv (fun u ↦ Qtilde (-x) u) c :=
        Filter.EventuallyEq.deriv_eq <| by
          filter_upwards [Ioo_mem_nhds hc.1 hc.2] with u hu; exact (heven u hu x).symm
      rw [hdx, abs_neg, hdc]; exact hgrad_pos c hc (-x) (neg_nonneg.mpr hx)

/-- Constructor for `IsTwoSidedVerificationCandidate` when `Qtilde` is spatially even with
nonnegative spatial derivative on `[0, ∞) × (0, c₀)`, so `deriv_x + deriv_c ≤ 1` suffices. -/
theorem IsTwoSidedVerificationCandidate.of_even_halfspace_nonneg_deriv (hc₀ : 0 < c₀)
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ c ∈ Set.Ioo 0 c₀, ∀ x,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (x, c))
    (hslice : ∀ c ∈ Set.Ico 0 c₀,
      IsZeroFuelVerificationCandidate α lam delta (fun z ↦ Qtilde z c))
    (heven : ∀ c ∈ Set.Ioo 0 c₀, ∀ x, Qtilde (-x) c = Qtilde x c)
    (hdx_nn : ∀ c ∈ Set.Ioo 0 c₀, ∀ x, 0 ≤ x → 0 ≤ deriv (fun z ↦ Qtilde z c) x)
    (hgrad_sum : ∀ c ∈ Set.Ioo 0 c₀, ∀ x, 0 ≤ x →
      deriv (fun z ↦ Qtilde z c) x + deriv (fun u ↦ Qtilde x u) c ≤ 1) :
    IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde :=
  of_even_halfspace hc₀ hcont hfderiv hslice heven fun c hc x hx ↦ by
    rw [abs_of_nonneg (hdx_nn c hc x hx)]; exact hgrad_sum c hc x hx

end Candidates

/-! ### Deterministic Diagonal Control-Step Inequality -/

section ControlStep

private lemma twoSided_control_step_unit {α lam delta c₀ : ℝ} {Qtilde : ℝ → ℝ → ℝ}
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde)
    {ε x c d : ℝ} (hε : |ε| ≤ 1) (hc : c ∈ Set.Ico 0 c₀)
    (hd0 : 0 ≤ d) (hdc : d ≤ c) :
    Qtilde x c ≤ Qtilde (x + ε * d) (c - d) + d := by
  let p : ℝ → ℝ × ℝ := fun s ↦ (x + ε * s, c - s)
  let g : ℝ → ℝ := fun s ↦ Qtilde (x + ε * s) (c - s) + s
  have hp_cont : Continuous p :=
    (continuous_const.add (continuous_const.mul continuous_id)).prodMk
      (continuous_const.sub continuous_id)
  have hg_cont : ContinuousOn g (Icc 0 d) :=
    (hQ.cont.comp hp_cont.continuousOn fun s hs ↦
      ⟨trivial, by linarith [hs.2, hdc], by linarith [hs.1, hc.2]⟩).add continuousOn_id
  have hg_deriv : ∀ s ∈ Ioo 0 d,
      HasDerivAt g (ε * deriv (fun z ↦ Qtilde z (c - s)) (x + ε * s) -
        deriv (fun u ↦ Qtilde (x + ε * s) u) (c - s) + 1) s := fun s hs ↦ by
    have hf := (hQ.fderiv_on (c - s) ⟨by linarith [hs.2, hdc], by linarith [hs.1, hc.2]⟩
      (x + ε * s)).hasFDerivAt
    have hp1 : HasDerivAt (fun t : ℝ ↦ x + ε * t) ε s := by
      simpa using ((hasDerivAt_id s).const_mul ε).const_add x
    have hp2 : HasDerivAt (fun t : ℝ ↦ c - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub c
    have hp_d : HasDerivAt p (ε, (-1 : ℝ)) s := hp1.prodMk hp2
    have hι1 : HasDerivAt (fun z : ℝ ↦ (z, c - s)) ((1 : ℝ), (0 : ℝ)) (x + ε * s) :=
      (hasDerivAt_id (x + ε * s)).prodMk (hasDerivAt_const (x + ε * s) (c - s))
    have hι2 : HasDerivAt (fun u : ℝ ↦ (x + ε * s, u)) ((0 : ℝ), (1 : ℝ)) (c - s) :=
      (hasDerivAt_const (c - s) (x + ε * s)).prodMk (hasDerivAt_id (c - s))
    have hval : fderiv ℝ (Function.uncurry Qtilde) (p s) (ε, (-1 : ℝ)) =
        ε * deriv (fun z ↦ Qtilde z (c - s)) (x + ε * s) -
          deriv (fun u ↦ Qtilde (x + ε * s) u) (c - s) := by
      rw [show (ε, (-1 : ℝ)) =
            ε • ((1 : ℝ), (0 : ℝ)) + (-1 : ℝ) • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        (hf.comp_hasDerivAt (x + ε * s) hι1).deriv.symm,
        (hf.comp_hasDerivAt (c - s) hι2).deriv.symm]
      change ε * deriv (fun z ↦ Qtilde z (c - s)) (x + ε * s) +
        (-1 : ℝ) * deriv (fun u ↦ Qtilde (x + ε * s) u) (c - s) = _
      ring
    exact ((hf.comp_hasDerivAt s hp_d).add (hasDerivAt_id s)).congr_deriv (by rw [hval])
  have hmono : MonotoneOn g (Icc 0 d) := monotoneOn_of_deriv_nonneg (convex_Icc 0 d) hg_cont
    (by
      rw [interior_Icc]
      exact fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]; intro s hs; rw [(hg_deriv s hs).deriv]
      have hgb := hQ.grad_bound (c - s) ⟨by linarith [hs.2, hdc], by linarith [hs.1, hc.2]⟩
        (x + ε * s)
      set dx := deriv (fun z ↦ Qtilde z (c - s)) (x + ε * s)
      have h1 := neg_le_abs (ε * dx); rw [abs_mul] at h1
      linarith [mul_le_mul_of_nonneg_right hε (abs_nonneg dx)])
  simpa [g] using hmono (left_mem_Icc.mpr hd0) (right_mem_Icc.mpr hd0) hd0

/-- Deterministic diagonal control-step inequality for a two-sided verification candidate:
for any `c ∈ [0, c₀)` and fuel expenditures `dPos, dNeg ≥ 0` with `dPos + dNeg ≤ c`,
`Qtilde x c ≤ Qtilde (x + dPos - dNeg) (c - (dPos + dNeg)) + (dPos + dNeg)`.
Handles hitting the zero-fuel boundary `c - (dPos + dNeg) = 0` without differentiability at `0`. -/
theorem twoSided_control_step_le {α lam delta c₀ : ℝ} {Qtilde : ℝ → ℝ → ℝ}
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde)
    {x c dPos dNeg : ℝ} (hc : c ∈ Set.Ico 0 c₀) (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg)
    (hsum : dPos + dNeg ≤ c) :
    Qtilde x c ≤ Qtilde (x + dPos - dNeg) (c - (dPos + dNeg)) + (dPos + dNeg) := by
  have h1 := twoSided_control_step_unit hQ (ε := -1) (x := x) (c := c) (d := dNeg)
    (by norm_num) hc hdNeg (by linarith)
  have h2 := twoSided_control_step_unit hQ (ε := 1) (x := x - dNeg) (c := c - dNeg) (d := dPos)
    (by norm_num) ⟨by linarith, by linarith [hc.2]⟩ hdPos (by linarith)
  rw [show x + (-1 : ℝ) * dNeg = x - dNeg by ring] at h1
  rw [show (x - dNeg) + (1 : ℝ) * dPos = x + dPos - dNeg by ring,
    show (c - dNeg) - dPos = c - (dPos + dNeg) by ring] at h2
  linarith

end ControlStep

/-! ### Measurable Zero-Extension and One-Step Conditional Brownian Inequality -/

section BrownianStep

/-- Zero-extension of a two-variable function `Q : ℝ → ℝ → ℝ` outside `Set.univ ×ˢ I`,
returning `Q p.1 p.2` when `p.2 ∈ I` and `0` otherwise. -/
@[expose]
def sliceExtendZero (I : Set ℝ) (Q : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ := by
  classical exact if p.2 ∈ I then Q p.1 p.2 else 0

theorem sliceExtendZero_def (I : Set ℝ) (Q : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    sliceExtendZero I Q p = by classical exact if p.2 ∈ I then Q p.1 p.2 else 0 := rfl

@[simp]
theorem sliceExtendZero_of_mem {I : Set ℝ} {Q : ℝ → ℝ → ℝ} {y u : ℝ} (hu : u ∈ I) :
    sliceExtendZero I Q (y, u) = Q y u := by
  classical exact ite_eq_left hu

@[simp]
theorem sliceExtendZero_of_notMem {I : Set ℝ} {Q : ℝ → ℝ → ℝ} {y u : ℝ} (hu : u ∉ I) :
    sliceExtendZero I Q (y, u) = 0 := by
  classical exact ite_eq_right hu

/-- If `I` is measurable and `Q` is jointly continuous on `ℝ × I`, then `sliceExtendZero I Q` is
jointly Borel measurable on `ℝ × ℝ`. -/
theorem measurable_sliceExtendZero {I : Set ℝ} (hI : MeasurableSet I) {Q : ℝ → ℝ → ℝ}
    (hQ : ContinuousOn (Function.uncurry Q) (Set.univ ×ˢ I)) :
    Measurable (sliceExtendZero I Q) := by
  classical
  have heq : sliceExtendZero I Q = (Set.univ ×ˢ I).piecewise (Function.uncurry Q) 0 := by
    ext ⟨y, u⟩; simp [sliceExtendZero, Set.piecewise, Set.mem_prod]
  rw [heq]; exact hQ.measurable_piecewise continuousOn_const (MeasurableSet.univ.prod hI)

/-- Nonnegativity and quadratic upper bound transferred from `ℝ × I` to `sliceExtendZero I Q`. -/
theorem sliceExtendZero_bounds {I : Set ℝ} {delta : ℝ} (hdelta : 0 ≤ delta)
    {Q : ℝ → ℝ → ℝ} (hnn : ∀ u ∈ I, ∀ y, 0 ≤ Q y u)
    (hobs : ∀ u ∈ I, ∀ y, Q y u ≤ delta * y ^ 2) (p : ℝ × ℝ) :
    0 ≤ sliceExtendZero I Q p ∧ sliceExtendZero I Q p ≤ delta * p.1 ^ 2 := by
  classical rcases p with ⟨y, u⟩; by_cases hu : u ∈ I
  · simp [sliceExtendZero_of_mem hu, hnn u hu y, hobs u hu y]
  · simp [sliceExtendZero_of_notMem hu, mul_nonneg hdelta (sq_nonneg y)]

/-- Second-moment integrability and identity `∫ ω, X ω ^ 2 ∂P = v` for a centered Gaussian random
variable with law `gaussianReal 0 v`. -/
theorem integrable_sq_of_hasLaw_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    Integrable (fun ω ↦ X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = (v : ℝ) := by
  have hint : Integrable (fun ω ↦ X ω ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using hX.hasGaussianLaw.memLp_two.integrable_sq
  have heq : ∫ ω, X ω ^ 2 ∂P = ∫ z, z ^ 2 ∂gaussianReal 0 v := by
    rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]
  have hv : ∫ z, z ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa only [integral_id_gaussianReal, sub_zero] using h
  exact ⟨hint, heq.trans hv⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {α lam delta c₀ : ℝ} {Qtilde : ℝ → ℝ → ℝ} {Q₀ : ℝ → ℝ}

private lemma gaussian_slice_integrable {I : Set ℝ} {v : ℝ≥0} (hdelta : 0 ≤ delta)
    (hQ_cont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ I))
    (hQ_nn : ∀ u ∈ I, ∀ y, 0 ≤ Qtilde y u)
    (hQ_obs : ∀ u ∈ I, ∀ y, Qtilde y u ≤ delta * y ^ 2) :
    (∀ y : ℝ, Integrable (fun z ↦ delta * (y + z) ^ 2) (gaussianReal 0 v)) ∧
    (∀ u ∈ I, ∀ y : ℝ, Integrable (fun z ↦ Qtilde (y + z) u) (gaussianReal 0 v)) := by
  have hdom : ∀ y : ℝ, Integrable (fun z ↦ delta * (y + z) ^ 2) (gaussianReal 0 v) :=
    fun y ↦ ((integrable_const (y ^ 2)).add
      (integrable_sq_of_hasLaw_gaussian (HasLaw.id (μ := gaussianReal 0 v))).1).const_mul
      (2 * delta) |>.mono' (by fun_prop) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdelta (sq_nonneg _))]
        simp only [Pi.add_apply, id_eq]; nlinarith [sq_nonneg (y - z)])
  refine ⟨hdom, fun u hu y ↦ (hdom y).mono'
    (continuousOn_univ.mp (hQ_cont.comp ((continuous_const.add continuous_id).prodMk
      continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hu⟩)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hQ_nn u hu (y + z))]; exact hQ_obs u hu (y + z))⟩

private lemma setIntegral_comp_add_eq_heatSemigroup (hW : IsFilteredPreBrownianReal ℱ W P)
    {t₁ t₂ : ℝ≥0} (ht : t₁ < t₂) {A : Set Ω} (hA : MeasurableSet[ℱ t₁] A)
    {Y C : Ω → ℝ} (hY : Measurable[ℱ t₁] Y) (hC : Measurable[ℱ t₁] C)
    {I : Set ℝ} (hI : MeasurableSet I) (hC_mem : ∀ᵐ ω ∂P, C ω ∈ I)
    (hY_sq : Integrable (fun ω ↦ Y ω ^ 2) P) (hdelta : 0 ≤ delta)
    (hQ_cont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ I))
    (hQ_nn : ∀ u ∈ I, ∀ y, 0 ≤ Qtilde y u)
    (hQ_obs : ∀ u ∈ I, ∀ y, Qtilde y u ≤ delta * y ^ 2) :
    let h : ℝ := (t₂ : ℝ) - (t₁ : ℝ)
    IntegrableOn (fun ω ↦ Qtilde (Y ω + (W t₂ ω - W t₁ ω)) (C ω)) A P ∧
    IntegrableOn (fun ω ↦ gaussianHeatSemigroup h (fun z ↦ Qtilde z (C ω)) (Y ω)) A P ∧
    ∫ ω in A, Qtilde (Y ω + (W t₂ ω - W t₁ ω)) (C ω) ∂P =
      ∫ ω in A, gaussianHeatSemigroup h (fun z ↦ Qtilde z (C ω)) (Y ω) ∂P := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  set h : ℝ := (t₂ : ℝ) - (t₁ : ℝ)
  have hh_pos : 0 < h := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  have hv_eq : h.toNNReal = t₂ - t₁ := by
    ext; rw [Real.coe_toNNReal h hh_pos.le, NNReal.coe_sub ht.le]
  let ΔW : Ω → ℝ := fun ω ↦ W t₂ ω - W t₁ ω
  have hAm := ℱ.le t₁ _ hA
  have hΔWm : Measurable ΔW :=
    ((hW.adapted t₂).mono (ℱ.le t₂) le_rfl).sub ((hW.adapted t₁).mono (ℱ.le t₁) le_rfl)
  have hQ'_meas := measurable_sliceExtendZero hI hQ_cont
  let X : Ω → (ℝ × ℝ) × ℝ := fun ω ↦ ((Y ω, C ω), if ω ∈ A then 1 else 0)
  have hX_F : Measurable[ℱ t₁] X :=
    (hY.prodMk hC).prodMk (Measurable.ite hA measurable_const measurable_const)
  have hXm := hX_F.mono (ℱ.le t₁) le_rfl
  have hmap_prod : P.map (fun ω ↦ (X ω, ΔW ω)) = (P.map X).prod (P.map ΔW) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hΔWm.aemeasurable).mp
      (indep_of_indep_of_le_right (hW.indep_sub ht.le) hX_F.comap_le).symm
  have hlaw : HasLaw ΔW (gaussianReal 0 (t₂ - t₁)) P := hW.hasLaw_sub_of_le ht.le
  let G : ((ℝ × ℝ) × ℝ) × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (p.1.2 * sliceExtendZero I Qtilde (p.1.1.1 + p.2, p.1.1.2))
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp <|
    (measurable_snd.comp measurable_fst).mul <| hQ'_meas.comp <|
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).add measurable_snd).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have : IsFiniteMeasure (P.map X) := P.isFiniteMeasure_map X
  have : IsFiniteMeasure (P.map ΔW) := P.isFiniteMeasure_map ΔW
  have htonelli : ∫⁻ ω, G (X ω, ΔW ω) ∂P =
      ∫⁻ ω, (∫⁻ z, G (X ω, z) ∂gaussianReal 0 (t₂ - t₁)) ∂P := by
    rw [← lintegral_map hG_meas (hXm.prodMk hΔWm), hmap_prod,
      lintegral_prod G hG_meas.aemeasurable, lintegral_map hG_meas.lintegral_prod_right' hXm,
      hlaw.map_eq]
  obtain ⟨hdom_g, hint_slice⟩ :=
    gaussian_slice_integrable (v := t₂ - t₁) hdelta hQ_cont hQ_nn hQ_obs
  have hinner : ∀ u ∈ I, ∀ y,
      ∫⁻ z, ENNReal.ofReal (sliceExtendZero I Qtilde (y + z, u)) ∂gaussianReal 0 (t₂ - t₁) =
        ENNReal.ofReal (gaussianHeatSemigroup h (Qtilde · u) y) := fun u hu y ↦ by
    rw [gaussianHeatSemigroup_eq_integral_add hh_pos, hv_eq, ofReal_integral_eq_lintegral_ofReal
      (hint_slice u hu y) (ae_of_all _ fun z ↦ hQ_nn u hu _)]
    exact lintegral_congr fun z ↦ by rw [sliceExtendZero_of_mem hu]
  have hheat_nn : ∀ u ∈ I, ∀ y, 0 ≤ gaussianHeatSemigroup h (Qtilde · u) y :=
    fun u hu y ↦ by
      rw [gaussianHeatSemigroup_eq_integral_add hh_pos]
      exact integral_nonneg fun z ↦ hQ_nn u hu _
  have hint_lhs : IntegrableOn (fun ω ↦ Qtilde (Y ω + ΔW ω) (C ω)) A P :=
    (((hY_sq.add (integrable_sq_of_hasLaw_gaussian hlaw).1).const_mul (2 * delta)).mono'
      (hQ'_meas.comp (((hY.mono (ℱ.le t₁) le_rfl).add hΔWm).prodMk
        (hC.mono (ℱ.le t₁) le_rfl))).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_apply, Pi.add_apply]
        obtain ⟨h1, h2⟩ := sliceExtendZero_bounds hdelta hQ_nn hQ_obs (Y ω + ΔW ω, C ω)
        rw [Real.norm_eq_abs, abs_of_nonneg h1]
        have h3 : delta * (Y ω + ΔW ω) ^ 2 ≤ 2 * delta * (Y ω ^ 2 + ΔW ω ^ 2) := by
          nlinarith [sq_nonneg (Y ω - ΔW ω)]
        exact h2.trans h3)).integrableOn.congr_fun_ae
      (ae_restrict_of_ae (hC_mem.mono fun ω hω ↦ sliceExtendZero_of_mem hω))
  have hint_rhs :
      IntegrableOn (fun ω ↦ gaussianHeatSemigroup h (Qtilde · (C ω)) (Y ω)) A P := by
    have hae_eq :
        (fun ω ↦ (∫⁻ z, G (X ω, z) ∂gaussianReal 0 (t₂ - t₁)).toReal) =ᵐ[P.restrict A]
          fun ω ↦ gaussianHeatSemigroup h (Qtilde · (C ω)) (Y ω) := by
      filter_upwards [ae_restrict_mem hAm, ae_restrict_of_ae hC_mem] with ω hAω hω
      simp only [G, X, ite_eq_left hAω, one_mul]
      rw [hinner (C ω) hω (Y ω), ENNReal.toReal_ofReal (hheat_nn (C ω) hω (Y ω))]
    refine ((hY_sq.add (integrable_const h)).const_mul delta).integrableOn.mono'
      (((hG_meas.lintegral_prod_right'.comp hXm).ennreal_toReal).aestronglyMeasurable.congr hae_eq)
      (ae_restrict_of_ae (hC_mem.mono fun ω hω ↦ by
        simp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (hheat_nn (C ω) hω (Y ω)),
          gaussianHeatSemigroup_eq_integral_add hh_pos, hv_eq,
          ← gaussianHeatSemigroup_mul_sq hh_pos.le delta (Y ω),
          gaussianHeatSemigroup_eq_integral_add hh_pos, hv_eq]
        exact integral_mono (hint_slice (C ω) hω (Y ω)) (hdom_g (Y ω))
          fun z ↦ hQ_obs (C ω) hω _))
  have heq_l : ∫⁻ ω in A, ENNReal.ofReal (Qtilde (Y ω + ΔW ω) (C ω)) ∂P =
      ∫⁻ ω in A, ENNReal.ofReal (gaussianHeatSemigroup h (Qtilde · (C ω)) (Y ω)) ∂P := by
    rw [← lintegral_indicator hAm, ← lintegral_indicator hAm]
    calc _ = ∫⁻ ω, G (X ω, ΔW ω) ∂P := lintegral_congr_ae (hC_mem.mono fun ω hω ↦ by
            by_cases hAω : ω ∈ A <;> simp [G, X, hAω, sliceExtendZero_of_mem hω])
      _ = ∫⁻ ω, (∫⁻ z, G (X ω, z) ∂gaussianReal 0 (t₂ - t₁)) ∂P := htonelli
      _ = _ := lintegral_congr_ae (hC_mem.mono fun ω hω ↦ by
            by_cases hAω : ω ∈ A
            · simp only [G, X, ite_eq_left hAω, one_mul, indicator_of_mem hAω]
              exact hinner _ hω _
            · simp [G, X, hAω])
  have hnn1 : 0 ≤ᵐ[P.restrict A] fun ω ↦ Qtilde (Y ω + ΔW ω) (C ω) :=
    ae_restrict_of_ae (hC_mem.mono fun ω hω ↦ hQ_nn (C ω) hω _)
  have hnn2 : 0 ≤ᵐ[P.restrict A] fun ω ↦ gaussianHeatSemigroup h (Qtilde · (C ω)) (Y ω) :=
    ae_restrict_of_ae (hC_mem.mono fun ω hω ↦ hheat_nn (C ω) hω _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs hnn1,
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn2] at heq_l
  exact ⟨hint_lhs, hint_rhs, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn1)
    (integral_nonneg_of_ae hnn2)).mp heq_l⟩

/-- General one-step conditional Brownian inequality on `[t₁, t₂]` for a slice-continuous,
nonnegative, quadratically bounded observable `Qtilde` on `ℝ × I` satisfying the discounted
heat-semigroup inequality along every slice `u ∈ I`. -/
theorem brownian_step_le_of_heat (hW : IsFilteredPreBrownianReal ℱ W P)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) {A : Set Ω} (hA : MeasurableSet[ℱ t₁] A)
    {Y C : Ω → ℝ} (hY : Measurable[ℱ t₁] Y) (hC : Measurable[ℱ t₁] C)
    {I : Set ℝ} (hI : MeasurableSet I) (hC_mem : ∀ᵐ ω ∂P, C ω ∈ I)
    (hY_sq : Integrable (fun ω ↦ Y ω ^ 2) P) (hdelta : 0 ≤ delta)
    (hQ_cont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ I))
    (hQ_nn : ∀ u ∈ I, ∀ y, 0 ≤ Qtilde y u)
    (hQ_obs : ∀ u ∈ I, ∀ y, Qtilde y u ≤ delta * y ^ 2)
    (hQ_heat : ∀ u ∈ I, ∀ y,
      -lam * ∫ s in (0 : ℝ)..((t₂ : ℝ) - (t₁ : ℝ)), Real.exp (-α * s) * (y ^ 2 + s) ≤
        Real.exp (-α * ((t₂ : ℝ) - (t₁ : ℝ))) *
          gaussianHeatSemigroup ((t₂ : ℝ) - (t₁ : ℝ)) (Qtilde · u) y - Qtilde y u) :
    Real.exp (-α * (t₁ : ℝ)) * ∫ ω in A, Qtilde (Y ω) (C ω) ∂P ≤
      Real.exp (-α * (t₂ : ℝ)) *
        ∫ ω in A, Qtilde (Y ω + (W t₂ ω - W t₁ ω)) (C ω) ∂P +
      lam * ∫ ω in A,
        (∫ u in (t₁ : ℝ)..(t₂ : ℝ),
          Real.exp (-α * u) * (Y ω ^ 2 + (u - (t₁ : ℝ)))) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · set h : ℝ := (t₂ : ℝ) - (t₁ : ℝ)
    obtain ⟨_, hint_rhs, heq_heat⟩ := setIntegral_comp_add_eq_heatSemigroup hW hlt hA hY hC hI
      hC_mem hY_sq hdelta hQ_cont hQ_nn hQ_obs
    have hint_lhs : IntegrableOn (fun ω ↦ Qtilde (Y ω) (C ω)) A P :=
      ((hY_sq.const_mul delta).mono' ((measurable_sliceExtendZero hI hQ_cont).comp
        ((hY.mono (ℱ.le t₁) le_rfl).prodMk (hC.mono (ℱ.le t₁) le_rfl))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          obtain ⟨h1, h2⟩ := sliceExtendZero_bounds hdelta hQ_nn hQ_obs (Y ω, C ω)
          simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg h1] using h2)
        ).integrableOn.congr_fun_ae
          (ae_restrict_of_ae (hC_mem.mono fun ω hω ↦ sliceExtendZero_of_mem hω))
    let c₁ := ∫ s in (0 : ℝ)..h, Real.exp (-α * s)
    let c₂ := ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * s
    have hrun_eq : ∀ y : ℝ,
        ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (y ^ 2 + s) = c₁ * y ^ 2 + c₂ := fun y ↦ by
      rw [show (fun s : ℝ ↦ Real.exp (-α * s) * (y ^ 2 + s)) =
          fun s ↦ Real.exp (-α * s) * y ^ 2 + Real.exp (-α * s) * s by ext s; ring,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 h)
          (Continuous.intervalIntegrable (by fun_prop) 0 h), intervalIntegral.integral_mul_const]
    have hint_run :
        IntegrableOn (fun ω ↦ ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (Y ω ^ 2 + s)) A P := by
      simp_rw [hrun_eq]; exact ((hY_sq.const_mul c₁).add (integrable_const c₂)).integrableOn
    have hpt : ∀ᵐ ω ∂P.restrict A, Qtilde (Y ω) (C ω) ≤ Real.exp (-α * h) *
        gaussianHeatSemigroup h (fun z ↦ Qtilde z (C ω)) (Y ω) +
        lam * ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (Y ω ^ 2 + s) :=
      ae_restrict_of_ae (hC_mem.mono fun ω hω ↦ by
        have hh := hQ_heat (C ω) hω (Y ω); linarith)
    have hstep := integral_mono_ae hint_lhs
      ((hint_rhs.const_mul (Real.exp (-α * h))).add (hint_run.const_mul lam)) hpt
    simp only [Pi.add_apply] at hstep
    rw [integral_add (hint_rhs.const_mul _) (hint_run.const_mul lam), integral_const_mul,
      integral_const_mul] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-α * (t₁ : ℝ))).le
    rw [mul_add, ← mul_assoc, ← Real.exp_add,
      show -α * (t₁ : ℝ) + -α * h = -α * (t₂ : ℝ) by dsimp only [h]; ring,
      ← heq_heat, mul_left_comm (Real.exp (-α * (t₁ : ℝ))) lam] at hmul
    have hrhs_eq : Real.exp (-α * (t₁ : ℝ)) *
        ∫ ω in A, (∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (Y ω ^ 2 + s)) ∂P =
        ∫ ω in A, (∫ u in (t₁ : ℝ)..(t₂ : ℝ),
          Real.exp (-α * u) * (Y ω ^ 2 + (u - (t₁ : ℝ)))) ∂P := by
      rw [← integral_const_mul]; congr 1; ext ω; rw [← intervalIntegral.integral_const_mul]
      have hshift := intervalIntegral.integral_comp_add_left
        (fun u : ℝ ↦ Real.exp (-α * u) * (Y ω ^ 2 + (u - (t₁ : ℝ))))
        (t₁ : ℝ) (a := 0) (b := h)
      simp only [add_zero, show (t₁ : ℝ) + h = (t₂ : ℝ) by dsimp only [h]; ring] at hshift
      rw [← hshift]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [add_sub_cancel_left, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hrhs_eq] at hmul; exact hmul

/-- One-step conditional Brownian inequality for a two-sided verification candidate on
`[t₁, t₂]`. -/
theorem twoSided_brownian_step_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) {A : Set Ω} (hA : MeasurableSet[ℱ t₁] A)
    {Y C : Ω → ℝ} (hY : Measurable[ℱ t₁] Y) (hC : Measurable[ℱ t₁] C)
    (hC_mem : ∀ᵐ ω ∂P, C ω ∈ Set.Ico 0 c₀)
    (hY_sq : Integrable (fun ω ↦ Y ω ^ 2) P) :
    Real.exp (-α * (t₁ : ℝ)) * ∫ ω in A, Qtilde (Y ω) (C ω) ∂P ≤
      Real.exp (-α * (t₂ : ℝ)) *
        ∫ ω in A, Qtilde (Y ω + (W t₂ ω - W t₁ ω)) (C ω) ∂P +
      lam * ∫ ω in A,
        (∫ u in (t₁ : ℝ)..(t₂ : ℝ),
          Real.exp (-α * u) * (Y ω ^ 2 + (u - (t₁ : ℝ)))) ∂P :=
  brownian_step_le_of_heat hW ht hA hY hC measurableSet_Ico hC_mem hY_sq hQ.delta_nonneg
    hQ.cont hQ.nonneg hQ.obstacle fun _ hu y ↦
      hQ.heatSemigroup_bound hu (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)) y

/-- One-step Brownian inequality for a zero-fuel verification candidate on `[t₁, t₂]`. -/
theorem zeroFuel_brownian_step_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hQ : IsZeroFuelVerificationCandidate α lam delta Q₀)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) {A : Set Ω} (hA : MeasurableSet[ℱ t₁] A)
    {Y : Ω → ℝ} (hY : Measurable[ℱ t₁] Y) (hY_sq : Integrable (fun ω ↦ Y ω ^ 2) P) :
    Real.exp (-α * (t₁ : ℝ)) * ∫ ω in A, Q₀ (Y ω) ∂P ≤
      Real.exp (-α * (t₂ : ℝ)) * ∫ ω in A, Q₀ (Y ω + (W t₂ ω - W t₁ ω)) ∂P +
      lam * ∫ ω in A,
        (∫ u in (t₁ : ℝ)..(t₂ : ℝ),
          Real.exp (-α * u) * (Y ω ^ 2 + (u - (t₁ : ℝ)))) ∂P :=
  brownian_step_le_of_heat (Qtilde := fun z _ ↦ Q₀ z) hW ht hA hY measurable_const
    (measurableSet_singleton 0) (ae_of_all _ fun _ ↦ rfl) hY_sq hQ.delta_nonneg
    (hQ.diff.continuous.comp continuous_fst).continuousOn
    (fun _ _ x ↦ hQ.nonneg x) (fun _ _ x ↦ hQ.obstacle x)
    (fun _ _ y ↦ hQ.heatSemigroup_bound (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)) y)

end BrownianStep

/-! ### Controlled-Process $L^2$ Bounds and Combined One-Step Inequality -/

section ControlledOneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {α lam delta x c : ℝ} {I : Set ℝ} {Qtilde : ℝ → ℝ → ℝ}
  {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0}

/-- Pointwise quadratic bound on the controlled state `Y t ω` in terms of `x`, `W t ω`, and the
fuel budget `c`. -/
theorem controlledPosition_sq_le {t : ℝ≥0} {ω : Ω} (habs : |ξPos ω t - ξNeg ω t| ≤ c) :
    controlledPosition x W ξPos ξNeg t ω ^ 2 ≤ 3 * (x ^ 2 + W t ω ^ 2 + c ^ 2) := by
  have hd : (ξPos ω t - ξNeg ω t) ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (ξPos ω t - ξNeg ω t)]) habs
  have hY : controlledPosition x W ξPos ξNeg t ω = x + W t ω + (ξPos ω t - ξNeg ω t) := by
    simp only [controlledPosition_def]; ring
  rw [hY]; nlinarith [sq_nonneg (x - W t ω), sq_nonneg (W t ω - (ξPos ω t - ξNeg ω t)),
    sq_nonneg ((ξPos ω t - ξNeg ω t) - x)]

/-- Square integrability of the controlled position at any fixed time `t : ℝ≥0`. -/
theorem integrable_controlledPosition_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (t : ℝ≥0) :
    Integrable (fun ω ↦ controlledPosition x W ξPos ξNeg t ω ^ 2) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact ((((integrable_const (x ^ 2)).add
    (integrable_sq_of_hasLaw_gaussian (hW.hasLaw_eval t)).1).add
    (integrable_const (c ^ 2))).const_mul 3).mono'
    (((adapted_controlledPosition hW.adapted hξ t).mono (ℱ.le t) le_rfl).pow_const
      2).aestronglyMeasurable
    (hξ.ae_abs_sub_le_fuel.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [Pi.add_apply]; exact controlledPosition_sq_le (hω t))

/-- Integrability of the discounted slice-extended candidate evaluated along the controlled state
and remaining fuel at any time `t : ℝ≥0`. -/
theorem integrable_discounted_sliceExtendZero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hα : 0 ≤ α) (hdelta : 0 ≤ delta) (hI : MeasurableSet I)
    (hQ_cont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ I))
    (hQ_nn : ∀ u ∈ I, ∀ y, 0 ≤ Qtilde y u)
    (hQ_obs : ∀ u ∈ I, ∀ y, Qtilde y u ≤ delta * y ^ 2)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (t : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (-α * (t : ℝ)) *
      sliceExtendZero I Qtilde (controlledPosition x W ξPos ξNeg t ω,
        remainingFuel c ξPos ξNeg t ω)) P :=
  ((integrable_controlledPosition_sq (x := x) hW hξ t).const_mul delta).mono'
    (measurable_const.mul ((measurable_sliceExtendZero hI hQ_cont).comp
      (((adapted_controlledPosition hW.adapted hξ t).mono (ℱ.le t) le_rfl).prodMk
        ((adapted_remainingFuel hξ t).mono (ℱ.le t) le_rfl)))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      obtain ⟨h1, h2⟩ := sliceExtendZero_bounds hdelta hQ_nn hQ_obs
        (controlledPosition x W ξPos ξNeg t ω, remainingFuel c ξPos ξNeg t ω)
      have he : Real.exp (-α * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t])
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1)]
      exact (mul_le_mul he h2 h1 zero_le_one).trans_eq (one_mul _))

private lemma running_step_integral_le [IsProbabilityMeasure P] (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {t1 t2 : ℝ≥0} (ht : t1 ≤ t2) {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ f ω ^ 2) P) :
    lam * ∫ ω in A, (∫ u in (t1 : ℝ)..(t2 : ℝ),
        Real.exp (-α * u) * (f ω ^ 2 + (u - (t1 : ℝ)))) ∂P ≤
      (∫ ω in A, (∫ u in (t1 : ℝ)..(t2 : ℝ), Real.exp (-α * u)) * lam * f ω ^ 2 ∂P) +
      lam * ((t2 : ℝ) - (t1 : ℝ)) ^ 2 := by
  set hstep := (t2 : ℝ) - (t1 : ℝ)
  let c_e := ∫ u in (t1 : ℝ)..(t2 : ℝ), Real.exp (-α * u)
  let c_err := ∫ u in (t1 : ℝ)..(t2 : ℝ), Real.exp (-α * u) * (u - (t1 : ℝ))
  have hce_err : c_err ≤ hstep ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (NNReal.coe_le_coe.mpr ht)
      ((by fun_prop : Continuous fun u : ℝ ↦
        Real.exp (-α * u) * (u - (t1 : ℝ))).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := hstep)) fun u hu ↦ by
      have he : Real.exp (-α * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hu.1, NNReal.coe_nonneg t1])
      calc _ ≤ 1 * (u - (t1 : ℝ)) := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hu.1)
        _ ≤ hstep := by linarith [hu.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    calc c_err ≤ hstep * hstep := by simpa [c_err, hstep] using hm
      _ = hstep ^ 2 := (sq hstep).symm
  have hsp : ∀ ω, ∫ u in (t1 : ℝ)..(t2 : ℝ),
      Real.exp (-α * u) * (f ω ^ 2 + (u - (t1 : ℝ))) = c_e * f ω ^ 2 + c_err := fun ω ↦ by
    rw [show (fun u : ℝ ↦ Real.exp (-α * u) * (f ω ^ 2 + (u - (t1 : ℝ)))) =
        fun u ↦ Real.exp (-α * u) * f ω ^ 2 +
          Real.exp (-α * u) * (u - (t1 : ℝ)) by ext u; ring,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const]
  simp_rw [hsp]
  rw [integral_add (hf.const_mul c_e).integrableOn (integrableOn_const (by simp)),
    mul_add, setIntegral_const, smul_eq_mul, ← integral_const_mul]
  have h1 : ∫ ω in A, lam * (c_e * f ω ^ 2) ∂P = ∫ ω in A, c_e * lam * f ω ^ 2 ∂P :=
    setIntegral_congr_fun hA fun _ _ ↦ by ring
  have hc_err_nn : 0 ≤ c_err := intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr ht)
    fun _ hu ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hu.1)
  have hP_le : P.real A ≤ 1 := by
    rw [← probReal_univ (μ := P)]; exact measureReal_mono (subset_univ _)
  have h2 : lam * (P.real A * c_err) ≤ lam * hstep ^ 2 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hP_le hc_err_nn).trans (by rw [one_mul]; exact hce_err)) hlam
  linarith

/-- Combined one-step stochastic control inequality on `[t1, t2]` for an admissible finite-fuel
control `(ξPos, ξNeg)` and an `ℱ t1`-measurable event `A`: bounds the discounted drop in
`sliceExtendZero I Qtilde` along `(controlledPosition, remainingFuel)` by the discounted fuel
increments, the left-point running cost integral, and the quadratic discretization error
`lam * (t2 - t1) ^ 2`. -/
theorem finiteFuel_oneStep_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta)
    (hI : MeasurableSet I) (hI_sub : Set.Icc 0 c ⊆ I)
    (hQ_cont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ I))
    (hQ_nn : ∀ u ∈ I, ∀ y, 0 ≤ Qtilde y u)
    (hQ_obs : ∀ u ∈ I, ∀ y, Qtilde y u ≤ delta * y ^ 2)
    (hQ_ctrl : ∀ y u dPos dNeg, 0 ≤ u → u ≤ c → 0 ≤ dPos → 0 ≤ dNeg → dPos + dNeg ≤ u →
      Qtilde y u ≤ Qtilde (y + dPos - dNeg) (u - (dPos + dNeg)) + (dPos + dNeg))
    (hQ_heat : ∀ u ∈ I, ∀ h ≥ 0, ∀ y,
      -lam * ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (y ^ 2 + s) ≤
        Real.exp (-α * h) * gaussianHeatSemigroup h (Qtilde · u) y - Qtilde y u)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) {t1 t2 : ℝ≥0} (ht : t1 ≤ t2)
    {A : Set Ω} (hA : MeasurableSet[ℱ t1] A) :
    let Y := controlledPosition x W ξPos ξNeg
    let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦
      Real.exp (-α * (t : ℝ)) *
        sliceExtendZero I Qtilde (Y t ω, remainingFuel c ξPos ξNeg t ω)
    ∫ ω in A, (Z t1 ω - Z t2 ω) ∂P ≤
      (∫ ω in A, Real.exp (-α * (t2 : ℝ)) * (ξPos ω t2 - ξPos ω t1) ∂P) +
      (∫ ω in A, Real.exp (-α * (t2 : ℝ)) * (ξNeg ω t2 - ξNeg ω t1) ∂P) +
      (∫ ω in A, (∫ u in (t1 : ℝ)..(t2 : ℝ), Real.exp (-α * u)) * lam * Y t1 ω ^ 2 ∂P) +
      lam * ((t2 : ℝ) - (t1 : ℝ)) ^ 2 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Y Z
  have hY_sq := fun t ↦ integrable_controlledPosition_sq (x := x) hW hξ t
  have hξP : ∀ t, Integrable (fun ω ↦ ξPos ω t) P := fun t ↦
    (integrable_const c).mono' ((hξ.adaptedPos t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
      (hξ.ae_le_fuel_pos.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hξ.nonneg_pos ω t)]; exact hω t)
  have hξN : ∀ t, Integrable (fun ω ↦ ξNeg ω t) P := fun t ↦
    (integrable_const c).mono' ((hξ.adaptedNeg t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
      (hξ.ae_le_fuel_neg.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hξ.nonneg_neg ω t)]; exact hω t)
  have hZ_int := fun t ↦
    integrable_discounted_sliceExtendZero (x := x) hW hα hdelta hI hQ_cont hQ_nn hQ_obs hξ t
  have hC_mem : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, remainingFuel c ξPos ξNeg t ω ∈ I := fun t ↦
    hξ.fuel_bound.mono fun ω hω ↦ hI_sub ⟨sub_nonneg.mpr (hω t), by
      simp only [remainingFuel_def]; linarith [hξ.nonneg_pos ω t, hξ.nonneg_neg ω t]⟩
  have hbr := brownian_step_le_of_heat hW ht hA (adapted_controlledPosition hW.adapted hξ t1)
    (adapted_remainingFuel hξ t1) hI (hC_mem t1) (hY_sq t1) hdelta hQ_cont hQ_nn hQ_obs
    (fun u hu y ↦
      hQ_heat u hu ((t2 : ℝ) - (t1 : ℝ)) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)) y)
  have hZ1 : ∫ ω in A, Z t1 ω ∂P = Real.exp (-α * (t1 : ℝ)) *
      ∫ ω in A, Qtilde (Y t1 ω) (remainingFuel c ξPos ξNeg t1 ω) ∂P := by
    rw [← integral_const_mul]
    exact setIntegral_congr_ae (ℱ.le t1 _ hA)
      ((hC_mem t1).mono fun ω hω _ ↦ by simp only [Z, sliceExtendZero_of_mem hω])
  have hctrl : Real.exp (-α * (t2 : ℝ)) * ∫ ω in A,
        Qtilde (Y t1 ω + (W t2 ω - W t1 ω)) (remainingFuel c ξPos ξNeg t1 ω) ∂P ≤
      (∫ ω in A, Z t2 ω ∂P) +
        (∫ ω in A, Real.exp (-α * (t2 : ℝ)) * (ξPos ω t2 - ξPos ω t1) ∂P) +
        (∫ ω in A, Real.exp (-α * (t2 : ℝ)) * (ξNeg ω t2 - ξNeg ω t1) ∂P) := by
    have hq_int : IntegrableOn (fun ω ↦
        Qtilde (Y t1 ω + (W t2 ω - W t1 ω)) (remainingFuel c ξPos ξNeg t1 ω)) A P :=
      ((((hY_sq t1).add (integrable_sq_of_hasLaw_gaussian (hW.hasLaw_sub_of_le ht)).1).const_mul
        (2 * delta)).mono' ((measurable_sliceExtendZero hI hQ_cont).comp <|
          (((adapted_controlledPosition hW.adapted hξ t1).mono (ℱ.le t1) le_rfl).add
            (((hW.adapted t2).mono (ℱ.le t2) le_rfl).sub
              ((hW.adapted t1).mono (ℱ.le t1) le_rfl))).prodMk
            ((adapted_remainingFuel hξ t1).mono (ℱ.le t1) le_rfl)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]
          obtain ⟨h1, h2⟩ := sliceExtendZero_bounds hdelta hQ_nn hQ_obs
            (Y t1 ω + (W t2 ω - W t1 ω), remainingFuel c ξPos ξNeg t1 ω)
          rw [Real.norm_eq_abs, abs_of_nonneg h1]
          have h3 : delta * (Y t1 ω + (W t2 ω - W t1 ω)) ^ 2 ≤
              2 * delta * (Y t1 ω ^ 2 + (W t2 ω - W t1 ω) ^ 2) := by
            nlinarith [sq_nonneg (Y t1 ω - (W t2 ω - W t1 ω))]
          exact h2.trans h3)).integrableOn.congr_fun_ae
        (ae_restrict_of_ae ((hC_mem t1).mono fun ω hω ↦ sliceExtendZero_of_mem hω))
    have hp_int : IntegrableOn (fun ω ↦
        Real.exp (-α * (t2 : ℝ)) * (ξPos ω t2 - ξPos ω t1)) A P :=
      (((hξP t2).sub (hξP t1)).const_mul _).integrableOn
    have hn_int : IntegrableOn (fun ω ↦
        Real.exp (-α * (t2 : ℝ)) * (ξNeg ω t2 - ξNeg ω t1)) A P :=
      (((hξN t2).sub (hξN t1)).const_mul _).integrableOn
    have h12 : IntegrableOn (fun ω ↦ Z t2 ω + Real.exp (-α * (t2 : ℝ)) *
        (ξPos ω t2 - ξPos ω t1)) A P := (hZ_int t2).integrableOn.add hp_int
    have hpt : ∀ᵐ ω ∂P.restrict A, Real.exp (-α * (t2 : ℝ)) *
        Qtilde (Y t1 ω + (W t2 ω - W t1 ω)) (remainingFuel c ξPos ξNeg t1 ω) ≤
          Z t2 ω + Real.exp (-α * (t2 : ℝ)) * (ξPos ω t2 - ξPos ω t1) +
          Real.exp (-α * (t2 : ℝ)) * (ξNeg ω t2 - ξNeg ω t1) := by
      filter_upwards [ae_restrict_of_ae hξ.fuel_bound] with ω hω
      have hcs := hQ_ctrl (Y t1 ω + (W t2 ω - W t1 ω)) (remainingFuel c ξPos ξNeg t1 ω)
        (ξPos ω t2 - ξPos ω t1) (ξNeg ω t2 - ξNeg ω t1) (sub_nonneg.mpr (hω t1))
        (by simp only [remainingFuel_def]; linarith [hξ.nonneg_pos ω t1, hξ.nonneg_neg ω t1])
        (sub_nonneg.mpr ((ξPos ω).mono ht)) (sub_nonneg.mpr ((ξNeg ω).mono ht))
        (by simp only [remainingFuel_def]; linarith [hω t2])
      rw [show (Y t1 ω + (W t2 ω - W t1 ω)) + (ξPos ω t2 - ξPos ω t1) -
            (ξNeg ω t2 - ξNeg ω t1) = Y t2 ω by simp only [Y, controlledPosition_def]; ring,
        show remainingFuel c ξPos ξNeg t1 ω -
            ((ξPos ω t2 - ξPos ω t1) + (ξNeg ω t2 - ξNeg ω t1)) =
            remainingFuel c ξPos ξNeg t2 ω by simp only [remainingFuel_def]; ring] at hcs
      have hc2 : remainingFuel c ξPos ξNeg t2 ω ∈ I := hI_sub ⟨sub_nonneg.mpr (hω t2), by
        simp only [remainingFuel_def]; linarith [hξ.nonneg_pos ω t2, hξ.nonneg_neg ω t2]⟩
      simp only [Z, sliceExtendZero_of_mem hc2]
      linarith [mul_le_mul_of_nonneg_left hcs (Real.exp_pos (-α * (t2 : ℝ))).le]
    rw [← integral_const_mul]
    have hres := integral_mono_ae (hq_int.const_mul _) (h12.add hn_int) hpt
    simp only [Pi.add_apply] at hres
    rw [integral_add h12 hn_int, integral_add (hZ_int t2).integrableOn hp_int] at hres
    exact hres
  have hrun := running_step_integral_le hα hlam ht (ℱ.le t1 _ hA) (hY_sq t1)
  rw [integral_sub (hZ_int t1).integrableOn (hZ_int t2).integrableOn]; linarith

/-- Upper bound for the discounted Stieltjes cost on `[0, r]` by the cost on `[0, s]` plus the
undiscounted variation `f r - f s` over `(s, r]`. -/
theorem stieltjesDiscountedCostENNReal_le_add_diff {α : ℝ} (hα : 0 ≤ α)
    (f : StieltjesFunction ℝ≥0) {s r : ℝ≥0} (hsr : s ≤ r) :
    stieltjesDiscountedCostENNReal α f (r : WithTop ℝ≥0) ≤
      stieltjesDiscountedCostENNReal α f (s : WithTop ℝ≥0) + ENNReal.ofReal (f r - f s) := by
  rw [stieltjesDiscountedCostENNReal_coe, stieltjesDiscountedCostENNReal_coe, add_assoc]
  refine add_le_add le_rfl ?_
  rw [← Set.Ioc_union_Ioc_eq_Ioc (by positivity : (0 : ℝ≥0) ≤ s) hsr,
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
  refine add_le_add le_rfl ?_
  calc ∫⁻ u in Ioc s r, ENNReal.ofReal (Real.exp (-α * (u : ℝ))) ∂f.measure
      ≤ ∫⁻ _ in Ioc s r, (1 : ℝ≥0∞) ∂f.measure := setLIntegral_mono' measurableSet_Ioc
          fun u _ ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg]))
    _ = ENNReal.ofReal (f r - f s) := by rw [setLIntegral_one, StieltjesFunction.measure_Ioc]

/-- Monotonicity of `runningQuadraticCostENNReal` in the stopping horizon `τ : WithTop ℝ≥0`. -/
theorem runningQuadraticCostENNReal_mono_horizon (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω)
    {τ₁ τ₂ : WithTop ℝ≥0} (h : τ₁ ≤ τ₂) :
    runningQuadraticCostENNReal α lam Y τ₁ ω ≤ runningQuadraticCostENNReal α lam Y τ₂ ω := by
  rcases τ₁ with _ | t₁ <;> rcases τ₂ with _ | t₂
  · exact le_rfl
  · exact absurd h (WithTop.coe_lt_top t₂).not_ge
  · exact lintegral_mono_set Ioc_subset_Ioi_self
  · exact lintegral_mono_set
      (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp h)))

/-- Integrability of a single coordinate of an adapted nonnegative finite-fuel control. -/
theorem integrable_control_coord [IsProbabilityMeasure P]
    {f : Ω → StieltjesFunction ℝ≥0} (had : Adapted ℱ (fun t ω ↦ f ω t))
    (hnn : ∀ ω t, 0 ≤ f ω t) (hle : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f ω t ≤ c) (t : ℝ≥0) :
    Integrable (fun ω ↦ f ω t) P :=
  (integrable_const c).mono' ((had t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
    (hle.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω t)]; exact hω t)

/-- Running maximum of `W t ω ^ 2` over `t ∈ [0, T]` as a real-valued random variable. -/
@[expose]
def brownianRunningSupSq (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  (⨆ t ≤ T, ENNReal.ofReal (W t ω ^ 2)).toReal

theorem brownianRunningSupSq_def (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    brownianRunningSupSq W T ω = (⨆ t ≤ T, ENNReal.ofReal (W t ω ^ 2)).toReal := rfl

/-- Integrability and a.s. pathwise domination of `W t ω ^ 2` by `brownianRunningSupSq W T ω`
for a continuous filtered pre-Brownian motion `W`. -/
theorem integrable_brownianRunningSupSq (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    Integrable (brownianRunningSupSq W T) P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, W t ω ^ 2 ≤ brownianRunningSupSq W T ω := by
  let S : Ω → ℝ≥0∞ := fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (W t ω ^ 2)
  have hlt : ∫⁻ ω, S ω ∂P < ∞ :=
    lintegral_iSup_sq_lt_top hW (hcont.mono fun _ hω _ _ ↦ hω.continuousAt.continuousWithinAt)
  have hmeas : AEMeasurable S P := aemeasurable_iSup_le_ofReal
    (fun t ↦ (((hW.adapted t).mono (ℱ.le t) le_rfl).pow_const 2).aemeasurable)
    (hcont.mono fun _ hω _ _ ↦ (hω.pow 2).continuousAt.continuousWithinAt)
  refine ⟨⟨hmeas.ennreal_toReal.aestronglyMeasurable, (lintegral_mono fun ω ↦ by
      change ‖(S ω).toReal‖ₑ ≤ S ω; rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le).trans_lt hlt⟩, ?_⟩
  filter_upwards [ae_lt_top' hmeas hlt.ne] with ω hω t ht
  rw [brownianRunningSupSq_def, ← ENNReal.toReal_ofReal (sq_nonneg (W t ω))]
  exact ENNReal.toReal_mono hω.ne
    (le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ≤ T) ↦ ENNReal.ofReal (W t ω ^ 2)) t ht)

end ControlledOneStep

/-! ### Positive and Negative `[Nontrivial]` Non-Vacuity Witnesses -/

section Witnesses

private def smoothHypWitness (x : ℝ) : ℝ := (1 / 4 : ℝ) * (Real.sqrt (1 + x ^ 2) - 1)

private lemma hasDerivAt_smoothHypWitness (z : ℝ) :
    HasDerivAt smoothHypWitness ((1 / 4 : ℝ) * (z / Real.sqrt (1 + z ^ 2))) z := by
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z := by
    simpa [pow_one, mul_one] using (hasDerivAt_pow 2 z).const_add (1 : ℝ)
  refine (((hsq.sqrt hpos.ne').sub_const 1).const_mul (1 / 4 : ℝ)).congr_deriv ?_
  have hsne : Real.sqrt (1 + z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsne]

private lemma hasDerivAt_deriv_smoothHypWitness (z : ℝ) :
    HasDerivAt (deriv smoothHypWitness)
      ((1 / 4 : ℝ) * (1 / ((1 + z ^ 2) * Real.sqrt (1 + z ^ 2)))) z := by
  rw [show deriv smoothHypWitness = fun t : ℝ ↦ (1 / 4 : ℝ) * (t / Real.sqrt (1 + t ^ 2)) by
    ext t; exact (hasDerivAt_smoothHypWitness t).deriv]
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hspos : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z := by
    simpa [pow_one, mul_one] using (hasDerivAt_pow 2 z).const_add (1 : ℝ)
  refine (((hasDerivAt_id z).div (hsq.sqrt hpos.ne') hspos.ne').const_mul
    (1 / 4 : ℝ)).congr_deriv ?_
  simp only [id_eq]; field_simp [hspos.ne', hpos.ne']; nlinarith [Real.sq_sqrt hpos.le]

private lemma abs_deriv_smoothHypWitness_le (z : ℝ) : |deriv smoothHypWitness z| ≤ 1 / 4 := by
  rw [(hasDerivAt_smoothHypWitness z).deriv, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 1 + z ^ 2))]
  have hdiv : |z| / Real.sqrt (1 + z ^ 2) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr
      (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))
  linarith

private lemma isZeroFuel_smoothHypWitness :
    IsZeroFuelVerificationCandidate 1 1 1 smoothHypWitness ∧ 0 < smoothHypWitness 1 := by
  have hd1 : deriv smoothHypWitness =
      fun z : ℝ ↦ (1 / 4 : ℝ) * (z / Real.sqrt (1 + z ^ 2)) := by
    ext z; exact (hasDerivAt_smoothHypWitness z).deriv
  have h1lt : (1 : ℝ) < Real.sqrt (1 + 1 ^ 2) :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  refine ⟨⟨fun x ↦ ?_, fun z ↦ (hasDerivAt_smoothHypWitness z).differentiableAt, ?_,
    ⟨1 / 4, by norm_num, fun z ↦ by
      nlinarith [abs_deriv_smoothHypWitness_le z, abs_nonneg z]⟩,
    fun x ↦ ?_,
    ⟨∅, fun z _ ↦ (hasDerivAt_deriv_smoothHypWitness z).differentiableAt, ?_, ?_, ?_⟩⟩,
    mul_pos (by norm_num) (sub_pos.mpr h1lt)⟩
  · have h1 : (1 : ℝ) ≤ Real.sqrt (1 + x ^ 2) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg x]))
    dsimp only [smoothHypWitness]; linarith
  · rw [hd1]; exact continuous_const.mul (continuous_id.div
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
      fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  · have hrt : Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (x ^ 2)]⟩
    dsimp only [smoothHypWitness]; linarith [sq_nonneg x]
  · rw [show deriv (deriv smoothHypWitness) = fun z : ℝ ↦
        (1 / 4 : ℝ) * (1 / ((1 + z ^ 2) * Real.sqrt (1 + z ^ 2))) by
      ext z; exact (hasDerivAt_deriv_smoothHypWitness z).deriv]
    exact (continuous_const.mul (continuous_const.div
      ((continuous_const.add (continuous_pow 2)).mul
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))))
      fun z ↦ mul_ne_zero (by positivity : (1 + z ^ 2 : ℝ) ≠ 0)
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + z ^ 2)).ne')).continuousOn
  · refine fun _ _ ↦ ⟨1 / 4, fun z _ _ ↦ ?_⟩
    rw [(hasDerivAt_deriv_smoothHypWitness z).deriv, abs_of_nonneg (by positivity)]
    have h1 : 1 ≤ 1 + z ^ 2 := by linarith [sq_nonneg z]
    have h2 : (1 : ℝ) ≤ Real.sqrt (1 + z ^ 2) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt h1)
    have hinv : 1 / ((1 + z ^ 2) * Real.sqrt (1 + z ^ 2)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  · intro z _; rw [(hasDerivAt_deriv_smoothHypWitness z).deriv]
    have hrt : Real.sqrt (1 + z ^ 2) ≤ 1 + z ^ 2 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (z ^ 2)]⟩
    have hd2_nn : 0 ≤ (1 / 4 : ℝ) * (1 / ((1 + z ^ 2) * Real.sqrt (1 + z ^ 2))) := by positivity
    dsimp only [smoothHypWitness]; linarith [sq_nonneg z]

/-- Positive nontrivial witness for `ProbabilityTheory.IsTwoSidedVerificationCandidate`:
`Qtilde x c = (1 / 4) * (√(1 + x ^ 2) - 1)` satisfies all hypotheses for
`(α, lam, delta, c₀) = (1, 1, 1, 1)` and is strictly positive at `(1, 0)`. -/
theorem exists_nontrivial_isTwoSidedVerificationCandidate :
    ∃ (Qtilde : ℝ → ℝ → ℝ),
      IsTwoSidedVerificationCandidate 1 1 1 1 Qtilde ∧ 0 < Qtilde 1 0 := by
  obtain ⟨hz, hpos⟩ := isZeroFuel_smoothHypWitness
  refine ⟨fun x _ ↦ smoothHypWitness x, ⟨zero_lt_one, fun _ _ ↦ hz.nonneg,
    (hz.diff.continuous.comp continuous_fst).continuousOn,
    fun c _ x ↦ show DifferentiableAt ℝ (smoothHypWitness ∘ Prod.fst) (x, c) from
      (hz.diff x).comp (x, c) differentiableAt_fst,
    fun _ _ ↦ hz.diff, fun _ _ ↦ hz.cont_deriv, fun _ _ ↦ hz.growth,
    fun _ _ ↦ hz.obstacle, fun _ _ ↦ hz.variational, fun c _ x ↦ by
      rw [deriv_const c _, add_zero]; linarith [abs_deriv_smoothHypWitness_le x]⟩, hpos⟩

/-- Negative witness showing `ProbabilityTheory.IsTwoSidedVerificationCandidate` fails for
`Qtilde x _ = x ^ 2` due to violation of the gradient bound `|Qtilde_x| + Qtilde_c ≤ 1` at
`(x, c) = (1, 1 / 2)`. -/
theorem exists_not_isTwoSidedVerificationCandidate :
    ∃ (Qtilde : ℝ → ℝ → ℝ), ¬ IsTwoSidedVerificationCandidate 1 1 1 1 Qtilde := by
  refine ⟨fun x _ ↦ x ^ 2, fun h ↦ ?_⟩
  have hgb := h.grad_bound (1 / 2) (by norm_num) 1
  rw [show deriv (fun z : ℝ ↦ z ^ 2) 1 = 2 by simp, deriv_const (1 / 2) _] at hgb
  norm_num at hgb

/-- Positive nontrivial witness for `ProbabilityTheory.IsZeroFuelVerificationCandidate`:
`Q₀ x = (1 / 4) * (√(1 + x ^ 2) - 1)` satisfies all hypotheses for
`(α, lam, delta) = (1, 1, 1)` and is strictly positive at `x = 1`. -/
theorem exists_nontrivial_isZeroFuelVerificationCandidate :
    ∃ (Q₀ : ℝ → ℝ), IsZeroFuelVerificationCandidate 1 1 1 Q₀ ∧ 0 < Q₀ 1 :=
  ⟨smoothHypWitness, isZeroFuel_smoothHypWitness⟩

/-- Negative witness showing `ProbabilityTheory.IsZeroFuelVerificationCandidate` fails for
`Q₀ x = 2 * x ^ 2` due to violation of the obstacle bound `Q₀ x ≤ 1 * x ^ 2` at `x = 1`. -/
theorem exists_not_isZeroFuelVerificationCandidate :
    ∃ (Q₀ : ℝ → ℝ), ¬ IsZeroFuelVerificationCandidate 1 1 1 Q₀ :=
  ⟨fun x ↦ 2 * x ^ 2, fun h ↦ by have := h.obstacle 1; norm_num at this⟩

end Witnesses

end ProbabilityTheory
