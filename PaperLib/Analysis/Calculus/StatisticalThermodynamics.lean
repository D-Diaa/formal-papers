/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Statistical Ensemble Thermodynamics, Parameter-Dependent Work, and Subsystem Entropy Generation

Mathematical foundations connecting parameter-dependent Hamiltonian mechanics on symplectic vector
spaces, the statistical first law for discrete ensembles, weak unimodal extremum monotonicity,
asymptotic flow stationarity, and additive entropy generation for composite two-subsystem
thermodynamic systems.

## Main definitions

* `PaperLib.SymplecticForm.genForce`: generalized force covector $-D_\xi H(x, \xi)$ for a
  parameter-dependent Hamiltonian $H : V \to \Xi \to \mathbb{R}$.
* `PaperLib.Thermodynamics.ensembleEnergy`, `PaperLib.Thermodynamics.macroHeatRate`,
  `PaperLib.Thermodynamics.macroWorkRate`, `PaperLib.Thermodynamics.macroWorkFunction`: discrete
  ensemble energy, stochastic heat rate, mechanical work rate, and cumulative macrowork function.
* `PaperLib.Thermodynamics.IsSingleMinAt`, `PaperLib.Thermodynamics.IsSingleMaxAt`,
  `PaperLib.Thermodynamics.IsSingleMinAtZero`, `PaperLib.Thermodynamics.IsSingleMaxAtZero`:
  weakly unimodal extremum predicates (antitone/monotone split around an extremum point).
* `PaperLib.Thermodynamics.subsystemSplitModuleEquiv`,
  `PaperLib.Thermodynamics.subsystemSplitEquiv`, `PaperLib.Thermodynamics.ramseyHotness`:
  two-subsystem extensive--internal coordinate equivalences and Ramsey's hotness scale.

## Main results

* `PaperLib.SymplecticForm.hasDerivAt_paramHamiltonian`,
  `PaperLib.SymplecticForm.integral_neg_deriv_eq_sub`: energy variation and cumulative mechanical
  work along parameter-dependent Hamiltonian trajectories.
* `PaperLib.Thermodynamics.hasDerivAt_ensembleEnergy`,
  `PaperLib.Thermodynamics.macroHeatRate_eq_logIndex`,
  `PaperLib.Thermodynamics.macroHeatRate_eq_macroWorkRate_of_deriv_zero`,
  `PaperLib.Thermodynamics.integral_macroHeatRate_eq_macroWorkRate_of_const`,
  `PaperLib.Thermodynamics.hasDerivAt_macroWorkFunction`: discrete-ensemble statistical first law
  and isoenergetic irreversibility identities.
* `PaperLib.Thermodynamics.IsSingleMinAt.nonneg_sum`,
  `PaperLib.Thermodynamics.IsSingleMaxAt.nonneg_sum`,
  `PaperLib.Thermodynamics.IsSingleMinAtZero.probDist_sum`,
  `PaperLib.Thermodynamics.IsSingleMaxAtZero.probDist_sum`,
  `PaperLib.Flow.isFixedPt_of_tendsto_atTop`: stability of weakly unimodal potentials under
  nonnegative weighted sums and asymptotic stationarity of continuous real flows.
* `PaperLib.Thermodynamics.hasDerivAt_twoSubsystemEntropy`,
  `PaperLib.Thermodynamics.hasDerivAt_twoSubsystemInternal`,
  `PaperLib.Thermodynamics.twoSubsystemEntropyRate`,
  `PaperLib.Thermodynamics.twoSubsystemRamseyHeatRate`: additive two-subsystem entropy generation
  and Ramsey hotness heat-rate identities.

## References

* R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Grundlehren der
  mathematischen Wissenschaften, Springer, 1985, DOI `10.1007/978-1-4613-8533-2`,
  ISBN `978-1-4613-8535-6`.
* E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of thermodynamics*,
  Phys. Rep. **310** (1999), no. 1, 1–96, DOI `10.1016/s0370-1573(98)00082-9`.
* C. M. Dafermos, *The second law of thermodynamics and stability*, Arch. Rational Mech. Anal.
  **70** (1979), no. 2, 167–179, DOI `10.1007/bf00250353`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Interval

/-! ### 1. Parameter-dependent Hamiltonian mechanics and generalized work -/

namespace PaperLib.SymplecticForm

section GenForce

variable {V : Type*} {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]

/-- The generalized force covector $F(x, \xi) = -D_\xi H(x, \xi)$ associated with a
parameter-dependent Hamiltonian $H : V \to \Xi \to \mathbb{R}$. -/
def genForce (H : V → Ξ → ℝ) (x : V) (ξ : Ξ) : Ξ →L[ℝ] ℝ :=
  -fderiv ℝ (H x) ξ

/-- Unfolding formula for `PaperLib.SymplecticForm.genForce`. -/
theorem genForce_def (H : V → Ξ → ℝ) (x : V) (ξ : Ξ) :
    genForce H x ξ = -fderiv ℝ (H x) ξ := by
  rfl

/-- Pointwise evaluation of `PaperLib.SymplecticForm.genForce`. -/
@[grind =]
theorem genForce_apply (H : V → Ξ → ℝ) (x : V) (ξ v : Ξ) :
    genForce H x ξ v = -fderiv ℝ (H x) ξ v := by
  rfl

end GenForce

section ParamHamiltonian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]

/-- **Parameter-dependent Hamiltonian energy variation.** Along a curve $t \mapsto (x(t), \xi(t))$
where $x(t)$ solves Hamilton's equation $\dot{x}(t) = X_{H(\cdot, \xi(t))}(x(t))$ and
$\dot{\xi}(t) = \xi'$, the energy $t \mapsto H(x(t), \xi(t))$ has derivative
$-\langle F(x(t), \xi(t)), \xi' \rangle = D_\xi H(x(t), \xi(t))\,\xi'$. -/
theorem hasDerivAt_paramHamiltonian (ω : TauCeti.SymplecticForm V) {H : V → Ξ → ℝ}
    {x : ℝ → V} {ξ : ℝ → Ξ} {t : ℝ} {ξ' : Ξ}
    (hH : DifferentiableAt ℝ (Function.uncurry H) (x t, ξ t))
    (hx : HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ H y (ξ t)) (x t)) t)
    (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun s ↦ H (x s) (ξ s)) (-genForce H (x t) (ξ t) ξ') t := by
  have hcomp : HasDerivAt (fun s ↦ H (x s) (ξ s))
      ((fderiv ℝ (Function.uncurry H) (x t, ξ t)).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ
          (ω.hamiltonianVectorField (fun y ↦ H y (ξ t)) (x t))).prod
          (ContinuousLinearMap.toSpanSingleton ℝ ξ')) 1) t :=
    (HasFDerivAt.comp (g := Function.uncurry H) t hH.hasFDerivAt (hx.prodMk hξ)).hasDerivAt
  have harg : (fderiv ℝ (Function.uncurry H) (x t, ξ t)).comp
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (ω.hamiltonianVectorField (fun y ↦ H y (ξ t)) (x t))).prod
        (ContinuousLinearMap.toSpanSingleton ℝ ξ')) 1 =
      fderiv ℝ (Function.uncurry H) (x t, ξ t)
        (ω.hamiltonianVectorField (fun y ↦ H y (ξ t)) (x t), ξ') := by
    simp
  have hsplit : fderiv ℝ (Function.uncurry H) (x t, ξ t)
      (ω.hamiltonianVectorField (fun y ↦ H y (ξ t)) (x t), ξ') =
      fderiv ℝ (fun y ↦ H y (ξ t)) (x t)
        (ω.hamiltonianVectorField (fun y ↦ H y (ξ t)) (x t)) +
      fderiv ℝ (H (x t)) (ξ t) ξ' := by
    have hl := congrArg (fun L : V →L[ℝ] ℝ ↦
      L (ω.hamiltonianVectorField (fun y ↦ H y (ξ t)) (x t))) (TauCeti.fderiv_slice_left hH)
    have hr := congrArg (fun L : Ξ →L[ℝ] ℝ ↦ L ξ') (TauCeti.fderiv_slice_right hH)
    have hadd : (ω.hamiltonianVectorField (fun y ↦ H y (ξ t)) (x t), ξ') =
        (ω.hamiltonianVectorField (fun y ↦ H y (ξ t)) (x t), (0 : Ξ)) +
        ((0 : V), ξ') := by
      ext <;> simp
    rw [hadd, map_add]
    exact congrArg₂ (· + ·) hl.symm hr.symm
  rw [harg, hsplit, ω.fderiv_apply_hamiltonianVectorField, zero_add] at hcomp
  simpa [genForce_apply] using hcomp

end ParamHamiltonian

/-- Cumulative mechanical work $\int_a^b (-\dot{E}(t))\,dt$ equals $-(E(b) - E(a))$ whenever
$E$ has derivative $E'$ on $[a, b]$. -/
theorem integral_neg_deriv_eq_sub {E E' : ℝ → ℝ} {a b : ℝ}
    (hE : ∀ t ∈ [[a, b]], HasDerivAt E (E' t) t)
    (hi : IntervalIntegrable E' MeasureTheory.volume a b) :
    ∫ t in a..b, -E' t = -(E b - E a) := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hE hi]

end PaperLib.SymplecticForm

/-! ### 2. Discrete-ensemble statistical first law and macrowork function -/

namespace PaperLib.Thermodynamics

section DiscreteEnsemble

variable {κ : Type*} [Fintype κ]

/-- Ensemble average energy $\langle E \rangle(p, E) = \sum_k p_k E_k$ of a discrete microstate
ensemble. -/
def ensembleEnergy (p E : κ → ℝ) : ℝ :=
  ∑ k, p k * E k

/-- Unfolding formula for `PaperLib.Thermodynamics.ensembleEnergy`. -/
theorem ensembleEnergy_def (p E : κ → ℝ) :
    ensembleEnergy p E = ∑ k, p k * E k := by
  rfl

/-- Instantaneous stochastic macroheat rate $\dot{Q}(E, p') = \sum_k p'_k E_k$. -/
def macroHeatRate (E p' : κ → ℝ) : ℝ :=
  ∑ k, p' k * E k

/-- Unfolding formula for `PaperLib.Thermodynamics.macroHeatRate`. -/
theorem macroHeatRate_def (E p' : κ → ℝ) :
    macroHeatRate E p' = ∑ k, p' k * E k := by
  rfl

/-- Instantaneous mechanical macrowork rate $\dot{W}(p, E') = -\sum_k p_k E'_k$. -/
def macroWorkRate (p E' : κ → ℝ) : ℝ :=
  -∑ k, p k * E' k

/-- Unfolding formula for `PaperLib.Thermodynamics.macroWorkRate`. -/
theorem macroWorkRate_def (p E' : κ → ℝ) :
    macroWorkRate p E' = -∑ k, p k * E' k := by
  rfl

/-- The macrowork rate equals the ensemble average $\sum_k p_k (-E'_k)$ of the microwork rates. -/
theorem macroWorkRate_eq_sum_neg (p E' : κ → ℝ) :
    macroWorkRate p E' = ∑ k, p k * (-E' k) := by
  simp [macroWorkRate, Finset.sum_neg_distrib]

/-- When all occupation probabilities $p_k(t)$ are strictly positive, the stochastic macroheat
rate admits the Gibbs probability-index representation
$\sum_k p_k(t) E_k(t) \frac{d}{dt}\ln p_k(t)$. -/
theorem macroHeatRate_eq_logIndex {p : ℝ → κ → ℝ} {E p' : κ → ℝ} {t : ℝ}
    (hp_pos : ∀ k, 0 < p t k) (hp_deriv : ∀ k, HasDerivAt (fun s ↦ p s k) (p' k) t) :
    macroHeatRate E p' = ∑ k, p t k * E k * deriv (fun s ↦ Real.log (p s k)) t := by
  rw [macroHeatRate_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlog : HasDerivAt (fun s ↦ Real.log (p s k)) (p' k / p t k) t :=
    (hp_deriv k).log (hp_pos k).ne'
  rw [hlog.deriv]
  have hne : p t k ≠ 0 := (hp_pos k).ne'
  field_simp

/-- **Statistical first law.** Along differentiable trajectories $t \mapsto p(t)$ and
$t \mapsto E(t)$, the time derivative of the ensemble energy satisfies
$\frac{d}{dt}\langle E \rangle(p(t), E(t)) = \dot{Q}(E(t), p') - \dot{W}(p(t), E')$. -/
theorem hasDerivAt_ensembleEnergy {p E : ℝ → κ → ℝ} {p' E' : κ → ℝ} {t : ℝ}
    (hp : ∀ k, HasDerivAt (fun s ↦ p s k) (p' k) t)
    (hE : ∀ k, HasDerivAt (fun s ↦ E s k) (E' k) t) :
    HasDerivAt (fun s ↦ ensembleEnergy (p s) (E s))
      (macroHeatRate (E t) p' - macroWorkRate (p t) E') t := by
  have hsum : HasDerivAt (fun s ↦ ∑ k, p s k * E s k)
      (∑ k, (p' k * E t k + p t k * E' k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hp k).mul (hE k)
  have hrew : ∑ k, (p' k * E t k + p t k * E' k) =
      macroHeatRate (E t) p' - macroWorkRate (p t) E' := by
    rw [Finset.sum_add_distrib, macroHeatRate_def, macroWorkRate_def, sub_neg_eq_add]
  simpa [ensembleEnergy_def, hrew] using hsum

/-- **Isoenergetic irreversibility identity (differential form).** When the ensemble energy is
stationary at time $t$, the stochastic macroheat rate equals the mechanical macrowork rate:
$\dot{Q}(E(t), p') = \dot{W}(p(t), E')$. -/
theorem macroHeatRate_eq_macroWorkRate_of_deriv_zero {p E : ℝ → κ → ℝ} {p' E' : κ → ℝ} {t : ℝ}
    (hp : ∀ k, HasDerivAt (fun s ↦ p s k) (p' k) t)
    (hE : ∀ k, HasDerivAt (fun s ↦ E s k) (E' k) t)
    (hconst : HasDerivAt (fun s ↦ ensembleEnergy (p s) (E s)) 0 t) :
    macroHeatRate (E t) p' = macroWorkRate (p t) E' := by
  have hdiff := (hasDerivAt_ensembleEnergy hp hE).unique hconst
  linarith

/-- **Isoenergetic irreversibility identity (cumulative integral form).** Along any trajectory on
$[a, b]$ with equal endpoint ensemble energies $\langle E \rangle(p(b), E(b)) =
\langle E \rangle(p(a), E(a))$, the cumulative stochastic macroheat equals the cumulative mechanical
macrowork. -/
theorem integral_macroHeatRate_eq_macroWorkRate_of_const {p E : ℝ → κ → ℝ}
    {p' E' : ℝ → κ → ℝ} {a b : ℝ}
    (hp : ∀ t ∈ [[a, b]], ∀ k, HasDerivAt (fun s ↦ p s k) (p' t k) t)
    (hE : ∀ t ∈ [[a, b]], ∀ k, HasDerivAt (fun s ↦ E s k) (E' t k) t)
    (hQ : IntervalIntegrable (fun t ↦ macroHeatRate (E t) (p' t)) MeasureTheory.volume a b)
    (hW : IntervalIntegrable (fun t ↦ macroWorkRate (p t) (E' t)) MeasureTheory.volume a b)
    (hconst : ensembleEnergy (p b) (E b) = ensembleEnergy (p a) (E a)) :
    ∫ t in a..b, macroHeatRate (E t) (p' t) = ∫ t in a..b, macroWorkRate (p t) (E' t) := by
  have hderiv : ∀ t ∈ [[a, b]], HasDerivAt (fun s ↦ ensembleEnergy (p s) (E s))
      (macroHeatRate (E t) (p' t) - macroWorkRate (p t) (E' t)) t :=
    fun t ht ↦ hasDerivAt_ensembleEnergy (hp t ht) (hE t ht)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hQ.sub hW)
  rw [hconst, sub_self, intervalIntegral.integral_sub hQ hW] at hint
  linarith

end DiscreteEnsemble

/-- The cumulative macrowork function $E_{\mathrm{w}}(t) = E_{\mathrm{eq}} - \int_{t_0}^t w(s)\,ds$
measured relative to an equilibrium energy baseline $E_{\mathrm{eq}}$. -/
def macroWorkFunction (Eeq : ℝ) (w : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  Eeq - ∫ s in t₀..t, w s

/-- Unfolding formula for `PaperLib.Thermodynamics.macroWorkFunction`. -/
theorem macroWorkFunction_def (Eeq : ℝ) (w : ℝ → ℝ) (t₀ t : ℝ) :
    macroWorkFunction Eeq w t₀ t = Eeq - ∫ s in t₀..t, w s := by
  rfl

/-- At the initial equilibrium time $t_0$, the macrowork function equals $E_{\mathrm{eq}}$. -/
@[simp, grind =]
theorem macroWorkFunction_self (Eeq : ℝ) (w : ℝ → ℝ) (t₀ : ℝ) :
    macroWorkFunction Eeq w t₀ t₀ = Eeq := by
  simp [macroWorkFunction]

/-- For a continuous macrowork rate $w$, the macrowork function satisfies
$\frac{d}{dt} E_{\mathrm{w}}(t) = -w(t)$. -/
theorem hasDerivAt_macroWorkFunction (Eeq : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (t₀ t : ℝ) :
    HasDerivAt (macroWorkFunction Eeq w t₀) (-w t) t := by
  have hi : HasDerivAt (fun u ↦ ∫ s in t₀..u, w s) (w t) t :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable t₀ t)
      (hw.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hw.continuousAt
  convert (hasDerivAt_const t Eeq).fun_sub hi
  · rfl
  · ring

/-! ### 3. Unimodal extremum monotonicity and asymptotic flow stationarity -/

/-- A real function $f : \mathbb{R} \to \mathbb{R}$ has a single minimum at $0$ if it is antitone
on $(-\infty, 0]$ and monotone on $[0, \infty)$. -/
def IsSingleMinAtZero (f : ℝ → ℝ) : Prop :=
  AntitoneOn f (Set.Iic 0) ∧ MonotoneOn f (Set.Ici 0)

/-- A real function $f : \mathbb{R} \to \mathbb{R}$ has a single maximum at $0$ if it is monotone
on $(-\infty, 0]$ and antitone on $[0, \infty)$. -/
def IsSingleMaxAtZero (f : ℝ → ℝ) : Prop :=
  MonotoneOn f (Set.Iic 0) ∧ AntitoneOn f (Set.Ici 0)

/-- Characterization of `PaperLib.Thermodynamics.IsSingleMinAtZero`. -/
@[grind =]
theorem isSingleMinAtZero_iff {f : ℝ → ℝ} :
    IsSingleMinAtZero f ↔ AntitoneOn f (Set.Iic 0) ∧ MonotoneOn f (Set.Ici 0) :=
  Iff.rfl

/-- Characterization of `PaperLib.Thermodynamics.IsSingleMaxAtZero`. -/
@[grind =]
theorem isSingleMaxAtZero_iff {f : ℝ → ℝ} :
    IsSingleMaxAtZero f ↔ MonotoneOn f (Set.Iic 0) ∧ AntitoneOn f (Set.Ici 0) :=
  Iff.rfl

/-- A function $f$ has a single maximum at $0$ if and only if $-f$ has a single minimum at $0$. -/
theorem isSingleMinAtZero_neg_iff {f : ℝ → ℝ} :
    IsSingleMinAtZero (-f) ↔ IsSingleMaxAtZero f := by
  simp only [IsSingleMinAtZero, IsSingleMaxAtZero, AntitoneOn, MonotoneOn, Pi.neg_apply,
    neg_le_neg_iff]

/-- A function $f$ has a single minimum at $0$ if and only if $-f$ has a single maximum at $0$. -/
theorem isSingleMaxAtZero_neg_iff {f : ℝ → ℝ} :
    IsSingleMaxAtZero (-f) ↔ IsSingleMinAtZero f := by
  simp only [IsSingleMinAtZero, IsSingleMaxAtZero, AntitoneOn, MonotoneOn, Pi.neg_apply,
    neg_le_neg_iff]

/-- If $f$ has a single minimum at $0$, then $f(0) \le f(\xi)$ for all $\xi \in \mathbb{R}$. -/
theorem IsSingleMinAtZero.zero_le {f : ℝ → ℝ} (hf : IsSingleMinAtZero f) (ξ : ℝ) :
    f 0 ≤ f ξ := by
  rcases le_total ξ 0 with hξ | hξ
  · exact hf.1 hξ (le_refl 0) hξ
  · exact hf.2 (le_refl 0) hξ hξ

/-- If $f$ has a single maximum at $0$, then $f(\xi) \le f(0)$ for all $\xi \in \mathbb{R}$. -/
theorem IsSingleMaxAtZero.le_zero {f : ℝ → ℝ} (hf : IsSingleMaxAtZero f) (ξ : ℝ) :
    f ξ ≤ f 0 := by
  rcases le_total ξ 0 with hξ | hξ
  · exact hf.1 hξ (le_refl 0) hξ
  · exact hf.2 (le_refl 0) hξ hξ

/-- If $f$ has a single minimum at $0$ and $\xi'$ lies between $\xi$ and $0$ on the same side
of the origin, then $f(\xi') \le f(\xi)$. -/
theorem IsSingleMinAtZero.le_of_between_zero {f : ℝ → ℝ} (hf : IsSingleMinAtZero f)
    {ξ ξ' : ℝ} (h : (0 ≤ ξ' ∧ ξ' ≤ ξ) ∨ (ξ ≤ ξ' ∧ ξ' ≤ 0)) :
    f ξ' ≤ f ξ := by
  rcases h with ⟨h0, hle⟩ | ⟨hle, h0⟩
  · exact hf.2 h0 (h0.trans hle) hle
  · exact hf.1 (hle.trans h0) h0 hle

/-- If $f$ has a single maximum at $0$ and $\xi'$ moves away from $0$ beyond $\xi$ on the same side
of the origin, then $f(\xi') \le f(\xi)$. -/
theorem IsSingleMaxAtZero.le_of_away_from_zero {f : ℝ → ℝ} (hf : IsSingleMaxAtZero f)
    {ξ ξ' : ℝ} (h : (0 ≤ ξ ∧ ξ ≤ ξ') ∨ (ξ' ≤ ξ ∧ ξ ≤ 0)) :
    f ξ' ≤ f ξ := by
  rcases h with ⟨h0, hle⟩ | ⟨hle, h0⟩
  · exact hf.2 h0 (h0.trans hle) hle
  · exact hf.1 (hle.trans h0) h0 hle

/-- Any nonnegative finite linear combination (in particular, any `ProbabilityTheory.IsProbDist`
ensemble average) of functions with a single minimum at $0$ again has a single minimum at $0$. -/
theorem IsSingleMinAtZero.probDist_sum {κ : Type*} [Fintype κ] {p : κ → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {f : κ → ℝ → ℝ}
    (hf : ∀ k, IsSingleMinAtZero (f k)) :
    IsSingleMinAtZero (fun ξ ↦ ∑ k, p k * f k ξ) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_left ((hf k).1 hx hy hxy) (hp.nonneg k)
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_left ((hf k).2 hx hy hxy) (hp.nonneg k)

/-- Any nonnegative finite linear combination (in particular, any `ProbabilityTheory.IsProbDist`
ensemble average) of functions with a single maximum at $0$ again has a single maximum at $0$. -/
theorem IsSingleMaxAtZero.probDist_sum {κ : Type*} [Fintype κ] {p : κ → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {f : κ → ℝ → ℝ}
    (hf : ∀ k, IsSingleMaxAtZero (f k)) :
    IsSingleMaxAtZero (fun ξ ↦ ∑ k, p k * f k ξ) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_left ((hf k).1 hx hy hxy) (hp.nonneg k)
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_left ((hf k).2 hx hy hxy) (hp.nonneg k)

end PaperLib.Thermodynamics

namespace PaperLib.Flow

/-- Every asymptotic limit $y = \lim_{t \to \infty} \Phi(t, x)$ of a continuous real flow $\Phi$
on a Hausdorff space is a stationary (fixed) point of $\Phi$. -/
theorem isFixedPt_of_tendsto_atTop {X : Type*} [TopologicalSpace X] [T2Space X]
    (φ : _root_.Flow ℝ X) {x y : X} (hlim : Tendsto (fun t ↦ φ t x) atTop (𝓝 y)) (s : ℝ) :
    φ s y = y := by
  have hcont : Continuous (fun z : X ↦ φ s z) :=
    φ.continuous continuous_const continuous_id
  have h1 : Tendsto (fun t ↦ φ s (φ t x)) atTop (𝓝 (φ s y)) :=
    hcont.continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun t ↦ φ s (φ t x)) atTop (𝓝 y) := by
    have hshift : Tendsto (fun t ↦ φ (s + t) x) atTop (𝓝 y) :=
      hlim.comp (tendsto_atTop_add_const_left atTop s tendsto_id)
    simpa [φ.map_add] using hshift
  exact tendsto_nhds_unique h1 h2

end PaperLib.Flow

/-! ### 4. Two-subsystem internal coordinates, Ramsey hotness, and entropy generation -/

namespace PaperLib.Thermodynamics

/-- Linear isomorphism between subsystem extensive variables $(w_1, w_2) \in M \times M$ and
total/internal variables $(w, \xi) = (w_1 + w_2, n_1^{-1} w_1 - n_2^{-1} w_2)$ for fractions
$n_1 + n_2 = 1$ ($n_1, n_2 \neq 0$). -/
def subsystemSplitModuleEquiv (M : Type*) [AddCommGroup M] [Module ℝ M]
    (n₁ n₂ : ℝ) (hn : n₁ + n₂ = 1) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    (M × M) ≃ₗ[ℝ] (M × M) where
  toFun p := (p.1 + p.2, n₁⁻¹ • p.1 - n₂⁻¹ • p.2)
  invFun q := (n₁ • (q.1 + n₂ • q.2), n₂ • (q.1 - n₁ • q.2))
  map_add' p q := by
    ext <;> simp [smul_add] <;> abel
  map_smul' c p := by
    ext <;> simp [smul_add, smul_sub, smul_comm c]
  left_inv p := by
    ext
    · calc
        n₁ • (p.1 + p.2 + n₂ • (n₁⁻¹ • p.1 - n₂⁻¹ • p.2))
            = n₁ • p.1 + n₁ • p.2 + (n₁ * n₂ * n₁⁻¹) • p.1 - (n₁ * n₂ * n₂⁻¹) • p.2 := by
              simp [smul_add, smul_sub, mul_smul]
              abel
        _ = (n₁ + n₂) • p.1 := by
              have h1 : n₁ * n₂ * n₁⁻¹ = n₂ := by field_simp
              have h2 : n₁ * n₂ * n₂⁻¹ = n₁ := by field_simp
              rw [h1, h2, add_smul]
              abel
        _ = p.1 := by rw [hn, one_smul]
    · calc
        n₂ • (p.1 + p.2 - n₁ • (n₁⁻¹ • p.1 - n₂⁻¹ • p.2))
            = n₂ • p.1 + n₂ • p.2 - (n₂ * n₁ * n₁⁻¹) • p.1 + (n₂ * n₁ * n₂⁻¹) • p.2 := by
              simp [smul_add, smul_sub, mul_smul]
              abel
        _ = (n₁ + n₂) • p.2 := by
              have h1 : n₂ * n₁ * n₁⁻¹ = n₂ := by field_simp
              have h2 : n₂ * n₁ * n₂⁻¹ = n₁ := by field_simp
              rw [h1, h2, add_smul]
              abel
        _ = p.2 := by rw [hn, one_smul]
  right_inv q := by
    ext
    · calc
        n₁ • (q.1 + n₂ • q.2) + n₂ • (q.1 - n₁ • q.2)
            = (n₁ + n₂) • q.1 + (n₁ * n₂ - n₂ * n₁) • q.2 := by
              simp [smul_add, smul_sub, add_smul, sub_smul, mul_smul]
              abel
        _ = q.1 := by rw [hn, one_smul, mul_comm n₁ n₂, sub_self, zero_smul, add_zero]
    · calc
        n₁⁻¹ • (n₁ • (q.1 + n₂ • q.2)) - n₂⁻¹ • (n₂ • (q.1 - n₁ • q.2))
            = (n₁⁻¹ * n₁) • (q.1 + n₂ • q.2) - (n₂⁻¹ * n₂) • (q.1 - n₁ • q.2) := by
              simp [mul_smul]
        _ = (q.1 + n₂ • q.2) - (q.1 - n₁ • q.2) := by
              rw [inv_mul_cancel₀ hn₁, inv_mul_cancel₀ hn₂, one_smul, one_smul]
        _ = (n₁ + n₂) • q.2 := by
              rw [add_smul]
              abel
        _ = q.2 := by rw [hn, one_smul]

/-- Forward evaluation of `PaperLib.Thermodynamics.subsystemSplitModuleEquiv`. -/
@[simp, grind =]
theorem subsystemSplitModuleEquiv_apply (M : Type*) [AddCommGroup M] [Module ℝ M]
    (n₁ n₂ : ℝ) (hn : n₁ + n₂ = 1) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (w₁ w₂ : M) :
    subsystemSplitModuleEquiv M n₁ n₂ hn hn₁ hn₂ (w₁, w₂) =
      (w₁ + w₂, n₁⁻¹ • w₁ - n₂⁻¹ • w₂) := by
  rfl

/-- Inverse evaluation of `PaperLib.Thermodynamics.subsystemSplitModuleEquiv`. -/
@[simp, grind =]
theorem subsystemSplitModuleEquiv_symm_apply (M : Type*) [AddCommGroup M] [Module ℝ M]
    (n₁ n₂ : ℝ) (hn : n₁ + n₂ = 1) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (w ξ : M) :
    (subsystemSplitModuleEquiv M n₁ n₂ hn hn₁ hn₂).symm (w, ξ) =
      (n₁ • (w + n₂ • ξ), n₂ • (w - n₁ • ξ)) := by
  rfl

/-- Scalar two-subsystem extensive--internal coordinate isomorphism on
$\mathbb{R} \times \mathbb{R}$. -/
def subsystemSplitEquiv (n₁ n₂ : ℝ) (hn : n₁ + n₂ = 1) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  subsystemSplitModuleEquiv ℝ n₁ n₂ hn hn₁ hn₂

/-- Forward evaluation of `PaperLib.Thermodynamics.subsystemSplitEquiv`. -/
@[simp, grind =]
theorem subsystemSplitEquiv_apply (n₁ n₂ : ℝ) (hn : n₁ + n₂ = 1) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (x₁ x₂ : ℝ) :
    subsystemSplitEquiv n₁ n₂ hn hn₁ hn₂ (x₁, x₂) = (x₁ + x₂, x₁ / n₁ - x₂ / n₂) := by
  simp [subsystemSplitEquiv, subsystemSplitModuleEquiv, div_eq_inv_mul]

/-- Inverse evaluation of `PaperLib.Thermodynamics.subsystemSplitEquiv`. -/
@[simp, grind =]
theorem subsystemSplitEquiv_symm_apply (n₁ n₂ : ℝ) (hn : n₁ + n₂ = 1) (hn₁ : n₁ ≠ 0)
    (hn₂ : n₂ ≠ 0) (X ξ : ℝ) :
    (subsystemSplitEquiv n₁ n₂ hn hn₁ hn₂).symm (X, ξ) =
      (n₁ * (X + n₂ * ξ), n₂ * (X - n₁ * ξ)) := by
  rfl

/-- Subsystem density equality $x_1 / n_1 = x_2 / n_2$ holds if and only if the internal variable
vanishes. -/
theorem subsystemSplitEquiv_snd_eq_zero_iff (n₁ n₂ : ℝ) (hn : n₁ + n₂ = 1)
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (x₁ x₂ : ℝ) :
    (subsystemSplitEquiv n₁ n₂ hn hn₁ hn₂ (x₁, x₂)).2 = 0 ↔ x₁ / n₁ = x₂ / n₂ := by
  simp [sub_eq_zero]

/-- Ramsey's hotness parameter $\gamma(T) = -T^{-1}$, which strictly increases from $-\infty$ to
$+\infty$ as $T$ traverses $(0, +\infty)$ followed by $(-\infty, 0)$. -/
def ramseyHotness (T : ℝ) : ℝ :=
  -T⁻¹

/-- Unfolding formula for `PaperLib.Thermodynamics.ramseyHotness`. -/
theorem ramseyHotness_def (T : ℝ) :
    ramseyHotness T = -T⁻¹ := by
  rfl

/-- Any negative temperature is strictly hotter in Ramsey's scale than any positive temperature. -/
theorem ramseyHotness_pos_lt_neg {Tpos Tneg : ℝ} (hpos : 0 < Tpos) (hneg : Tneg < 0) :
    ramseyHotness Tpos < ramseyHotness Tneg := by
  have h1 : ramseyHotness Tpos < 0 := by
    rw [ramseyHotness_def, neg_lt_zero]
    exact inv_pos.mpr hpos
  have h2 : 0 < ramseyHotness Tneg := by
    rw [ramseyHotness_def, neg_pos]
    exact inv_neg''.mpr hneg
  exact h1.trans h2

/-- Ramsey's hotness is strictly increasing on $(0, \infty)$. -/
theorem ramseyHotness_strictMonoOn_pos :
    StrictMonoOn ramseyHotness (Set.Ioi 0) := by
  intro T₁ hT₁ T₂ _ hlt
  rw [ramseyHotness_def, ramseyHotness_def, neg_lt_neg_iff]
  exact inv_strictAnti₀ hT₁ hlt

/-- Ramsey's hotness is strictly increasing on $(-\infty, 0)$. -/
theorem ramseyHotness_strictMonoOn_neg :
    StrictMonoOn ramseyHotness (Set.Iio 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [ramseyHotness_def, ramseyHotness_def, neg_lt_neg_iff]
  exact (inv_lt_inv_of_neg hT₂ hT₁).mpr hlt

/-- **Additive two-subsystem entropy generation identity.** For two subsystems with additive
entropy $S = S_1(E_1, V_1) + S_2(E_2, V_2)$, fixed total energy $E_1 + E_2 = E_0$ and fixed total
volume $V_1 + V_2 = V_0$, and partial derivatives $\partial_{E_i} S_i = \beta_i$,
$\partial_{V_i} S_i = \beta_i P_i$, the entropy rate equals
$n_1 n_2 [(\beta_1 - \beta_2)\dot{\xi}_E + (\beta_1 P_1 - \beta_2 P_2)\dot{\xi}_V]$. -/
theorem twoSubsystemEntropyRate {S₁ S₂ : ℝ × ℝ → ℝ} {E₁ V₁ E₂ V₂ : ℝ → ℝ}
    {n₁ n₂ E₀ V₀ β₁ P₁ β₂ P₂ E₁' V₁' ξE' ξV' t : ℝ}
    (hn : n₁ + n₂ = 1) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hE_sum : ∀ s, E₁ s + E₂ s = E₀) (hV_sum : ∀ s, V₁ s + V₂ s = V₀)
    (hS₁ : HasFDerivAt S₁
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) β₁).coprod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (β₁ * P₁))) (E₁ t, V₁ t))
    (hS₂ : HasFDerivAt S₂
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) β₂).coprod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (β₂ * P₂))) (E₂ t, V₂ t))
    (hE₁ : HasDerivAt E₁ E₁' t) (hV₁ : HasDerivAt V₁ V₁' t)
    (hξE : HasDerivAt (fun s ↦ E₁ s / n₁ - E₂ s / n₂) ξE' t)
    (hξV : HasDerivAt (fun s ↦ V₁ s / n₁ - V₂ s / n₂) ξV' t) :
    HasDerivAt (fun s ↦ S₁ (E₁ s, V₁ s) + S₂ (E₂ s, V₂ s))
      (n₁ * n₂ * ((β₁ - β₂) * ξE' + (β₁ * P₁ - β₂ * P₂) * ξV')) t := by
  have hE₂_eq : E₂ = fun s ↦ E₀ - E₁ s := funext fun s ↦ eq_sub_of_add_eq' (hE_sum s)
  have hV₂_eq : V₂ = fun s ↦ V₀ - V₁ s := funext fun s ↦ eq_sub_of_add_eq' (hV_sum s)
  have hE₂ : HasDerivAt E₂ (-E₁') t := by
    rw [hE₂_eq]
    simpa using (hasDerivAt_const t E₀).fun_sub hE₁
  have hV₂ : HasDerivAt V₂ (-V₁') t := by
    rw [hV₂_eq]
    simpa using (hasDerivAt_const t V₀).fun_sub hV₁
  have hcomp₁ : HasDerivAt (fun s ↦ S₁ (E₁ s, V₁ s)) (β₁ * E₁' + β₁ * P₁ * V₁') t := by
    have h1 : HasFDerivAt (fun s ↦ S₁ (E₁ s, V₁ s))
        (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) β₁).coprod
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (β₁ * P₁))).comp
          ((ContinuousLinearMap.toSpanSingleton ℝ E₁').prod
            (ContinuousLinearMap.toSpanSingleton ℝ V₁'))) t :=
      hS₁.comp t (hE₁.prodMk hV₁)
    simpa [mul_comm] using h1.hasDerivAt
  have hcomp₂ : HasDerivAt (fun s ↦ S₂ (E₂ s, V₂ s)) (β₂ * (-E₁') + β₂ * P₂ * (-V₁')) t := by
    have h2 : HasFDerivAt (fun s ↦ S₂ (E₂ s, V₂ s))
        (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) β₂).coprod
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (β₂ * P₂))).comp
          ((ContinuousLinearMap.toSpanSingleton ℝ (-E₁')).prod
            (ContinuousLinearMap.toSpanSingleton ℝ (-V₁')))) t :=
      hS₂.comp t (hE₂.prodMk hV₂)
    simpa [mul_comm] using h2.hasDerivAt
  have hsum := hcomp₁.fun_add hcomp₂
  have hE₁_rel : E₁' = n₁ * n₂ * ξE' := by
    have hcalc : HasDerivAt (fun s ↦ E₁ s / n₁ - E₂ s / n₂) (E₁' / n₁ - (-E₁') / n₂) t :=
      (hE₁.div_const n₁).fun_sub (hE₂.div_const n₂)
    have heq := hξE.unique hcalc
    have hdiv : E₁' / n₁ - (-E₁') / n₂ = E₁' / (n₁ * n₂) := by
      calc
        E₁' / n₁ - (-E₁') / n₂ = E₁' * (n₁ + n₂) / (n₁ * n₂) := by
          field_simp
          ring
        _ = E₁' / (n₁ * n₂) := by rw [hn, mul_one]
    rw [hdiv] at heq
    have hnz : n₁ * n₂ ≠ 0 := mul_ne_zero hn₁ hn₂
    calc
      E₁' = (E₁' / (n₁ * n₂)) * (n₁ * n₂) := (div_mul_cancel₀ E₁' hnz).symm
      _ = n₁ * n₂ * ξE' := by rw [← heq, mul_comm]
  have hV₁_rel : V₁' = n₁ * n₂ * ξV' := by
    have hcalc : HasDerivAt (fun s ↦ V₁ s / n₁ - V₂ s / n₂) (V₁' / n₁ - (-V₁') / n₂) t :=
      (hV₁.div_const n₁).fun_sub (hV₂.div_const n₂)
    have heq := hξV.unique hcalc
    have hdiv : V₁' / n₁ - (-V₁') / n₂ = V₁' / (n₁ * n₂) := by
      calc
        V₁' / n₁ - (-V₁') / n₂ = V₁' * (n₁ + n₂) / (n₁ * n₂) := by
          field_simp
          ring
        _ = V₁' / (n₁ * n₂) := by rw [hn, mul_one]
    rw [hdiv] at heq
    have hnz : n₁ * n₂ ≠ 0 := mul_ne_zero hn₁ hn₂
    calc
      V₁' = (V₁' / (n₁ * n₂)) * (n₁ * n₂) := (div_mul_cancel₀ V₁' hnz).symm
      _ = n₁ * n₂ * ξV' := by rw [← heq, mul_comm]
  have halg : β₁ * E₁' + β₁ * P₁ * V₁' + (β₂ * (-E₁') + β₂ * P₂ * (-V₁')) =
      n₁ * n₂ * ((β₁ - β₂) * ξE' + (β₁ * P₁ - β₂ * P₂) * ξV') := by
    rw [hE₁_rel, hV₁_rel]
    ring
  convert hsum using 1
  exact halg.symm

/-- **Ramsey hotness heat-rate identity.** Rewriting inverse temperatures $\beta_i = -\gamma_i$ and
$T = -\gamma^{-1}$ ($\gamma \neq 0$) in `PaperLib.Thermodynamics.twoSubsystemEntropyRate` yields
$T \dot{S} = -(\Delta\gamma / \gamma)\dot{E}_1 - (\Delta(\gamma P) / \gamma)\dot{V}_1$. -/
theorem twoSubsystemRamseyHeatRate {β₁ P₁ β₂ P₂ T E₁' V₁' S' : ℝ} (hT : T ≠ 0)
    (hS : S' = (β₁ - β₂) * E₁' + (β₁ * P₁ - β₂ * P₂) * V₁') :
    let γ := ramseyHotness T
    let γ₁ := -β₁
    let γ₂ := -β₂
    T * S' = -((γ₂ - γ₁) / γ) * E₁' - ((γ₂ * P₂ - γ₁ * P₁) / γ) * V₁' := by
  intro γ γ₁ γ₂
  have hγ : γ = -T⁻¹ := rfl
  have hT_eq : T = -γ⁻¹ := by rw [hγ, neg_inv, neg_neg, inv_inv]
  have hγ_ne : γ ≠ 0 := by
    rw [hγ]
    exact neg_ne_zero.mpr (inv_ne_zero hT)
  rw [hS, hT_eq]
  have h1 : β₁ - β₂ = γ₂ - γ₁ := by dsimp [γ₁, γ₂]; ring
  have h2 : β₁ * P₁ - β₂ * P₂ = γ₂ * P₂ - γ₁ * P₁ := by dsimp [γ₁, γ₂]; ring
  rw [h1, h2]
  field_simp
  ring

/-! ### 5. Concrete positive and negative examples -/

/-- For any $c > 0$, the quadratic potential $\xi \mapsto c \xi^2$ has a single minimum at $0$. -/
theorem isSingleMinAtZero_const_mul_sq {c : ℝ} (hc : 0 < c) :
    IsSingleMinAtZero (fun ξ : ℝ ↦ c * ξ ^ 2) := by
  refine ⟨fun x _ y hy hxy ↦ ?_, fun x hx y _ hxy ↦ ?_⟩
  · have hy0 : y ≤ 0 := hy
    have hsq : y ^ 2 ≤ x ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq hc.le
  · have hx0 : 0 ≤ x := hx
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq hc.le

/-- For any $c > 0$, the inverted quadratic potential $\xi \mapsto -c \xi^2$ has a single maximum
at $0$ and fails to have a single minimum at $0$. -/
theorem isSingleMaxAtZero_neg_const_mul_sq {c : ℝ} (hc : 0 < c) :
    IsSingleMaxAtZero (fun ξ : ℝ ↦ -(c * ξ ^ 2)) ∧
      ¬ IsSingleMinAtZero (fun ξ : ℝ ↦ -(c * ξ ^ 2)) := by
  have hmin : IsSingleMinAtZero (-fun ξ : ℝ ↦ -(c * ξ ^ 2)) := by
    convert isSingleMinAtZero_const_mul_sq hc using 1
    ext ξ
    simp
  refine ⟨isSingleMinAtZero_neg_iff.mp hmin, fun hbad ↦ ?_⟩
  have hle := hbad.zero_le 1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, one_pow,
    mul_one] at hle
  linarith

-- Non-vacuity check for ensemble unimodal stability: on `Fin 2` with binary prior $1/3$,
-- the ensemble average of $\xi^2$ and $2\xi^2$ has a single minimum at $0$.
example :
    ∃ (p : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ),
      ProbabilityTheory.IsProbDist p ∧
      (∀ k, IsSingleMinAtZero (f k)) ∧
      IsSingleMinAtZero (fun ξ ↦ ∑ k, p k * f k ξ) := by
  refine ⟨ProbabilityTheory.binaryPrior (1 / 3),
    fun k ξ ↦ ((k : ℝ) + 1) * ξ ^ 2, ?_, fun k ↦ ?_, ?_⟩
  · exact ProbabilityTheory.isProbDist_binaryPrior (by norm_num) (by norm_num)
  · exact isSingleMinAtZero_const_mul_sq (by positivity)
  · exact IsSingleMinAtZero.probDist_sum
      (ProbabilityTheory.isProbDist_binaryPrior (by norm_num) (by norm_num))
      fun k ↦ isSingleMinAtZero_const_mul_sq (by positivity)

end PaperLib.Thermodynamics

end
