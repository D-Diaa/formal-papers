/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Continuous-Strategy Evolutionary Game Dynamics and Revision Protocols

This module develops measure-theoretic population states, symmetric mixed payoffs, and constrained
revision-protocol dynamics over a continuous real strategy space, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Symmetric mixed payoff functionals**: expected payoff `GameTheory.symmContMixedPayoff` against
  `m` independent opponents distributed according to `μ` and population mean payoff
  `GameTheory.meanContMixedPayoff`, together with indicator-product factorization
  `GameTheory.symmContMixedPayoff_indicator_mul`.
- **Constrained revision protocols and flows**: Brown--von Neumann--Nash (`GameTheory.bnnProtocol`),
  replicator (`GameTheory.replicatorProtocol`), and $\theta$-Smith (`GameTheory.smithProtocol`)
  switching rates subject to a coupled population feasibility predicate `M : ℝ → Measure ℝ → Prop`,
  microscopic inflow--outflow velocity `GameTheory.revisionVelocity`, mass-conserving BNN measure
  flow `GameTheory.bnnMeasureFlow`, and constrained symmetric mixed Nash equilibria
  `GameTheory.IsSymmContMixedNash`.
- **Mass conservation and rest-point characterizations**: Fubini-based total mass conservation
  (`GameTheory.integral_revisionVelocity_eq_zero`, `GameTheory.bnnMeasureFlow_univ_eq_zero`),
  Nash stationarity across all three protocols, and full-support BNN rest-point equivalence
  (`GameTheory.bnnMeasureFlow_eq_zero_iff_isSymmContMixedNash_of_open_superlevel`,
  `GameTheory.bnnMeasureFlow_eq_zero_iff_isSymmContMixedNash`).

## Main definitions

- `GameTheory.symmContMixedPayoff`: continuous-strategy symmetric $(m + 1)$-player mixed payoff.
- `GameTheory.meanContMixedPayoff`: population-averaged expected payoff.
- `GameTheory.bnnProtocol`, `GameTheory.replicatorProtocol`, `GameTheory.smithProtocol`:
  constrained Brown--von Neumann--Nash, replicator, and $\theta$-Smith revision protocols.
- `GameTheory.revisionVelocity`: net microscopic inflow--outflow velocity field.
- `GameTheory.bnnMeasureFlow`: mass-conserving continuous BNN measure flow.
- `GameTheory.IsSymmContMixedNash`: constrained symmetric mixed Nash equilibrium predicate.

## Main results

- `GameTheory.symmContMixedPayoff_indicator_mul`: indicator-product evaluation formula.
- `GameTheory.integral_revisionVelocity_eq_zero`, `GameTheory.bnnMeasureFlow_univ_eq_zero`:
  total population mass conservation for integrable protocols and `bnnMeasureFlow`.
- `GameTheory.IsSymmContMixedNash.ae_eq_meanContMixedPayoff`: almost-everywhere payoff
  equalization at constrained symmetric mixed Nash equilibria.
- `GameTheory.revisionVelocity_replicator_eq_zero_of_isSymmContMixedNash`,
  `GameTheory.revisionVelocity_smith_eq_zero_of_isSymmContMixedNash`,
  `GameTheory.revisionVelocity_bnn_eq_zero_of_isSymmContMixedNash`,
  `GameTheory.bnnMeasureFlow_eq_zero_of_isSymmContMixedNash`: equilibrium rest-point theorems.
- `GameTheory.bnnMeasureFlow_eq_zero_iff_isSymmContMixedNash_of_open_superlevel`,
  `GameTheory.bnnMeasureFlow_eq_zero_iff_isSymmContMixedNash`: full-support BNN rest-point
  equivalence theorems.

## References

* W. H. Sandholm, *Population Games and Evolutionary Dynamics*, MIT Press, Cambridge, MA, 2010,
  Ch. 4 and Ch. 5.
* J. Hofbauer and K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge University
  Press, Cambridge, 1998, Ch. 7 and Ch. 8.
* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007], Springer-Verlag, Berlin, 2007,
  Vol. I, Ch. 2 and Ch. 3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [P. Billingsley, *Convergence of probability measures*][billingsley1999], 2nd ed., John Wiley
  & Sons, Inc., New York, 1999, Ch. 1, doi:10.1002/9780470316962, ISBN 0-471-19745-9, MR1700749.

## Tags

evolutionary game theory, revision protocol, Brown--von Neumann--Nash dynamics,
replicator dynamics, Smith dynamics, Nash stationarity
-/

public section

open MeasureTheory

namespace GameTheory

section SymmetricMixedPayoff

/-- Expected payoff $F(a, \mu) = \int_{\mathbb{R}^m} u(a, b_1, \dots, b_m) \, \mu^{\otimes m}(db)$
for a focal player playing pure strategy `a : ℝ` against `m` independent opponents distributed
according to `μ : Measure ℝ`. -/
@[expose] noncomputable def symmContMixedPayoff {m : ℕ} (u : (Fin (m + 1) → ℝ) → ℝ) (a : ℝ)
    (μ : Measure ℝ) : ℝ :=
  ∫ b : Fin m → ℝ, u (Fin.cons a b) ∂(Measure.pi fun _ : Fin m ↦ μ)

/-- Definitional equality for `GameTheory.symmContMixedPayoff`. -/
theorem symmContMixedPayoff_def {m : ℕ} (u : (Fin (m + 1) → ℝ) → ℝ) (a : ℝ) (μ : Measure ℝ) :
    symmContMixedPayoff u a μ =
      ∫ b : Fin m → ℝ, u (Fin.cons a b) ∂(Measure.pi fun _ : Fin m ↦ μ) :=
  rfl

/-- Evaluation lemma for `GameTheory.symmContMixedPayoff`. -/
theorem symmContMixedPayoff_apply {m : ℕ} (u : (Fin (m + 1) → ℝ) → ℝ) (a : ℝ) (μ : Measure ℝ) :
    symmContMixedPayoff u a μ =
      ∫ b : Fin m → ℝ, u (Fin.cons a b) ∂(Measure.pi fun _ : Fin m ↦ μ) :=
  rfl

/-- Population-averaged payoff
$\bar{F}(\mu) = \int_{\mathbb{R}} F(a, \mu) \, \mu(da)$. -/
@[expose] noncomputable def meanContMixedPayoff (F : ℝ → Measure ℝ → ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ a : ℝ, F a μ ∂μ

/-- Definitional equality for `GameTheory.meanContMixedPayoff`. -/
theorem meanContMixedPayoff_def (F : ℝ → Measure ℝ → ℝ) (μ : Measure ℝ) :
    meanContMixedPayoff F μ = ∫ a : ℝ, F a μ ∂μ :=
  rfl

/-- Evaluation lemma for `GameTheory.meanContMixedPayoff`. -/
theorem meanContMixedPayoff_apply (F : ℝ → Measure ℝ → ℝ) (μ : Measure ℝ) :
    meanContMixedPayoff F μ = ∫ a : ℝ, F a μ ∂μ :=
  rfl

/-- When `u α = Set.indicator C (fun z ↦ g (z 0)) α` for a measurable set `C`, `symmContMixedPayoff`
factors as `g a * (Measure.pi fun _ ↦ μ).real {b | Fin.cons a b ∈ C}`. -/
theorem symmContMixedPayoff_indicator_mul {m : ℕ} {C : Set (Fin (m + 1) → ℝ)}
    (hC : MeasurableSet C) (g : ℝ → ℝ) (a : ℝ) (μ : Measure ℝ) :
    symmContMixedPayoff (Set.indicator C (fun z ↦ g (z 0))) a μ =
      g a * (Measure.pi fun _ : Fin m ↦ μ).real {b : Fin m → ℝ | Fin.cons a b ∈ C} := by
  rw [symmContMixedPayoff_apply]
  let S : Set (Fin m → ℝ) := {b : Fin m → ℝ | Fin.cons a b ∈ C}
  have hind : (fun b : Fin m → ℝ ↦ Set.indicator C (fun z ↦ g (z 0)) (Fin.cons a b)) =
      Set.indicator S (fun _ ↦ g a) := by
    ext b
    by_cases hb : b ∈ S
    · simp only [Set.indicator_of_mem hb,
        Set.indicator_of_mem (show Fin.cons a b ∈ C from hb), Fin.cons_zero]
    · simp only [Set.indicator_of_notMem hb,
        Set.indicator_of_notMem (show Fin.cons a b ∉ C from hb)]
  have hmeas : MeasurableSet S :=
    hC.preimage (measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const measurable_pi_apply i)
  rw [hind, integral_indicator_const (g a) hmeas, smul_eq_mul, mul_comm]

end SymmetricMixedPayoff

section RevisionProtocols

/-- Constrained Brown–von Neumann–Nash (BNN) revision protocol
$\beta^{\mathrm{BNN}}_{x \to a}(\lambda) = \max(F(a, \lambda) - \bar{F}(\lambda), 0)$ when
both `a` and `x` satisfy the coupled feasibility predicate `M · ρ`, and `0` otherwise. -/
@[expose] noncomputable def bnnProtocol (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (ρ : Measure ℝ) (x a : ℝ) : ℝ := by
  classical
  exact if M a ρ ∧ M x ρ then max (F a ρ - meanContMixedPayoff F ρ) 0 else 0

/-- Definitional equality for `GameTheory.bnnProtocol`. -/
theorem bnnProtocol_def (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (ρ : Measure ℝ) (x a : ℝ) :
    bnnProtocol F M ρ x a =
      (by classical exact if M a ρ ∧ M x ρ then max (F a ρ - meanContMixedPayoff F ρ) 0 else 0) :=
  rfl

/-- Constrained replicator revision protocol
$\beta^{\mathrm{Rep}}_{x \to a}(\lambda) = \max(F(a, \lambda) - F(x, \lambda), 0)$ when both
`a` and `x` satisfy `M · ρ`, and `0` otherwise. -/
@[expose] noncomputable def replicatorProtocol (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (ρ : Measure ℝ) (x a : ℝ) : ℝ := by
  classical
  exact if M a ρ ∧ M x ρ then max (F a ρ - F x ρ) 0 else 0

/-- Definitional equality for `GameTheory.replicatorProtocol`. -/
theorem replicatorProtocol_def (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (ρ : Measure ℝ) (x a : ℝ) :
    replicatorProtocol F M ρ x a =
      (by classical exact if M a ρ ∧ M x ρ then max (F a ρ - F x ρ) 0 else 0) :=
  rfl

/-- Constrained $\theta$-Smith revision protocol
$\beta^{\mathrm{Smith}_\theta}_{x \to a}(\lambda) = \max(F(a, \lambda) - F(x, \lambda), 0)^\theta$
when both `a` and `x` satisfy `M · ρ`, and `0` otherwise. -/
@[expose] noncomputable def smithProtocol (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (θ : ℝ) (ρ : Measure ℝ) (x a : ℝ) : ℝ := by
  classical
  exact if M a ρ ∧ M x ρ then (max (F a ρ - F x ρ) 0) ^ θ else 0

/-- Definitional equality for `GameTheory.smithProtocol`. -/
theorem smithProtocol_def (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (θ : ℝ) (ρ : Measure ℝ) (x a : ℝ) :
    smithProtocol F M θ ρ x a =
      (by classical exact if M a ρ ∧ M x ρ then (max (F a ρ - F x ρ) 0) ^ θ else 0) :=
  rfl

/-- Net microscopic inflow–outflow velocity field at strategy `a` under protocol `β` and growth rate
`K`: $V_\beta(a, \lambda) = K \bigl(\int \beta(\lambda, x, a)\,\lambda(dx) -
\int \beta(\lambda, a, x)\,\lambda(dx)\bigr)$. -/
@[expose] noncomputable def revisionVelocity (β : Measure ℝ → ℝ → ℝ → ℝ) (K a : ℝ)
    (ρ : Measure ℝ) : ℝ :=
  K * ((∫ x : ℝ, β ρ x a ∂ρ) - ∫ x : ℝ, β ρ a x ∂ρ)

/-- Definitional equality for `GameTheory.revisionVelocity`. -/
theorem revisionVelocity_def (β : Measure ℝ → ℝ → ℝ → ℝ) (K a : ℝ) (ρ : Measure ℝ) :
    revisionVelocity β K a ρ = K * ((∫ x : ℝ, β ρ x a ∂ρ) - ∫ x : ℝ, β ρ a x ∂ρ) :=
  rfl

/-- Evaluation lemma for `GameTheory.revisionVelocity`. -/
@[simp, grind =]
theorem revisionVelocity_apply (β : Measure ℝ → ℝ → ℝ → ℝ) (K a : ℝ) (ρ : Measure ℝ) :
    revisionVelocity β K a ρ = K * ((∫ x : ℝ, β ρ x a ∂ρ) - ∫ x : ℝ, β ρ a x ∂ρ) :=
  rfl

/-- Mass-conserving continuous Brown–von Neumann–Nash measure flow on Borel subsets `E ⊆ ℝ`
with reference measure `μ`:
$\dot{\lambda}_t(E) = K \bigl(\int_{E \cap M(\lambda)} \max(F(a, \lambda) - \bar{F}(\lambda), 0)
\,\mu(da) - \lambda(E) \int_{M(\lambda)} \max(F(y, \lambda) - \bar{F}(\lambda), 0)
\,\mu(dy)\bigr)$. -/
@[expose] noncomputable def bnnMeasureFlow (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (K : ℝ) (μ ρ : Measure ℝ) (E : Set ℝ) : ℝ :=
  K * ((∫ a in E ∩ {x | M x ρ}, max (F a ρ - meanContMixedPayoff F ρ) 0 ∂μ) -
    ρ.real E * ∫ y in {x | M x ρ}, max (F y ρ - meanContMixedPayoff F ρ) 0 ∂μ)

/-- Definitional equality for `GameTheory.bnnMeasureFlow`. -/
theorem bnnMeasureFlow_def (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (K : ℝ) (μ ρ : Measure ℝ) (E : Set ℝ) :
    bnnMeasureFlow F M K μ ρ E =
      K * ((∫ a in E ∩ {x | M x ρ}, max (F a ρ - meanContMixedPayoff F ρ) 0 ∂μ) -
        ρ.real E * ∫ y in {x | M x ρ}, max (F y ρ - meanContMixedPayoff F ρ) 0 ∂μ) :=
  rfl

/-- Evaluation lemma for `GameTheory.bnnMeasureFlow`. -/
@[simp, grind =]
theorem bnnMeasureFlow_apply (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (K : ℝ) (μ ρ : Measure ℝ) (E : Set ℝ) :
    bnnMeasureFlow F M K μ ρ E =
      K * ((∫ a in E ∩ {x | M x ρ}, max (F a ρ - meanContMixedPayoff F ρ) 0 ∂μ) -
        ρ.real E * ∫ y in {x | M x ρ}, max (F y ρ - meanContMixedPayoff F ρ) 0 ∂μ) :=
  rfl

/-- Population state `ρ : Measure ℝ` is a constrained symmetric mixed Nash equilibrium for payoff
`F` and coupled feasibility predicate `M` if `ρ`-a.e. action satisfies `M a ρ` and every action `a`
satisfying `M a ρ` earns at most `meanContMixedPayoff F ρ`. -/
@[expose] def IsSymmContMixedNash (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (ρ : Measure ℝ) : Prop :=
  (∀ᵐ a ∂ρ, M a ρ) ∧ ∀ a : ℝ, M a ρ → F a ρ ≤ meanContMixedPayoff F ρ

/-- Definitional equality for `GameTheory.IsSymmContMixedNash`. -/
theorem isSymmContMixedNash_def (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (ρ : Measure ℝ) :
    IsSymmContMixedNash F M ρ =
      ((∀ᵐ a ∂ρ, M a ρ) ∧ ∀ a : ℝ, M a ρ → F a ρ ≤ meanContMixedPayoff F ρ) :=
  rfl

/-- Logical characterization of `GameTheory.IsSymmContMixedNash`. -/
@[simp, grind =]
theorem isSymmContMixedNash_iff {F : ℝ → Measure ℝ → ℝ} {M : ℝ → Measure ℝ → Prop}
    {ρ : Measure ℝ} :
    IsSymmContMixedNash F M ρ ↔
      (∀ᵐ a ∂ρ, M a ρ) ∧ ∀ a : ℝ, M a ρ → F a ρ ≤ meanContMixedPayoff F ρ :=
  Iff.rfl

end RevisionProtocols

section MassAndRestPoints

/-- **Total mass conservation** for general revision protocols: whenever `(x, a) ↦ β ρ x a` is
integrable with respect to `ρ.prod ρ` on a finite measure `ρ`, the total population integral
`∫ a, revisionVelocity β K a ρ ∂ρ` vanishes identically. -/
theorem integral_revisionVelocity_eq_zero {β : Measure ℝ → ℝ → ℝ → ℝ} (K : ℝ)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hint : Integrable (fun p : ℝ × ℝ ↦ β ρ p.1 p.2) (ρ.prod ρ)) :
    ∫ a : ℝ, revisionVelocity β K a ρ ∂ρ = 0 := by
  simp only [revisionVelocity_apply, integral_const_mul]
  rw [integral_sub hint.integral_prod_right hint.integral_prod_left,
    integral_integral_swap hint, sub_self, mul_zero]

/-- **Total mass conservation** for `bnnMeasureFlow`: for any probability measure `ρ` and any
reference measure `μ`, `bnnMeasureFlow F M K μ ρ Set.univ = 0`. -/
theorem bnnMeasureFlow_univ_eq_zero (F : ℝ → Measure ℝ → ℝ) (M : ℝ → Measure ℝ → Prop)
    (K : ℝ) (μ ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    bnnMeasureFlow F M K μ ρ Set.univ = 0 := by
  simp only [bnnMeasureFlow_apply, Set.univ_inter, Measure.real, measure_univ,
    ENNReal.toReal_one, one_mul, sub_self, mul_zero]

/-- At any constrained symmetric mixed Nash equilibrium probability measure `ρ` (with
`Integrable (fun a ↦ F a ρ) ρ`), `F a ρ = meanContMixedPayoff F ρ` for `ρ`-almost every `a`. -/
theorem IsSymmContMixedNash.ae_eq_meanContMixedPayoff {F : ℝ → Measure ℝ → ℝ}
    {M : ℝ → Measure ℝ → Prop} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : IsSymmContMixedNash F M ρ) (hint : Integrable (fun a ↦ F a ρ) ρ) :
    ∀ᵐ a ∂ρ, F a ρ = meanContMixedPayoff F ρ := by
  have hnonneg : 0 ≤ᵐ[ρ] fun a ↦ meanContMixedPayoff F ρ - F a ρ := by
    filter_upwards [hρ.1] with a ha
    exact sub_nonneg.mpr (hρ.2 a ha)
  have hint_sub : Integrable (fun a ↦ meanContMixedPayoff F ρ - F a ρ) ρ :=
    (integrable_const _).sub hint
  have hint_zero : ∫ a, (meanContMixedPayoff F ρ - F a ρ) ∂ρ = 0 := by
    rw [integral_sub (integrable_const _) hint, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      meanContMixedPayoff_apply, sub_self]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_sub).mp hint_zero
  filter_upwards [hae0] with a ha
  exact (sub_eq_zero.mp ha).symm

/-- Shared `ρ`-a.e. vanishing helper for pairwise revision velocities at equilibrium. -/
private lemma ae_revisionVelocity_eq_zero_of_ae_eq {F : ℝ → Measure ℝ → ℝ}
    {M : ℝ → Measure ℝ → Prop} {β : Measure ℝ → ℝ → ℝ → ℝ} (K : ℝ) {ρ : Measure ℝ}
    (hM : ∀ᵐ a ∂ρ, M a ρ) (hF : ∀ᵐ a ∂ρ, F a ρ = meanContMixedPayoff F ρ)
    (hzero : ∀ a x : ℝ, M a ρ → M x ρ →
      F a ρ = meanContMixedPayoff F ρ → F x ρ = meanContMixedPayoff F ρ → β ρ x a = 0) :
    ∀ᵐ a ∂ρ, revisionVelocity β K a ρ = 0 := by
  filter_upwards [hM, hF] with a haM haF
  have hin : (∫ x : ℝ, β ρ x a ∂ρ) = 0 :=
    integral_eq_zero_of_ae <|
      (hM.and hF).mono fun x ⟨hxM, hxF⟩ ↦ hzero a x haM hxM haF hxF
  have hout : (∫ x : ℝ, β ρ a x ∂ρ) = 0 :=
    integral_eq_zero_of_ae <|
      (hM.and hF).mono fun x ⟨hxM, hxF⟩ ↦ hzero x a hxM haM hxF haF
  rw [revisionVelocity_apply, hin, hout, sub_self, mul_zero]

/-- Every constrained symmetric mixed Nash equilibrium probability measure `ρ` (with
`Integrable (fun a ↦ F a ρ) ρ`) has zero replicator velocity
`revisionVelocity (replicatorProtocol F M) K a ρ = 0` for `ρ`-almost every `a`. -/
theorem revisionVelocity_replicator_eq_zero_of_isSymmContMixedNash
    {F : ℝ → Measure ℝ → ℝ} {M : ℝ → Measure ℝ → Prop} (K : ℝ) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hρ : IsSymmContMixedNash F M ρ)
    (hint : Integrable (fun a ↦ F a ρ) ρ) :
    ∀ᵐ a ∂ρ, revisionVelocity (replicatorProtocol F M) K a ρ = 0 := by
  classical
  refine ae_revisionVelocity_eq_zero_of_ae_eq K hρ.1
    (hρ.ae_eq_meanContMixedPayoff hint) fun a x haM hxM haF hxF ↦ ?_
  simp only [replicatorProtocol_def, haM, hxM, and_self, ite_true, haF, hxF, sub_self, max_self]

/-- Every constrained symmetric mixed Nash equilibrium probability measure `ρ` (with
`Integrable (fun a ↦ F a ρ) ρ` and `θ ≠ 0`) has zero $\theta$-Smith velocity
`revisionVelocity (smithProtocol F M θ) K a ρ = 0` for `ρ`-almost every `a`. -/
theorem revisionVelocity_smith_eq_zero_of_isSymmContMixedNash
    {F : ℝ → Measure ℝ → ℝ} {M : ℝ → Measure ℝ → Prop} {θ : ℝ} (hθ : θ ≠ 0) (K : ℝ)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : IsSymmContMixedNash F M ρ)
    (hint : Integrable (fun a ↦ F a ρ) ρ) :
    ∀ᵐ a ∂ρ, revisionVelocity (smithProtocol F M θ) K a ρ = 0 := by
  classical
  refine ae_revisionVelocity_eq_zero_of_ae_eq K hρ.1
    (hρ.ae_eq_meanContMixedPayoff hint) fun a x haM hxM haF hxF ↦ ?_
  simp only [smithProtocol_def, haM, hxM, and_self, ite_true, haF, hxF, sub_self, max_self,
    Real.zero_rpow hθ]

/-- Every constrained symmetric mixed Nash equilibrium `ρ` has zero BNN velocity
`revisionVelocity (bnnProtocol F M) K a ρ = 0` at every `a : ℝ`. -/
theorem revisionVelocity_bnn_eq_zero_of_isSymmContMixedNash
    {F : ℝ → Measure ℝ → ℝ} {M : ℝ → Measure ℝ → Prop} (K : ℝ) {ρ : Measure ℝ}
    (hρ : IsSymmContMixedNash F M ρ) (a : ℝ) :
    revisionVelocity (bnnProtocol F M) K a ρ = 0 := by
  classical
  have hzero : ∀ u v : ℝ, bnnProtocol F M ρ u v = 0 := by
    intro u v
    by_cases huv : M v ρ ∧ M u ρ
    · have hle : F v ρ - meanContMixedPayoff F ρ ≤ 0 := sub_nonpos.mpr (hρ.2 v huv.1)
      simp only [bnnProtocol_def, huv.1, huv.2, and_self, ite_true, max_eq_right hle]
    · simp only [bnnProtocol_def, huv, ite_false]
  simp only [revisionVelocity_apply, hzero, integral_zero, sub_self, mul_zero]

/-- Every constrained symmetric mixed Nash equilibrium `ρ` is a stationary point of
`bnnMeasureFlow` for every subset `E : Set ℝ` and every reference measure `μ`. -/
theorem bnnMeasureFlow_eq_zero_of_isSymmContMixedNash
    {F : ℝ → Measure ℝ → ℝ} {M : ℝ → Measure ℝ → Prop} (K : ℝ) (μ : Measure ℝ) {ρ : Measure ℝ}
    (hρ : IsSymmContMixedNash F M ρ) (E : Set ℝ) :
    bnnMeasureFlow F M K μ ρ E = 0 := by
  have hzero : ∀ s : Set ℝ,
      (∫ a in s ∩ {x | M x ρ}, max (F a ρ - meanContMixedPayoff F ρ) 0 ∂μ) = 0 := by
    intro s
    refine setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ ?_
    exact max_eq_right (sub_nonpos.mpr (hρ.2 a ha.2))
  have hzero2 : (∫ y in {x | M x ρ}, max (F y ρ - meanContMixedPayoff F ρ) 0 ∂μ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    exact max_eq_right (sub_nonpos.mpr (hρ.2 y hy))
  rw [bnnMeasureFlow_apply, hzero E, hzero2, mul_zero, sub_zero, mul_zero]

/-- A probability measure supported on a measurable set `S` assigns strictly positive mass to the
sublevel intersection `S ∩ {a | F a ρ ≤ meanContMixedPayoff F ρ}`. -/
private lemma measureReal_sublevel_pos_of_ae_mem {F : ℝ → Measure ℝ → ℝ}
    {M : ℝ → Measure ℝ → Prop} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hS_meas : MeasurableSet {x : ℝ | M x ρ}) (hρ_supp : ∀ᵐ a ∂ρ, M a ρ)
    (hE_meas : MeasurableSet ({x : ℝ | M x ρ} ∩ {a : ℝ | F a ρ ≤ meanContMixedPayoff F ρ}))
    (hF_int_ρ : Integrable (fun a ↦ F a ρ) ρ) :
    0 < ρ.real ({x : ℝ | M x ρ} ∩ {a : ℝ | F a ρ ≤ meanContMixedPayoff F ρ}) := by
  set S : Set ℝ := {x : ℝ | M x ρ}
  set c : ℝ := meanContMixedPayoff F ρ
  let E : Set ℝ := S ∩ {a : ℝ | F a ρ ≤ c}
  by_contra hle
  have hρE_zero : ρ E = 0 := by
    have hreal0 : ρ.real E = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top ρ E)).mp hreal0
  have hpos_ae : ∀ᵐ a ∂ρ, 0 < F a ρ - c := by
    filter_upwards [hρ_supp, compl_mem_ae_iff.mpr (by rw [hρE_zero])] with a haS haE
    have hnot_le : ¬ F a ρ ≤ c := fun hle_c ↦ haE ⟨haS, hle_c⟩
    exact sub_pos.mpr (lt_of_not_ge hnot_le)
  have hnull : ρ (E ∪ Sᶜ) = 0 := measure_union_null hρE_zero (ae_iff.mp hρ_supp)
  have hsub : (E ∪ Sᶜ)ᶜ ⊆ Function.support (fun a ↦ F a ρ - c) := by
    intro a ha
    have haS : a ∈ S := not_not.mp fun hns ↦ ha (Or.inr hns)
    have haE : a ∉ E := fun he ↦ ha (Or.inl he)
    have hnot_le : ¬ F a ρ ≤ c := fun hle_c ↦ haE ⟨haS, hle_c⟩
    exact sub_ne_zero.mpr (lt_of_not_ge hnot_le).ne'
  have hcompl1 : ρ (E ∪ Sᶜ)ᶜ = 1 := by
    rw [measure_compl (hE_meas.union hS_meas.compl) (measure_ne_top ρ _), hnull, tsub_zero,
      measure_univ]
  have hsupp : 0 < ρ (Function.support fun a ↦ F a ρ - c) :=
    lt_of_lt_of_le zero_lt_one (hcompl1 ▸ measure_mono hsub)
  have hint_pos : 0 < ∫ a, (F a ρ - c) ∂ρ :=
    (integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ ha ↦ ha.le)
      (hF_int_ρ.sub (integrable_const c))).mpr hsupp
  have hint_eq : (∫ a, (F a ρ - c) ∂ρ) = 0 := by
    rw [integral_sub hF_int_ρ (integrable_const c), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, c,
      meanContMixedPayoff_apply, sub_self]
  linarith

/-- **Full-support BNN rest-point equivalence (open-superlevel criterion)**: let `ρ` be a
probability measure supported on the measurable feasible set `S := {x | M x ρ}` with
`Integrable (fun a ↦ F a ρ) ρ`, let `K > 0`, and let `μ` be a finite Borel measure charging every
nonempty relatively open subset `U ∩ S` (`IsOpen U`). If `{a ∈ S | F a ρ ≤ meanContMixedPayoff F ρ}`
is measurable, `a ↦ F a ρ` is `μ`-integrable on `S`, and every strict superlevel point `y₀ ∈ S`
with `meanContMixedPayoff F ρ < F y₀ ρ` admits an open set `U` such that `(U ∩ S).Nonempty` and
`meanContMixedPayoff F ρ < F y ρ` on `U ∩ S`, then `ρ` is a stationary point of `bnnMeasureFlow`
if and only if `IsSymmContMixedNash F M ρ`. -/
theorem bnnMeasureFlow_eq_zero_iff_isSymmContMixedNash_of_open_superlevel
    {F : ℝ → Measure ℝ → ℝ} {M : ℝ → Measure ℝ → Prop} {K : ℝ} (hK : 0 < K)
    {μ ρ : Measure ℝ} [IsFiniteMeasure μ] [IsProbabilityMeasure ρ]
    (hS_meas : MeasurableSet {x : ℝ | M x ρ}) (hρ_supp : ∀ᵐ a ∂ρ, M a ρ)
    (hE_meas : MeasurableSet ({x : ℝ | M x ρ} ∩ {a : ℝ | F a ρ ≤ meanContMixedPayoff F ρ}))
    (hF_int_ρ : Integrable (fun a ↦ F a ρ) ρ)
    (hF_int_μ : IntegrableOn (fun a ↦ F a ρ) {x : ℝ | M x ρ} μ)
    (hμ_full : ∀ U : Set ℝ, IsOpen U → (U ∩ {x : ℝ | M x ρ}).Nonempty →
      0 < μ (U ∩ {x : ℝ | M x ρ}))
    (hopen : ∀ y₀ : ℝ, M y₀ ρ → meanContMixedPayoff F ρ < F y₀ ρ →
      ∃ U : Set ℝ, IsOpen U ∧ (U ∩ {x : ℝ | M x ρ}).Nonempty ∧
        ∀ y ∈ U ∩ {x : ℝ | M x ρ}, meanContMixedPayoff F ρ < F y ρ) :
    (∀ E : Set ℝ, MeasurableSet E → bnnMeasureFlow F M K μ ρ E = 0) ↔
      IsSymmContMixedNash F M ρ := by
  refine ⟨fun hflow ↦ ⟨hρ_supp, fun y₀ hy₀ ↦ ?_⟩,
    fun hnash E _ ↦ bnnMeasureFlow_eq_zero_of_isSymmContMixedNash K μ hnash E⟩
  set S : Set ℝ := {x : ℝ | M x ρ}
  set c : ℝ := meanContMixedPayoff F ρ
  let E : Set ℝ := S ∩ {a : ℝ | F a ρ ≤ c}
  -- Step 1: test `bnnMeasureFlow` on the sublevel set `E` to force the outflow integral to vanish.
  have hflowE := hflow E hE_meas
  have hintE : (∫ a in E ∩ S, max (F a ρ - c) 0 ∂μ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ ?_
    exact max_eq_right (sub_nonpos.mpr ha.1.2)
  rw [bnnMeasureFlow_apply, hintE, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at hflowE
  have hρE_pos : 0 < ρ.real E :=
    measureReal_sublevel_pos_of_ae_mem hS_meas hρ_supp hE_meas hF_int_ρ
  have hout_zero : (∫ y in S, max (F y ρ - c) 0 ∂μ) = 0 := by
    rcases hflowE with hK0 | hmul0
    · exact absurd hK0 hK.ne'
    · rcases mul_eq_zero.mp hmul0 with hE0 | hout0
      · exact absurd hE0 hρE_pos.ne'
      · exact hout0
  -- Step 2: deduce `max (F y ρ - c) 0 = 0` `μ.restrict S`-a.e. and refute open superlevels.
  have hint_max : IntegrableOn (fun y ↦ max (F y ρ - c) 0) S μ :=
    (hF_int_μ.sub (integrableOn_const)).sup (integrableOn_const)
  have hae_max : (fun y ↦ max (F y ρ - c) 0) =ᵐ[μ.restrict S] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _) hint_max).mp
      hout_zero
  by_contra hnot_le
  have hlt : c < F y₀ ρ := lt_of_not_ge hnot_le
  obtain ⟨U, hUo, hUS_ne, hUc⟩ := hopen y₀ hy₀ hlt
  have hμUS : 0 < μ (U ∩ S) := hμ_full U hUo hUS_ne
  have hzero_ae : ∀ᵐ y ∂(μ.restrict S), y ∉ U ∩ S := by
    filter_upwards [hae_max] with y hy ⟨hyU, hyS⟩
    have hlt_y : c < F y ρ := hUc y ⟨hyU, hyS⟩
    have hmax_pos : 0 < max (F y ρ - c) 0 := lt_max_of_lt_left (sub_pos.mpr hlt_y)
    exact hmax_pos.ne' hy
  have hmeas_US : MeasurableSet (U ∩ S) := hUo.measurableSet.inter hS_meas
  have hrest0 : (μ.restrict S) (U ∩ S) = 0 := by
    have hae_set := ae_iff.mp hzero_ae
    simpa only [not_not, Set.ofPred_mem_eq] using hae_set
  rw [Measure.restrict_apply hmeas_US, Set.inter_assoc, Set.inter_self] at hrest0
  exact hμUS.ne' hrest0

/-- **Full-support BNN rest-point equivalence**: let `ρ` be a probability measure supported on the
feasible set `S := {x | M x ρ}` (`MeasurableSet S`, `∀ᵐ a ∂ρ, a ∈ S`) with
`Integrable (fun a ↦ F a ρ) ρ`, let `K > 0`, and let `μ` be a finite Borel measure charging every
nonempty relatively open subset `U ∩ S` (`IsOpen U`). If `a ↦ F a ρ` is continuous on `S` and
integrable on `S` with respect to `μ`, then `ρ` is a stationary point of `bnnMeasureFlow`
(`∀ E, MeasurableSet E → bnnMeasureFlow F M K μ ρ E = 0`) if and only if
`IsSymmContMixedNash F M ρ`. -/
theorem bnnMeasureFlow_eq_zero_iff_isSymmContMixedNash
    {F : ℝ → Measure ℝ → ℝ} {M : ℝ → Measure ℝ → Prop} {K : ℝ} (hK : 0 < K)
    {μ ρ : Measure ℝ} [IsFiniteMeasure μ] [IsProbabilityMeasure ρ]
    (hS_meas : MeasurableSet {x : ℝ | M x ρ}) (hρ_supp : ∀ᵐ a ∂ρ, M a ρ)
    (hF_cont : ContinuousOn (fun a ↦ F a ρ) {x : ℝ | M x ρ})
    (hF_int_ρ : Integrable (fun a ↦ F a ρ) ρ)
    (hF_int_μ : IntegrableOn (fun a ↦ F a ρ) {x : ℝ | M x ρ} μ)
    (hμ_full : ∀ U : Set ℝ, IsOpen U → (U ∩ {x : ℝ | M x ρ}).Nonempty →
      0 < μ (U ∩ {x : ℝ | M x ρ})) :
    (∀ E : Set ℝ, MeasurableSet E → bnnMeasureFlow F M K μ ρ E = 0) ↔
      IsSymmContMixedNash F M ρ := by
  set S : Set ℝ := {x : ℝ | M x ρ}
  set c : ℝ := meanContMixedPayoff F ρ
  have hE_meas : MeasurableSet (S ∩ {a : ℝ | F a ρ ≤ c}) := by
    have hpre : MeasurableSet ((Subtype.val : S → ℝ) ⁻¹' {a : ℝ | F a ρ ≤ c}) :=
      hF_cont.domRestrict.measurable measurableSet_Iic
    have himg : Subtype.val '' ((Subtype.val : S → ℝ) ⁻¹' {a : ℝ | F a ρ ≤ c}) =
        S ∩ {a : ℝ | F a ρ ≤ c} := by
      ext a
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff]
      exact ⟨fun ⟨b, hbS, hbc, hba⟩ ↦ hba ▸ ⟨hbS, hbc⟩, fun ⟨haS, hac⟩ ↦ ⟨a, haS, hac, rfl⟩⟩
    rw [← himg]
    exact hS_meas.subtype_image hpre
  refine bnnMeasureFlow_eq_zero_iff_isSymmContMixedNash_of_open_superlevel hK hS_meas hρ_supp
    hE_meas hF_int_ρ hF_int_μ hμ_full fun y₀ hy₀ hlt ↦ ?_
  have hnhds : ∀ᶠ y in nhdsWithin y₀ S, c < F y ρ :=
    (hF_cont y₀ hy₀).eventually (eventually_gt_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hnhds
  obtain ⟨U, hUc, hUo, hy₀U⟩ := eventually_nhds_iff.mp hnhds
  exact ⟨U, hUo, ⟨y₀, hy₀U, hy₀⟩, fun y ⟨hyU, hyS⟩ ↦ hUc y hyU hyS⟩

end MassAndRestPoints

end GameTheory
