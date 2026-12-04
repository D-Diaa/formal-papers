module

public import PaperLib.Statistics.Causal.PotentialOutcome

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Principal Stratification and Nonparametric Identification

This module develops the Frangakis--Rubin principal-stratification framework for post-treatment
variables and heterogeneous causal effects on general measurable spaces under standard Lean axioms.
Given binary potential post-treatment responses $P_0, P_1 : \Omega \to \alpha$ and potential
outcomes $Y_0, Y_1 : \Omega \to E$, principal strata classify units by their joint potential
post-treatment pair $(P_0(\omega), P_1(\omega))$, inducing the canonical trichotomy into
dissociative ($P_1 = P_0$), positive associative ($P_0 < P_1$), and negative associative
($P_1 < P_0$) subpopulations as well as functional variants determined by a comparison map
$g : \alpha \times \alpha \to \beta$.

Within each principal stratum, the principal causal effect (PCE) is the conditional set average
of $Y_1 - Y_0$. Under joint conditional unconfoundedness $A \perp\!\!\!\perp ((P_0, P_1),
(Y_0, Y_1)) \mid m_X$, weak union preserves conditional unconfoundedness of $A$ with $(Y_0, Y_1)$
given $m_X \vee \sigma(P_0, P_1)$, identifying within-stratum covariate-cell potential outcome
means from realized outcomes and yielding nonparametric standardization formulas for principal
causal effects, illustrated on a six-atom probability space with distinct stratum effects.

## Main declarations

- `ProbabilityTheory.principalStratumSet`, `ProbabilityTheory.principalStratumBySet`,
  `ProbabilityTheory.dissociativeStratumSet`, `ProbabilityTheory.posAssociativeStratumSet`,
  `ProbabilityTheory.negAssociativeStratumSet`, `ProbabilityTheory.dissociativeStratumBySet`,
  `ProbabilityTheory.posAssociativeStratumBySet`, `ProbabilityTheory.negAssociativeStratumBySet`:
  joint and functional principal strata together with measurability, pairwise disjointness, and
  trichotomy partition theorems.
- `ProbabilityTheory.principalCausalEffect`, `ProbabilityTheory.principalCausalEffectBy`,
  `ProbabilityTheory.principalCausalEffect_eq_sub`,
  `ProbabilityTheory.principalCausalEffectBy_eq_sub`,
  `ProbabilityTheory.avgTreatmentEffect_eq_add_principalCausalEffectBy_trichotomy`:
  principal causal effects, set-average linearity, and probability-weighted trichotomy
  decomposition of the average treatment effect.
- `ProbabilityTheory.IsJointlyUnconfounded`,
  `ProbabilityTheory.IsJointlyUnconfounded.isUnconfounded_postTreatment`,
  `ProbabilityTheory.IsJointlyUnconfounded.isUnconfounded_outcome`,
  `ProbabilityTheory.IsJointlyUnconfounded.isUnconfounded_sup_postTreatment`:
  joint conditional unconfoundedness, marginal projections, and weak union onto
  $m_X \vee \sigma(P_0, P_1)$.
- `ProbabilityTheory.setAverage_realizedOutcome_inter_stratum_eq`,
  `ProbabilityTheory.setAverage_realizedOutcome_inter_stratum_fiber_eq`,
  `ProbabilityTheory.principalCausalEffectBy_eq_sum_covariate_cells`,
  `ProbabilityTheory.principalCausalEffectBy_eq_setAverage_sub_of_isJointlyUnconfounded_bot`:
  nonparametric identification of within-stratum observed-arm means and finite-covariate
  standardization formulas for principal causal effects.
- `ProbabilityTheory.exists_principalStratification_identification_witness`:
  concrete six-atom probability witness on `Bool × Fin 3` satisfying joint unconfoundedness
  with positive-probability dissociative and positive associative strata and distinct PCEs.
-/

namespace ProbabilityTheory

open Function MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

public section

section PrincipalStrataDefs

variable {Ω α β : Type*}

/-- The principal stratum $\{\omega \in \Omega \mid (P_0(\omega), P_1(\omega)) \in S\}$
determined by a joint post-treatment event $S \subseteq \alpha \times \alpha$. -/
def principalStratumSet (P : Bool → Ω → α) (S : Set (α × α)) : Set Ω :=
  {ω | (P false ω, P true ω) ∈ S}

/-- Definitional equality for `ProbabilityTheory.principalStratumSet`. -/
theorem principalStratumSet_def (P : Bool → Ω → α) (S : Set (α × α)) :
    principalStratumSet P S = {ω | (P false ω, P true ω) ∈ S} := by rfl

/-- Membership characterization for `ProbabilityTheory.principalStratumSet`. -/
@[simp, grind =] theorem mem_principalStratumSet_iff (P : Bool → Ω → α) (S : Set (α × α))
    (ω : Ω) : ω ∈ principalStratumSet P S ↔ (P false ω, P true ω) ∈ S := by rfl

/-- The functional principal stratum $\{\omega \in \Omega \mid g(P_0(\omega), P_1(\omega)) \in S\}$
determined by a comparison map $g : \alpha \times \alpha \to \beta$ and $S \subseteq \beta$. -/
def principalStratumBySet (g : α → α → β) (P : Bool → Ω → α) (S : Set β) : Set Ω :=
  {ω | g (P false ω) (P true ω) ∈ S}

/-- Definitional equality for `ProbabilityTheory.principalStratumBySet`. -/
theorem principalStratumBySet_def (g : α → α → β) (P : Bool → Ω → α) (S : Set β) :
    principalStratumBySet g P S = {ω | g (P false ω) (P true ω) ∈ S} := by rfl

/-- Membership characterization for `ProbabilityTheory.principalStratumBySet`. -/
@[simp, grind =] theorem mem_principalStratumBySet_iff (g : α → α → β) (P : Bool → Ω → α)
    (S : Set β) (ω : Ω) :
    ω ∈ principalStratumBySet g P S ↔ g (P false ω) (P true ω) ∈ S := by rfl

/-- The dissociative principal stratum $\{\omega \in \Omega \mid P_1(\omega) = P_0(\omega)\}$
of units whose post-treatment variable is unaffected by treatment. -/
def dissociativeStratumSet (P : Bool → Ω → α) : Set Ω :=
  {ω | P true ω = P false ω}

/-- Definitional equality for `ProbabilityTheory.dissociativeStratumSet`. -/
theorem dissociativeStratumSet_def (P : Bool → Ω → α) :
    dissociativeStratumSet P = {ω | P true ω = P false ω} := by rfl

/-- Membership characterization for `ProbabilityTheory.dissociativeStratumSet`. -/
@[simp, grind =] theorem mem_dissociativeStratumSet_iff (P : Bool → Ω → α) (ω : Ω) :
    ω ∈ dissociativeStratumSet P ↔ P true ω = P false ω := by rfl

/-- The positive associative principal stratum
$\{\omega \in \Omega \mid P_0(\omega) < P_1(\omega)\}$. -/
def posAssociativeStratumSet [LT α] (P : Bool → Ω → α) : Set Ω :=
  {ω | P false ω < P true ω}

/-- Definitional equality for `ProbabilityTheory.posAssociativeStratumSet`. -/
theorem posAssociativeStratumSet_def [LT α] (P : Bool → Ω → α) :
    posAssociativeStratumSet P = {ω | P false ω < P true ω} := by rfl

/-- Membership characterization for `ProbabilityTheory.posAssociativeStratumSet`. -/
@[simp, grind =] theorem mem_posAssociativeStratumSet_iff [LT α] (P : Bool → Ω → α) (ω : Ω) :
    ω ∈ posAssociativeStratumSet P ↔ P false ω < P true ω := by rfl

/-- The negative associative principal stratum
$\{\omega \in \Omega \mid P_1(\omega) < P_0(\omega)\}$. -/
def negAssociativeStratumSet [LT α] (P : Bool → Ω → α) : Set Ω :=
  {ω | P true ω < P false ω}

/-- Definitional equality for `ProbabilityTheory.negAssociativeStratumSet`. -/
theorem negAssociativeStratumSet_def [LT α] (P : Bool → Ω → α) :
    negAssociativeStratumSet P = {ω | P true ω < P false ω} := by rfl

/-- Membership characterization for `ProbabilityTheory.negAssociativeStratumSet`. -/
@[simp, grind =] theorem mem_negAssociativeStratumSet_iff [LT α] (P : Bool → Ω → α) (ω : Ω) :
    ω ∈ negAssociativeStratumSet P ↔ P true ω < P false ω := by rfl

/-- The functional dissociative principal stratum
$\{\omega \in \Omega \mid g(P_0(\omega), P_1(\omega)) = 0\}$. -/
def dissociativeStratumBySet [Zero β] (g : α → α → β) (P : Bool → Ω → α) : Set Ω :=
  {ω | g (P false ω) (P true ω) = 0}

/-- Definitional equality for `ProbabilityTheory.dissociativeStratumBySet`. -/
theorem dissociativeStratumBySet_def [Zero β] (g : α → α → β) (P : Bool → Ω → α) :
    dissociativeStratumBySet g P = {ω | g (P false ω) (P true ω) = 0} := by rfl

/-- Membership characterization for `ProbabilityTheory.dissociativeStratumBySet`. -/
@[simp, grind =] theorem mem_dissociativeStratumBySet_iff [Zero β] (g : α → α → β)
    (P : Bool → Ω → α) (ω : Ω) :
    ω ∈ dissociativeStratumBySet g P ↔ g (P false ω) (P true ω) = 0 := by rfl

/-- The functional positive associative principal stratum
$\{\omega \in \Omega \mid 0 < g(P_0(\omega), P_1(\omega))\}$. -/
def posAssociativeStratumBySet [Zero β] [LT β] (g : α → α → β) (P : Bool → Ω → α) : Set Ω :=
  {ω | 0 < g (P false ω) (P true ω)}

/-- Definitional equality for `ProbabilityTheory.posAssociativeStratumBySet`. -/
theorem posAssociativeStratumBySet_def [Zero β] [LT β] (g : α → α → β) (P : Bool → Ω → α) :
    posAssociativeStratumBySet g P = {ω | 0 < g (P false ω) (P true ω)} := by rfl

/-- Membership characterization for `ProbabilityTheory.posAssociativeStratumBySet`. -/
@[simp, grind =] theorem mem_posAssociativeStratumBySet_iff [Zero β] [LT β] (g : α → α → β)
    (P : Bool → Ω → α) (ω : Ω) :
    ω ∈ posAssociativeStratumBySet g P ↔ 0 < g (P false ω) (P true ω) := by rfl

/-- The functional negative associative principal stratum
$\{\omega \in \Omega \mid g(P_0(\omega), P_1(\omega)) < 0\}$. -/
def negAssociativeStratumBySet [Zero β] [LT β] (g : α → α → β) (P : Bool → Ω → α) : Set Ω :=
  {ω | g (P false ω) (P true ω) < 0}

/-- Definitional equality for `ProbabilityTheory.negAssociativeStratumBySet`. -/
theorem negAssociativeStratumBySet_def [Zero β] [LT β] (g : α → α → β) (P : Bool → Ω → α) :
    negAssociativeStratumBySet g P = {ω | g (P false ω) (P true ω) < 0} := by rfl

/-- Membership characterization for `ProbabilityTheory.negAssociativeStratumBySet`. -/
@[simp, grind =] theorem mem_negAssociativeStratumBySet_iff [Zero β] [LT β] (g : α → α → β)
    (P : Bool → Ω → α) (ω : Ω) :
    ω ∈ negAssociativeStratumBySet g P ↔ g (P false ω) (P true ω) < 0 := by rfl

end PrincipalStrataDefs

section PrincipalStrataProperties

variable {Ω α β : Type*}

/-- Expressing `principalStratumBySet` as a `principalStratumSet` via preimage. -/
theorem principalStratumBySet_eq_principalStratumSet (g : α → α → β) (P : Bool → Ω → α)
    (S : Set β) :
    principalStratumBySet g P S = principalStratumSet P ((fun p : α × α ↦ g p.1 p.2) ⁻¹' S) := by
  rfl

/-- Expressing `dissociativeStratumBySet` as `principalStratumBySet g P {0}`. -/
theorem dissociativeStratumBySet_eq_principalStratumBySet [Zero β] (g : α → α → β)
    (P : Bool → Ω → α) :
    dissociativeStratumBySet g P = principalStratumBySet g P {0} := by rfl

/-- Expressing `posAssociativeStratumBySet` as `principalStratumBySet g P (Ioi 0)`. -/
theorem posAssociativeStratumBySet_eq_principalStratumBySet [Zero β] [Preorder β] (g : α → α → β)
    (P : Bool → Ω → α) :
    posAssociativeStratumBySet g P = principalStratumBySet g P (Ioi 0) := by rfl

/-- Expressing `negAssociativeStratumBySet` as `principalStratumBySet g P (Iio 0)`. -/
theorem negAssociativeStratumBySet_eq_principalStratumBySet [Zero β] [Preorder β] (g : α → α → β)
    (P : Bool → Ω → α) :
    negAssociativeStratumBySet g P = principalStratumBySet g P (Iio 0) := by rfl

/-- Measurability of `principalStratumSet P S` with respect to `m`. -/
theorem _root_.MeasurableSet.principalStratumSet {m : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Bool → Ω → α} {S : Set (α × α)} (hP₀ : Measurable[m] (P false))
    (hP₁ : Measurable[m] (P true)) (hS : MeasurableSet S) :
    MeasurableSet[m] (ProbabilityTheory.principalStratumSet P S) :=
  (hP₀.prodMk hP₁) hS

/-- Measurability of `principalStratumBySet g P S` when `Function.uncurry g` is measurable. -/
theorem _root_.MeasurableSet.principalStratumBySet {m : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] {g : α → α → β} {P : Bool → Ω → α} {S : Set β}
    (hg : Measurable (Function.uncurry g)) (hP₀ : Measurable[m] (P false))
    (hP₁ : Measurable[m] (P true)) (hS : MeasurableSet S) :
    MeasurableSet[m] (ProbabilityTheory.principalStratumBySet g P S) :=
  (hg.comp (hP₀.prodMk hP₁)) hS

/-- Measurability of `principalStratumBySet g P S` when `ω ↦ g (P false ω) (P true ω)` is
`m`-measurable. -/
theorem _root_.MeasurableSet.principalStratumBySet_of_measurable {m : MeasurableSpace Ω}
    [MeasurableSpace β] {g : α → α → β} {P : Bool → Ω → α} {S : Set β}
    (hgP : Measurable[m] fun ω ↦ g (P false ω) (P true ω)) (hS : MeasurableSet S) :
    MeasurableSet[m] (ProbabilityTheory.principalStratumBySet g P S) :=
  hgP hS

/-- Measurability of `dissociativeStratumSet P` with respect to `m`. -/
theorem _root_.MeasurableSet.dissociativeStratumSet {m : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableEq α] {P : Bool → Ω → α} (hP₀ : Measurable[m] (P false))
    (hP₁ : Measurable[m] (P true)) :
    MeasurableSet[m] (ProbabilityTheory.dissociativeStratumSet P) :=
  measurableSet_eq_fun hP₁ hP₀

/-- Measurability of `posAssociativeStratumSet P` with respect to `m`. -/
theorem _root_.MeasurableSet.posAssociativeStratumSet {m : MeasurableSpace Ω} [LinearOrder α]
    [TopologicalSpace α] [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [BorelSpace α] {P : Bool → Ω → α} (hP₀ : Measurable[m] (P false))
    (hP₁ : Measurable[m] (P true)) :
    MeasurableSet[m] (ProbabilityTheory.posAssociativeStratumSet P) :=
  measurableSet_lt hP₀ hP₁

/-- Measurability of `negAssociativeStratumSet P` with respect to `m`. -/
theorem _root_.MeasurableSet.negAssociativeStratumSet {m : MeasurableSpace Ω} [LinearOrder α]
    [TopologicalSpace α] [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [BorelSpace α] {P : Bool → Ω → α} (hP₀ : Measurable[m] (P false))
    (hP₁ : Measurable[m] (P true)) :
    MeasurableSet[m] (ProbabilityTheory.negAssociativeStratumSet P) :=
  measurableSet_lt hP₁ hP₀

/-- Measurability of `dissociativeStratumBySet g P` with respect to `m`. -/
theorem _root_.MeasurableSet.dissociativeStratumBySet {m : MeasurableSpace Ω} [Zero β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] {g : α → α → β}
    {P : Bool → Ω → α} (hg : Measurable (Function.uncurry g)) (hP₀ : Measurable[m] (P false))
    (hP₁ : Measurable[m] (P true)) :
    MeasurableSet[m] (ProbabilityTheory.dissociativeStratumBySet g P) :=
  .principalStratumBySet hg hP₀ hP₁ (measurableSet_singleton 0)

/-- Measurability of `posAssociativeStratumBySet g P` with respect to `m`. -/
theorem _root_.MeasurableSet.posAssociativeStratumBySet {m : MeasurableSpace Ω} [LinearOrder β]
    [Zero β] [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace α] [MeasurableSpace β]
    [BorelSpace β] {g : α → α → β} {P : Bool → Ω → α} (hg : Measurable (Function.uncurry g))
    (hP₀ : Measurable[m] (P false)) (hP₁ : Measurable[m] (P true)) :
    MeasurableSet[m] (ProbabilityTheory.posAssociativeStratumBySet g P) :=
  .principalStratumBySet hg hP₀ hP₁ measurableSet_Ioi

/-- Measurability of `negAssociativeStratumBySet g P` with respect to `m`. -/
theorem _root_.MeasurableSet.negAssociativeStratumBySet {m : MeasurableSpace Ω} [LinearOrder β]
    [Zero β] [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace α] [MeasurableSpace β]
    [BorelSpace β] {g : α → α → β} {P : Bool → Ω → α} (hg : Measurable (Function.uncurry g))
    (hP₀ : Measurable[m] (P false)) (hP₁ : Measurable[m] (P true)) :
    MeasurableSet[m] (ProbabilityTheory.negAssociativeStratumBySet g P) :=
  .principalStratumBySet hg hP₀ hP₁ measurableSet_Iio

/-- Pairwise disjointness of `dissociativeStratumSet` and `posAssociativeStratumSet`. -/
theorem disjoint_dissociativeStratumSet_posAssociativeStratumSet [Preorder α]
    (P : Bool → Ω → α) :
    Disjoint (dissociativeStratumSet P) (posAssociativeStratumSet P) := by
  rw [Set.disjoint_left]
  intro ω h₀ h₁
  rw [mem_dissociativeStratumSet_iff] at h₀
  rw [mem_posAssociativeStratumSet_iff, h₀] at h₁
  exact lt_irrefl _ h₁

/-- Pairwise disjointness of `dissociativeStratumSet` and `negAssociativeStratumSet`. -/
theorem disjoint_dissociativeStratumSet_negAssociativeStratumSet [Preorder α]
    (P : Bool → Ω → α) :
    Disjoint (dissociativeStratumSet P) (negAssociativeStratumSet P) := by
  rw [Set.disjoint_left]
  intro ω h₀ h₁
  rw [mem_dissociativeStratumSet_iff] at h₀
  rw [mem_negAssociativeStratumSet_iff, h₀] at h₁
  exact lt_irrefl _ h₁

/-- Pairwise disjointness of `posAssociativeStratumSet` and `negAssociativeStratumSet`. -/
theorem disjoint_posAssociativeStratumSet_negAssociativeStratumSet [Preorder α]
    (P : Bool → Ω → α) :
    Disjoint (posAssociativeStratumSet P) (negAssociativeStratumSet P) := by
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rw [mem_posAssociativeStratumSet_iff] at h₁
  rw [mem_negAssociativeStratumSet_iff] at h₂
  exact lt_asymm h₁ h₂

/-- Trichotomy partition of $\Omega$ into dissociative, positive associative, and negative
associative strata on a linear order. -/
theorem dissociativeStratumSet_union_posAssociativeStratumSet_union_negAssociativeStratumSet
    [LinearOrder α] (P : Bool → Ω → α) :
    dissociativeStratumSet P ∪ posAssociativeStratumSet P ∪ negAssociativeStratumSet P =
      Set.univ := by
  ext ω
  simp only [mem_union, mem_dissociativeStratumSet_iff, mem_posAssociativeStratumSet_iff,
    mem_negAssociativeStratumSet_iff, mem_univ, iff_true]
  rcases lt_trichotomy (P false ω) (P true ω) with hlt | heq | hgt
  · exact Or.inl (Or.inr hlt)
  · exact Or.inl (Or.inl heq.symm)
  · exact Or.inr hgt

/-- Pairwise disjointness of `dissociativeStratumBySet` and `posAssociativeStratumBySet`. -/
theorem disjoint_dissociativeStratumBySet_posAssociativeStratumBySet [Zero β] [Preorder β]
    (g : α → α → β) (P : Bool → Ω → α) :
    Disjoint (dissociativeStratumBySet g P) (posAssociativeStratumBySet g P) := by
  rw [Set.disjoint_left]
  intro ω h₀ h₁
  rw [mem_dissociativeStratumBySet_iff] at h₀
  rw [mem_posAssociativeStratumBySet_iff, h₀] at h₁
  exact lt_irrefl _ h₁

/-- Pairwise disjointness of `dissociativeStratumBySet` and `negAssociativeStratumBySet`. -/
theorem disjoint_dissociativeStratumBySet_negAssociativeStratumBySet [Zero β] [Preorder β]
    (g : α → α → β) (P : Bool → Ω → α) :
    Disjoint (dissociativeStratumBySet g P) (negAssociativeStratumBySet g P) := by
  rw [Set.disjoint_left]
  intro ω h₀ h₁
  rw [mem_dissociativeStratumBySet_iff] at h₀
  rw [mem_negAssociativeStratumBySet_iff, h₀] at h₁
  exact lt_irrefl _ h₁

/-- Pairwise disjointness of `posAssociativeStratumBySet` and `negAssociativeStratumBySet`. -/
theorem disjoint_posAssociativeStratumBySet_negAssociativeStratumBySet [Zero β] [Preorder β]
    (g : α → α → β) (P : Bool → Ω → α) :
    Disjoint (posAssociativeStratumBySet g P) (negAssociativeStratumBySet g P) := by
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rw [mem_posAssociativeStratumBySet_iff] at h₁
  rw [mem_negAssociativeStratumBySet_iff] at h₂
  exact lt_asymm h₁ h₂

/-- Trichotomy partition of $\Omega$ into functional dissociative, positive associative, and
negative associative strata on a linear order. -/
theorem dissociativeStratumBySet_union_posAssociativeStratumBySet_union_negAssociativeStratumBySet
    [Zero β] [LinearOrder β] (g : α → α → β) (P : Bool → Ω → α) :
    dissociativeStratumBySet g P ∪ posAssociativeStratumBySet g P ∪
      negAssociativeStratumBySet g P = Set.univ := by
  ext ω
  simp only [mem_union, mem_dissociativeStratumBySet_iff, mem_posAssociativeStratumBySet_iff,
    mem_negAssociativeStratumBySet_iff, mem_univ, iff_true]
  rcases lt_trichotomy (g (P false ω) (P true ω)) 0 with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl (Or.inl heq)
  · exact Or.inl (Or.inr hgt)

end PrincipalStrataProperties

section PrincipalCausalEffects

variable {Ω α β E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The principal causal effect
$\tau_{\mathrm{PCE}}(Y; P \in S, \mu) := \mathbb{E}_\mu[Y_1 - Y_0 \mid (P_0, P_1) \in S]$
on a joint post-treatment stratum $S \subseteq \alpha \times \alpha$. -/
noncomputable def principalCausalEffect (Y : Bool → Ω → E) (P : Bool → Ω → α)
    (S : Set (α × α)) (μ : Measure Ω) : E :=
  ⨍ ω in principalStratumSet P S, (Y true ω - Y false ω) ∂μ

/-- Definitional equality for `ProbabilityTheory.principalCausalEffect`. -/
theorem principalCausalEffect_def (Y : Bool → Ω → E) (P : Bool → Ω → α)
    (S : Set (α × α)) (μ : Measure Ω) :
    principalCausalEffect Y P S μ =
      ⨍ ω in principalStratumSet P S, (Y true ω - Y false ω) ∂μ := by rfl

/-- The functional principal causal effect
$\tau_{\mathrm{PCE}, g}(Y; P \in S, \mu) := \mathbb{E}_\mu[Y_1 - Y_0 \mid g(P_0, P_1) \in S]$
on a functional principal stratum $S \subseteq \beta$. -/
noncomputable def principalCausalEffectBy (g : α → α → β) (Y : Bool → Ω → E)
    (P : Bool → Ω → α) (S : Set β) (μ : Measure Ω) : E :=
  ⨍ ω in principalStratumBySet g P S, (Y true ω - Y false ω) ∂μ

/-- Definitional equality for `ProbabilityTheory.principalCausalEffectBy`. -/
theorem principalCausalEffectBy_def (g : α → α → β) (Y : Bool → Ω → E)
    (P : Bool → Ω → α) (S : Set β) (μ : Measure Ω) :
    principalCausalEffectBy g Y P S μ =
      ⨍ ω in principalStratumBySet g P S, (Y true ω - Y false ω) ∂μ := by rfl

/-- Expressing `principalCausalEffect` via `principalCausalEffectBy Prod.mk`. -/
theorem principalCausalEffect_eq_principalCausalEffectBy (Y : Bool → Ω → E) (P : Bool → Ω → α)
    (S : Set (α × α)) (μ : Measure Ω) :
    principalCausalEffect Y P S μ = principalCausalEffectBy Prod.mk Y P S μ := by rfl

/-- Rewriting `principalCausalEffect` in terms of `individualEffect`. -/
theorem principalCausalEffect_eq_setAverage_individualEffect (Y : Bool → Ω → E)
    (P : Bool → Ω → α) (S : Set (α × α)) (μ : Measure Ω) :
    principalCausalEffect Y P S μ =
      ⨍ ω in principalStratumSet P S, individualEffect Y ω ∂μ := by rfl

/-- Rewriting `principalCausalEffectBy` in terms of `individualEffect`. -/
theorem principalCausalEffectBy_eq_setAverage_individualEffect (g : α → α → β)
    (Y : Bool → Ω → E) (P : Bool → Ω → α) (S : Set β) (μ : Measure Ω) :
    principalCausalEffectBy g Y P S μ =
      ⨍ ω in principalStratumBySet g P S, individualEffect Y ω ∂μ := by rfl

/-- Linearity of `principalCausalEffect` for potential outcomes integrable on the stratum. -/
theorem principalCausalEffect_eq_sub {μ : Measure Ω} {Y : Bool → Ω → E} {P : Bool → Ω → α}
    {S : Set (α × α)} (hY₀ : IntegrableOn (Y false) (principalStratumSet P S) μ)
    (hY₁ : IntegrableOn (Y true) (principalStratumSet P S) μ) :
    principalCausalEffect Y P S μ =
      (⨍ ω in principalStratumSet P S, Y true ω ∂μ) -
        (⨍ ω in principalStratumSet P S, Y false ω ∂μ) :=
  setAverage_fun_sub hY₁ hY₀

/-- Linearity of `principalCausalEffectBy` for potential outcomes integrable on the stratum. -/
theorem principalCausalEffectBy_eq_sub {μ : Measure Ω} {g : α → α → β} {Y : Bool → Ω → E}
    {P : Bool → Ω → α} {S : Set β}
    (hY₀ : IntegrableOn (Y false) (principalStratumBySet g P S) μ)
    (hY₁ : IntegrableOn (Y true) (principalStratumBySet g P S) μ) :
    principalCausalEffectBy g Y P S μ =
      (⨍ ω in principalStratumBySet g P S, Y true ω ∂μ) -
        (⨍ ω in principalStratumBySet g P S, Y false ω ∂μ) :=
  setAverage_fun_sub hY₁ hY₀

/-- On `Set.univ` under a probability measure, `principalCausalEffectBy` equals
`avgTreatmentEffect`. -/
theorem principalCausalEffectBy_univ {μ : Measure Ω} [IsProbabilityMeasure μ] (g : α → α → β)
    (Y : Bool → Ω → E) (P : Bool → Ω → α) :
    principalCausalEffectBy g Y P Set.univ μ = avgTreatmentEffect Y μ := by
  have huniv : principalStratumBySet g P Set.univ = Set.univ := by ext ω; simp
  rw [principalCausalEffectBy_def, huniv, setAverage_eq, Measure.restrict_univ, probReal_univ,
    inv_one, one_smul, avgTreatmentEffect_def]

/-- On the empty stratum, `principalCausalEffectBy` vanishes. -/
@[simp] theorem principalCausalEffectBy_empty (g : α → α → β) (Y : Bool → Ω → E)
    (P : Bool → Ω → α) (μ : Measure Ω) :
    principalCausalEffectBy g Y P ∅ μ = 0 := by
  have hempty : principalStratumBySet g P ∅ = ∅ := by ext ω; simp
  rw [principalCausalEffectBy_def, hempty, setAverage_eq, Measure.restrict_empty,
    integral_zero_measure, smul_zero]

/-- Probability-weighted decomposition of `avgTreatmentEffect` across the functional dissociative,
positive associative, and negative associative principal strata. -/
theorem avgTreatmentEffect_eq_add_principalCausalEffectBy_trichotomy [Zero β] [LinearOrder β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : α → α → β} {Y : Bool → Ω → E}
    {P : Bool → Ω → α} (hpos : MeasurableSet (posAssociativeStratumBySet g P))
    (hneg : MeasurableSet (negAssociativeStratumBySet g P))
    (hY₀ : Integrable (Y false) μ) (hY₁ : Integrable (Y true) μ) :
    avgTreatmentEffect Y μ =
      μ.real (dissociativeStratumBySet g P) • principalCausalEffectBy g Y P {0} μ +
        μ.real (posAssociativeStratumBySet g P) • principalCausalEffectBy g Y P (Ioi 0) μ +
        μ.real (negAssociativeStratumBySet g P) • principalCausalEffectBy g Y P (Iio 0) μ := by
  have hΔ : Integrable (fun ω ↦ Y true ω - Y false ω) μ := hY₁.sub hY₀
  have hd₁ : Disjoint (dissociativeStratumBySet g P) (posAssociativeStratumBySet g P) :=
    disjoint_dissociativeStratumBySet_posAssociativeStratumBySet g P
  have hd₂ : Disjoint (dissociativeStratumBySet g P ∪ posAssociativeStratumBySet g P)
      (negAssociativeStratumBySet g P) :=
    Set.disjoint_union_left.mpr
      ⟨disjoint_dissociativeStratumBySet_negAssociativeStratumBySet g P,
       disjoint_posAssociativeStratumBySet_negAssociativeStratumBySet g P⟩
  have huniv :=
    dissociativeStratumBySet_union_posAssociativeStratumBySet_union_negAssociativeStratumBySet g P
  rw [principalCausalEffectBy_def, principalCausalEffectBy_def, principalCausalEffectBy_def,
    ← dissociativeStratumBySet_eq_principalStratumBySet,
    ← posAssociativeStratumBySet_eq_principalStratumBySet,
    ← negAssociativeStratumBySet_eq_principalStratumBySet,
    measure_smul_setAverage _ (measure_ne_top μ _),
    measure_smul_setAverage _ (measure_ne_top μ _),
    measure_smul_setAverage _ (measure_ne_top μ _),
    ← setIntegral_union hd₁ hpos hΔ.integrableOn hΔ.integrableOn,
    ← setIntegral_union hd₂ hneg hΔ.integrableOn hΔ.integrableOn,
    huniv, setIntegral_univ, avgTreatmentEffect_def]

end PrincipalCausalEffects

section JointUnconfoundedness

/-- Joint conditional unconfoundedness (principal ignorability / joint strong ignorability):
treatment $A$ is conditionally independent of $\bigl((P_0, P_1), (Y_0, Y_1)\bigr)$ given $m_X$
under $\mu$. -/
def IsJointlyUnconfounded {Ω α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (A : Ω → Bool) (P : Bool → Ω → α) (Y : Bool → Ω → β) (mX : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hmX : mX ≤ mΩ) (μ : Measure Ω)
    [IsFiniteMeasure μ] : Prop :=
  IsUnconfounded A (fun ω ↦ (P false ω, P true ω)) (fun ω ↦ (Y false ω, Y true ω)) mX hmX μ

/-- Definitional equality for `ProbabilityTheory.IsJointlyUnconfounded`. -/
theorem isJointlyUnconfounded_def {Ω α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (A : Ω → Bool) (P : Bool → Ω → α) (Y : Bool → Ω → β) (mX : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hmX : mX ≤ mΩ) (μ : Measure Ω)
    [IsFiniteMeasure μ] :
    IsJointlyUnconfounded A P Y mX hmX μ =
      IsUnconfounded A (fun ω ↦ (P false ω, P true ω)) (fun ω ↦ (Y false ω, Y true ω))
        mX hmX μ := by rfl

/-- Characterization of `ProbabilityTheory.IsJointlyUnconfounded` via `IsUnconfounded`. -/
@[simp, grind =] theorem isJointlyUnconfounded_iff {Ω α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {A : Ω → Bool} {P : Bool → Ω → α} {Y : Bool → Ω → β}
    {mX mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {hmX : mX ≤ mΩ} {μ : Measure Ω}
    [IsFiniteMeasure μ] :
    IsJointlyUnconfounded A P Y mX hmX μ ↔
      IsUnconfounded A (fun ω ↦ (P false ω, P true ω)) (fun ω ↦ (Y false ω, Y true ω))
        mX hmX μ := by rfl

/-- Marginal projection of `IsJointlyUnconfounded` onto the post-treatment variables
$(P_0, P_1)$. -/
theorem IsJointlyUnconfounded.isUnconfounded_postTreatment {Ω α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {A : Ω → Bool} {P : Bool → Ω → α} {Y : Bool → Ω → β}
    {mX mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {hmX : mX ≤ mΩ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hUnc : IsJointlyUnconfounded A P Y mX hmX μ) :
    IsUnconfounded A (P false) (P true) mX hmX μ := by
  have hle : MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ ((P false ω, P true ω), (Y false ω, Y true ω)))
        inferInstance := by
    change MeasurableSpace.comap
        (Prod.fst ∘ fun ω ↦ ((P false ω, P true ω), (Y false ω, Y true ω))) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  exact isUnconfounded_iff.mpr (condIndep_of_condIndep_of_le_right (isUnconfounded_iff.mp hUnc) hle)

/-- Marginal projection of `IsJointlyUnconfounded` onto the potential outcomes $(Y_0, Y_1)$. -/
theorem IsJointlyUnconfounded.isUnconfounded_outcome {Ω α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {A : Ω → Bool} {P : Bool → Ω → α} {Y : Bool → Ω → β}
    {mX mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {hmX : mX ≤ mΩ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hUnc : IsJointlyUnconfounded A P Y mX hmX μ) :
    IsUnconfounded A (Y false) (Y true) mX hmX μ := by
  have hle : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ ((P false ω, P true ω), (Y false ω, Y true ω)))
        inferInstance := by
    change MeasurableSpace.comap
        (Prod.snd ∘ fun ω ↦ ((P false ω, P true ω), (Y false ω, Y true ω))) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  exact isUnconfounded_iff.mpr (condIndep_of_condIndep_of_le_right (isUnconfounded_iff.mp hUnc) hle)

/-- **Principal weak union:** under joint conditional unconfoundedness given $m_X$, treatment $A$
remains conditionally unconfounded with $(Y_0, Y_1)$ given $m_X \vee \sigma(P_0, P_1)$. -/
theorem IsJointlyUnconfounded.isUnconfounded_sup_postTreatment {Ω α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {A : Ω → Bool} {P : Bool → Ω → α} {Y : Bool → Ω → β}
    {mX mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {hmX : mX ≤ mΩ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hA : Measurable A) (hP₀ : Measurable (P false))
    (hP₁ : Measurable (P true)) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hUnc : IsJointlyUnconfounded A P Y mX hmX μ) :
    IsUnconfounded A (Y false) (Y true)
      (mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance)
      (sup_le hmX (hP₀.prodMk hP₁).comap_le) μ := by
  let mA := MeasurableSpace.comap A inferInstance
  let mP := MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance
  let mY := MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance
  let mPY := MeasurableSpace.comap
    (fun ω ↦ ((P false ω, P true ω), (Y false ω, Y true ω))) inferInstance
  have hmA : mA ≤ mΩ := hA.comap_le
  have hmPY : mPY ≤ mΩ := ((hP₀.prodMk hP₁).prodMk (hY₀.prodMk hY₁)).comap_le
  have hsup_eq : (mX ⊔ mPY) ⊔ mX = mPY ⊔ mX := by
    rw [sup_comm (mX ⊔ mPY) mX, ← sup_assoc, sup_idem, sup_comm]
  have hCI_sup : CondIndep mX mA (mX ⊔ mPY) hmX μ := by
    refine CondIndep.symm (TauCeti.Probability.condIndep_of_indicator_condExp_eq
      (sup_le hmX hmPY) hmX hmA fun s hs ↦ ?_)
    rw [hsup_eq]
    exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmPY hmX hmA
      (isUnconfounded_iff.mp hUnc).symm hs
  have hmP_PY : mP ≤ mPY := by
    change MeasurableSpace.comap
        (Prod.fst ∘ fun ω ↦ ((P false ω, P true ω), (Y false ω, Y true ω))) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hmY_PY : mY ≤ mPY := by
    change MeasurableSpace.comap
        (Prod.snd ∘ fun ω ↦ ((P false ω, P true ω), (Y false ω, Y true ω))) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hCI_wu := TauCeti.Probability.condIndep_of_condIndep_of_le_of_le
    hmA hmX (sup_le hmX hmPY) hCI_sup le_sup_left (sup_le_sup_left hmP_PY mX)
  exact isUnconfounded_iff.mpr
    (condIndep_of_condIndep_of_le_right hCI_wu (hmY_PY.trans le_sup_right))

private theorem condExp_indicator_smul_potential_ae_eq {Ω E : Type*} {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hmG : mG ≤ mΩ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → Bool} {Y : Bool → Ω → E} (b : Bool) (hA : Measurable A)
    (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hYb_int : Integrable (Y b) μ) (hUnc : IsUnconfounded A (Y false) (Y true) mG hmG μ) :
    μ[fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω • Y b ω | mG] =ᵐ[μ]
      fun ω ↦ μ[{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) | mG] ω • μ[Y b | mG] ω := by
  let mY := MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance
  have hmY : mY ≤ mΩ := (hY₀_meas.prodMk hY₁_meas).comap_le
  let indb : Ω → ℝ := {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  have hindb_int : Integrable indb μ :=
    (integrable_const 1).indicator (hA (measurableSet_singleton b))
  have hindb_bd : ∀ᵐ ω ∂μ, ‖indb ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hprod_int : Integrable (indb • Y b) μ :=
    hYb_int.bdd_smul 1 hindb_int.aestronglyMeasurable hindb_bd
  have hYb_mY : Measurable[mY] (Y b) := by
    cases b
    · exact measurable_fst.comp (comap_measurable (fun ω ↦ (Y false ω, Y true ω)))
    · exact measurable_snd.comp (comap_measurable (fun ω ↦ (Y false ω, Y true ω)))
  have hYb_aesm : AEStronglyMeasurable[mY ⊔ mG] (Y b) μ :=
    ((hYb_mY.mono (le_sup_left : mY ≤ mY ⊔ mG) le_rfl).stronglyMeasurable).aestronglyMeasurable
  have hproj := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmY hmG hA.comap_le
    (isUnconfounded_iff.mp hUnc).symm ⟨{b}, measurableSet_singleton b, rfl⟩
  have hmid : μ[indb • Y b | mY ⊔ mG] =ᵐ[μ] μ[indb | mG] • Y b :=
    (condExp_smul_of_aestronglyMeasurable_right hindb_int hprod_int hYb_aesm).trans
      (EventuallyEq.smul hproj EventuallyEq.rfl)
  have heYb_int : Integrable (μ[indb | mG] • Y b) μ :=
    hYb_int.bdd_smul 1 (stronglyMeasurable_condExp.mono hmG).aestronglyMeasurable
      (ae_bdd_norm_condExp_of_ae_bdd_norm (m := mG) hindb_bd)
  have hleft := condExp_smul_of_aestronglyMeasurable_left
    (stronglyMeasurable_condExp (μ := μ) (m := mG) (f := indb)).aestronglyMeasurable
    heYb_int hYb_int
  exact (condExp_condExp_of_le le_sup_right (sup_le hmY hmG)).symm.trans
    ((condExp_congr_ae hmid).trans hleft)

/-- **Within-stratum & within-covariate-cell observed-arm identification.** On any
$m_X$-measurable cell $B$ intersected with a principal stratum $E_S$ on which the conditional
propensity $\mathbb{E}_\mu[\mathbf{1}_{\{A = b\}} \mid m_X]$ is $\mu$-a.e. constant, joint
conditional unconfoundedness identifies the within-cell observed-arm outcome mean with the
unconditioned within-cell potential outcome mean. -/
theorem setAverage_realizedOutcome_inter_stratum_eq {Ω α β E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {A : Ω → Bool}
    {P : Bool → Ω → α} {Y : Bool → Ω → E} {g : α → α → β} {S : Set β} {B : Set Ω} {b : Bool}
    {p : ℝ} {mX : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {hmX : mX ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] (hA : Measurable A)
    (hP₀ : Measurable (P false)) (hP₁ : Measurable (P true)) (hY₀_meas : Measurable (Y false))
    (hY₁_meas : Measurable (Y true)) (hYb_int : Integrable (Y b) μ)
    (hUnc : IsJointlyUnconfounded A P Y mX hmX μ) (hB : MeasurableSet[mX] B)
    (hES : MeasurableSet[mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance]
      (principalStratumBySet g P S))
    (hp : ∀ᵐ ω ∂(μ.restrict (B ∩ principalStratumBySet g P S)),
      μ[{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) | mX] ω = p)
    (hcell : μ (B ∩ principalStratumBySet g P S ∩ {ω | A ω = b}) ≠ 0) :
    ⨍ ω in B ∩ principalStratumBySet g P S ∩ {ω | A ω = b}, realizedOutcome A Y ω ∂μ =
      ⨍ ω in B ∩ principalStratumBySet g P S, Y b ω ∂μ := by
  have hmG : mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance ≤ mΩ :=
    sup_le hmX (hP₀.prodMk hP₁).comap_le
  set C := B ∩ principalStratumBySet g P S
  have hBmG : MeasurableSet[mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω))
      inferInstance] B :=
    (le_sup_left : mX ≤ mX ⊔ _) B hB
  have hCmG : MeasurableSet[mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω))
      inferInstance] C := hBmG.inter hES
  have hC : MeasurableSet C := hmG C hCmG
  have hAb : MeasurableSet {ω | A ω = b} := hA (measurableSet_singleton b)
  let indb : Ω → ℝ := {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  have hindb_int : Integrable indb μ := (integrable_const 1).indicator hAb
  have hprop_eq :
      μ[indb | mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance] =ᵐ[μ]
        μ[indb | mX] := by
    have hproj := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      (hP₀.prodMk hP₁).comap_le hmX hA.comap_le
      (isUnconfounded_iff.mp hUnc.isUnconfounded_postTreatment).symm
      ⟨{b}, measurableSet_singleton b, rfl⟩
    rw [sup_comm] at hproj
    exact hproj
  have hp_ae : ∀ᵐ ω ∂μ, ω ∈ C →
      μ[indb | mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance] ω = p := by
    rw [← ae_restrict_iff' hC]
    filter_upwards [ae_restrict_of_ae hprop_eq, hp] with ω h₁ h₂
    exact h₁.trans h₂
  have hmeas_cell : μ.real (C ∩ {ω | A ω = b}) = p * μ.real C := by
    have h1 : ∫ ω in C, indb ω ∂μ = μ.real (C ∩ {ω | A ω = b}) := by
      change ∫ ω in C, {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = _
      rw [setIntegral_indicator hAb, Set.inter_comm, setIntegral_const, smul_eq_mul, mul_one]
    have h2 : ∫ ω in C, indb ω ∂μ = p * μ.real C := by
      rw [← setIntegral_condExp hmG hindb_int hCmG,
        setIntegral_congr_ae hC hp_ae, setIntegral_const, smul_eq_mul, mul_comm]
    exact h1.symm.trans h2
  have hreal_cell_ne : μ.real (C ∩ {ω | A ω = b}) ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hcell (measure_ne_top μ _)).ne'
  have hp_ne : p ≠ 0 := fun hp0 ↦ by
    rw [hp0, zero_mul] at hmeas_cell
    exact hreal_cell_ne hmeas_cell
  have hUnc_sup := hUnc.isUnconfounded_sup_postTreatment hA hP₀ hP₁ hY₀_meas hY₁_meas
  have hce_smul :=
    condExp_indicator_smul_potential_ae_eq hmG b hA hY₀_meas hY₁_meas hYb_int hUnc_sup
  have hindb_bd : ∀ᵐ ω ∂μ, ‖indb ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hprod_int : Integrable (fun ω ↦ indb ω • Y b ω) μ :=
    hYb_int.bdd_smul 1 hindb_int.aestronglyMeasurable hindb_bd
  have hint_cell : ∫ ω in C ∩ {ω | A ω = b}, Y b ω ∂μ = p • ∫ ω in C, Y b ω ∂μ := by
    have h1 : ∫ ω in C, indb ω • Y b ω ∂μ = ∫ ω in C ∩ {ω | A ω = b}, Y b ω ∂μ := by
      have hind_eq : (fun ω ↦ indb ω • Y b ω) = {ω' | A ω' = b}.indicator (Y b) := by
        ext ω; simp only [indb, Set.indicator_apply]; split_ifs <;> simp
      change ∫ ω in C, (fun ω' ↦ indb ω' • Y b ω') ω ∂μ = _
      rw [hind_eq, setIntegral_indicator hAb, Set.inter_comm]
    have h2 : ∫ ω in C, indb ω • Y b ω ∂μ =
        p • ∫ ω in C, μ[Y b |
          mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance] ω ∂μ := by
      have hae : ∀ᵐ ω ∂μ, ω ∈ C →
          μ[fun ω' ↦ indb ω' • Y b ω' |
            mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance] ω =
          p • μ[Y b |
            mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance] ω := by
        filter_upwards [hce_smul, hp_ae] with ω h₁ h₂ hCω
        exact h₁.trans (by rw [h₂ hCω])
      rw [← setIntegral_condExp hmG hprod_int hCmG, setIntegral_congr_ae hC hae, integral_smul]
    have h3 : p • ∫ ω in C,
          μ[Y b | mX ⊔ MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance] ω ∂μ =
        p • ∫ ω in C, Y b ω ∂μ := by
      rw [setIntegral_condExp hmG hYb_int hCmG]
    exact h1.symm.trans (h2.trans h3)
  have hcongr : ⨍ ω in C ∩ {ω | A ω = b}, realizedOutcome A Y ω ∂μ =
      ⨍ ω in C ∩ {ω | A ω = b}, Y b ω ∂μ := by
    refine setAverage_congr_fun (hC.inter hAb) (Eventually.of_forall fun ω hω ↦ ?_)
    rw [realizedOutcome_apply, hω.2]
  rw [hcongr, setAverage_eq, setAverage_eq, hmeas_cell, hint_cell, mul_comm p, mul_inv,
    mul_smul, inv_smul_smul₀ hp_ne]

/-- **Within-stratum covariate-fiber identification.** When $m_X = \sigma(X)$ is generated by a
covariate $X : \Omega \to \iota$, any fiber $\{X = x\}$ automatically carries constant propensity
given $m_X$, so joint conditional unconfoundedness identifies the within-stratum fiber
observed-arm outcome mean without an explicit propensity-constancy hypothesis. -/
theorem setAverage_realizedOutcome_inter_stratum_fiber_eq {Ω α β ι E : Type*} [MeasurableSpace α]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → Bool} {P : Bool → Ω → α} {Y : Bool → Ω → E}
    {X : Ω → ι} {g : α → α → β} {S : Set β} {b : Bool} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hA : Measurable A)
    (hP₀ : Measurable (P false)) (hP₁ : Measurable (P true)) (hY₀_meas : Measurable (Y false))
    (hY₁_meas : Measurable (Y true)) (hX : Measurable X) (hYb_int : Integrable (Y b) μ)
    (hUnc : IsJointlyUnconfounded A P Y (MeasurableSpace.comap X inferInstance) hX.comap_le μ)
    (hES : MeasurableSet[MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance]
      (principalStratumBySet g P S))
    (x : ι) (hcell : μ ({ω | X ω = x} ∩ principalStratumBySet g P S ∩ {ω | A ω = b}) ≠ 0) :
    ⨍ ω in {ω | X ω = x} ∩ principalStratumBySet g P S ∩ {ω | A ω = b},
        realizedOutcome A Y ω ∂μ =
      ⨍ ω in {ω | X ω = x} ∩ principalStratumBySet g P S, Y b ω ∂μ := by
  let indb : Ω → ℝ := {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  have hce_meas : Measurable[MeasurableSpace.comap X inferInstance]
      (μ[indb | MeasurableSpace.comap X inferInstance]) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨f, _, hf⟩ := hce_meas.exists_eq_measurable_comp
  have hB : MeasurableSet[MeasurableSpace.comap X inferInstance] {ω | X ω = x} :=
    ⟨{x}, measurableSet_singleton x, rfl⟩
  have hp : ∀ᵐ ω ∂(μ.restrict ({ω | X ω = x} ∩ principalStratumBySet g P S)),
      μ[indb | MeasurableSpace.comap X inferInstance] ω = f x := by
    have hCm : MeasurableSet ({ω | X ω = x} ∩ principalStratumBySet g P S) :=
      (hX (measurableSet_singleton x)).inter
        ((sup_le hX.comap_le (hP₀.prodMk hP₁).comap_le) _ hES)
    filter_upwards [ae_restrict_mem hCm] with ω hω
    have hx : X ω = x := hω.1
    rw [hf, Function.comp_apply, hx]
  exact setAverage_realizedOutcome_inter_stratum_eq hA hP₀ hP₁ hY₀_meas hY₁_meas hYb_int hUnc
    hB hES hp hcell

/-- **Finite-covariate standardization identification of principal causal effects.** When
$X : \Omega \to \iota$ takes finitely many values and generates $m_X = \sigma(X)$, joint
conditional unconfoundedness and within-stratum positivity identify `principalCausalEffectBy`
as the probability-weighted mixture of within-stratum covariate-cell observed-arm contrasts. -/
theorem principalCausalEffectBy_eq_sum_covariate_cells {Ω α β ι E : Type*} [MeasurableSpace α]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → Bool} {P : Bool → Ω → α} {Y : Bool → Ω → E}
    {X : Ω → ι} {g : α → α → β} {S : Set β} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hA : Measurable A) (hP₀ : Measurable (P false))
    (hP₁ : Measurable (P true)) (hY₀_meas : Measurable (Y false))
    (hY₁_meas : Measurable (Y true)) (hX : Measurable X)
    (hY₀_int : Integrable (Y false) μ) (hY₁_int : Integrable (Y true) μ)
    (hUnc : IsJointlyUnconfounded A P Y (MeasurableSpace.comap X inferInstance) hX.comap_le μ)
    (hES : MeasurableSet[MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance]
      (principalStratumBySet g P S))
    (hpos : ∀ x : ι, μ (principalStratumBySet g P S ∩ {ω | X ω = x}) ≠ 0 →
      μ (principalStratumBySet g P S ∩ {ω | X ω = x} ∩ {ω | A ω = true}) ≠ 0 ∧
        μ (principalStratumBySet g P S ∩ {ω | X ω = x} ∩ {ω | A ω = false}) ≠ 0) :
    principalCausalEffectBy g Y P S μ =
      ∑ x : ι,
        ((μ.real (principalStratumBySet g P S ∩ {ω | X ω = x})) /
          (μ.real (principalStratumBySet g P S))) •
          ((⨍ ω in principalStratumBySet g P S ∩ {ω | X ω = x} ∩ {ω | A ω = true},
              realizedOutcome A Y ω ∂μ) -
            (⨍ ω in principalStratumBySet g P S ∩ {ω | X ω = x} ∩ {ω | A ω = false},
              realizedOutcome A Y ω ∂μ)) := by
  set E_S := principalStratumBySet g P S
  have hES_amb : MeasurableSet E_S :=
    (sup_le hX.comap_le (hP₀.prodMk hP₁).comap_le) _ hES
  by_cases hES₀ : μ E_S = 0
  · have hreal₀ : μ.real E_S = 0 := by simp [measureReal_def, hES₀]
    rw [principalCausalEffectBy_def]
    change ⨍ ω in E_S, (Y true ω - Y false ω) ∂μ = _
    rw [setAverage_eq, hreal₀, inv_zero, zero_smul]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hsub₀ : μ (E_S ∩ {ω | X ω = x}) = 0 :=
      measure_mono_null Set.inter_subset_left hES₀
    have hsub_real₀ : μ.real (E_S ∩ {ω | X ω = x}) = 0 := by simp [measureReal_def, hsub₀]
    rw [hsub_real₀, zero_div, zero_smul]
  · have hreal_ne : μ.real E_S ≠ 0 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_pos hES₀ (measure_ne_top μ _)).ne'
    have hpart : E_S = ⋃ x ∈ (Finset.univ : Finset ι), (E_S ∩ {ω | X ω = x}) := by
      ext ω; simp
    have hdisj : Set.Pairwise (↑(Finset.univ : Finset ι))
        (Disjoint on fun x ↦ E_S ∩ {ω | X ω = x}) := by
      intro x _ y _ hxy
      change Disjoint (E_S ∩ {ω | X ω = x}) (E_S ∩ {ω | X ω = y})
      rw [Set.disjoint_left]
      intro ω hωx hωy
      exact hxy (hωx.2.symm.trans hωy.2)
    have hmeas_cell : ∀ x ∈ (Finset.univ : Finset ι),
        MeasurableSet (E_S ∩ {ω | X ω = x}) := fun x _ ↦
      hES_amb.inter (hX (measurableSet_singleton x))
    have hΔ_int : Integrable (fun ω ↦ Y true ω - Y false ω) μ := hY₁_int.sub hY₀_int
    have hint_decomp : ∫ ω in E_S, (Y true ω - Y false ω) ∂μ =
        ∑ x : ι, μ.real (E_S ∩ {ω | X ω = x}) •
          (⨍ ω in E_S ∩ {ω | X ω = x}, (Y true ω - Y false ω) ∂μ) := by
      nth_rw 1 [hpart]
      rw [integral_biUnion_finset Finset.univ hmeas_cell hdisj (fun _ _ ↦ hΔ_int.integrableOn)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [measure_smul_setAverage _ (measure_ne_top μ _)]
    rw [principalCausalEffectBy_def]
    change ⨍ ω in E_S, (Y true ω - Y false ω) ∂μ = _
    rw [setAverage_eq, hint_decomp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx₀ : μ (E_S ∩ {ω | X ω = x}) = 0
    · have hx_real₀ : μ.real (E_S ∩ {ω | X ω = x}) = 0 := by simp [measureReal_def, hx₀]
      rw [hx_real₀, zero_smul, smul_zero, zero_div, zero_smul]
    · obtain ⟨hpos_true, hpos_false⟩ := hpos x hx₀
      have hcomm : E_S ∩ {ω | X ω = x} = {ω | X ω = x} ∩ E_S := Set.inter_comm _ _
      have hid_true :
          ⨍ ω in E_S ∩ {ω | X ω = x} ∩ {ω | A ω = true}, realizedOutcome A Y ω ∂μ =
            ⨍ ω in E_S ∩ {ω | X ω = x}, Y true ω ∂μ := by
        have hpos_true' :
            μ ({ω | X ω = x} ∩ E_S ∩ {ω | A ω = true}) ≠ 0 := by
          simpa only [hcomm] using hpos_true
        simpa only [hcomm] using
          setAverage_realizedOutcome_inter_stratum_fiber_eq hA hP₀ hP₁ hY₀_meas hY₁_meas hX
            hY₁_int hUnc hES x hpos_true'
      have hid_false :
          ⨍ ω in E_S ∩ {ω | X ω = x} ∩ {ω | A ω = false}, realizedOutcome A Y ω ∂μ =
            ⨍ ω in E_S ∩ {ω | X ω = x}, Y false ω ∂μ := by
        have hpos_false' :
            μ ({ω | X ω = x} ∩ E_S ∩ {ω | A ω = false}) ≠ 0 := by
          simpa only [hcomm] using hpos_false
        simpa only [hcomm] using
          setAverage_realizedOutcome_inter_stratum_fiber_eq hA hP₀ hP₁ hY₀_meas hY₁_meas hX
            hY₀_int hUnc hES x hpos_false'
      have hlin : ⨍ ω in E_S ∩ {ω | X ω = x}, (Y true ω - Y false ω) ∂μ =
          (⨍ ω in E_S ∩ {ω | X ω = x}, Y true ω ∂μ) -
            (⨍ ω in E_S ∩ {ω | X ω = x}, Y false ω ∂μ) :=
        setAverage_fun_sub hY₁_int.integrableOn hY₀_int.integrableOn
      rw [hid_true, hid_false, ← hlin, div_eq_inv_mul, mul_smul]

/-- **Unconditional randomized identification of principal causal effects.** When treatment $A$
is jointly independent of $\bigl((P_0, P_1), (Y_0, Y_1)\bigr)$ (`IsJointlyUnconfounded` with
trivial conditioning $\sigma$-algebra `⊥`), `principalCausalEffectBy` equals the within-stratum
observed-arm contrast whenever both within-stratum treatment arms have nonzero measure. -/
theorem principalCausalEffectBy_eq_setAverage_sub_of_isJointlyUnconfounded_bot {Ω α β E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → Bool} {P : Bool → Ω → α} {Y : Bool → Ω → E} {g : α → α → β} {S : Set β}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hA : Measurable A) (hP₀ : Measurable (P false)) (hP₁ : Measurable (P true))
    (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) μ) (hY₁_int : Integrable (Y true) μ)
    (hUnc : IsJointlyUnconfounded A P Y ⊥ bot_le μ)
    (hES : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance]
      (principalStratumBySet g P S))
    (hpos_true : μ (principalStratumBySet g P S ∩ {ω | A ω = true}) ≠ 0)
    (hpos_false : μ (principalStratumBySet g P S ∩ {ω | A ω = false}) ≠ 0) :
    principalCausalEffectBy g Y P S μ =
      (⨍ ω in principalStratumBySet g P S ∩ {ω | A ω = true}, realizedOutcome A Y ω ∂μ) -
        (⨍ ω in principalStratumBySet g P S ∩ {ω | A ω = false}, realizedOutcome A Y ω ∂μ) := by
  let X : Ω → Unit := fun _ ↦ ()
  have hX_meas : Measurable X := measurable_const
  have hcomap_X : MeasurableSpace.comap X inferInstance = (⊥ : MeasurableSpace Ω) := by
    ext s
    simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff, X]
    constructor
    · rintro ⟨t, _, rfl⟩
      rcases Set.eq_empty_or_nonempty t with rfl | ⟨⟨⟩, hmem⟩
      · exact Or.inl rfl
      · right; ext ω; simp [hmem]
    · rintro (rfl | rfl)
      · exact ⟨∅, MeasurableSet.empty, rfl⟩
      · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩
  have hUnc' : IsJointlyUnconfounded A P Y (MeasurableSpace.comap X inferInstance)
      hX_meas.comap_le μ := by
    simpa only [hcomap_X] using hUnc
  have hES' : MeasurableSet[MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap (fun ω ↦ (P false ω, P true ω)) inferInstance]
      (principalStratumBySet g P S) :=
    (le_sup_right : _ ≤ MeasurableSpace.comap X inferInstance ⊔ _) _ hES
  have huniv_x : ∀ x : Unit, {ω : Ω | X ω = x} = Set.univ := fun ⟨⟩ ↦ by ext ω; simp [X]
  have h := principalCausalEffectBy_eq_sum_covariate_cells hA hP₀ hP₁ hY₀_meas hY₁_meas
    hX_meas hY₀_int hY₁_int hUnc' hES' (fun x _ ↦ by
      rw [huniv_x x, Set.inter_univ]
      exact ⟨hpos_true, hpos_false⟩)
  rw [Fintype.univ_punit, Finset.sum_singleton, huniv_x (), Set.inter_univ] at h
  have hreal_ne : μ.real (principalStratumBySet g P S) ≠ 0 := by
    have hES_ne : μ (principalStratumBySet g P S) ≠ 0 := fun h0 ↦
      hpos_true (measure_mono_null Set.inter_subset_left h0)
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hES_ne (measure_ne_top μ _)).ne'
  rwa [div_self hreal_ne, one_smul] at h

end JointUnconfoundedness

section Witness

private noncomputable def psWitnessMeasure : Measure (Bool × Fin 3) :=
  (6 : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasurePsWitness : IsProbabilityMeasure psWitnessMeasure := by
  constructor
  have huniv : (Set.univ : Set (Bool × Fin 3)).encard = 6 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    rfl
  rw [psWitnessMeasure, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem psWitnessMeasure_singleton (ω : Bool × Fin 3) :
    psWitnessMeasure {ω} = (6 : ℝ≥0∞)⁻¹ := by
  rw [psWitnessMeasure, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

private theorem integral_psWitnessMeasure (f : Bool × Fin 3 → ℝ) :
    ∫ ω, f ω ∂psWitnessMeasure =
      (f (false, 0) + f (false, 1) + f (false, 2) +
        f (true, 0) + f (true, 1) + f (true, 2)) / 6 := by
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_three, measureReal_def, psWitnessMeasure_singleton,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private theorem measurableSet_psWitness (s : Set (Bool × Fin 3)) : MeasurableSet s :=
  Set.Finite.measurableSet s.toFinite

private theorem measureReal_psWitnessMeasure_eq_sum (s : Set (Bool × Fin 3)) :
    psWitnessMeasure.real s =
      ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂psWitnessMeasure :=
  (integral_indicator_one (measurableSet_psWitness s)).symm

private def psWitnessP (b : Bool) (ω : Bool × Fin 3) : ℝ :=
  if b then (if ω.2 = 0 then 0 else 1) else 0

private def psWitnessY (b : Bool) (ω : Bool × Fin 3) : ℝ :=
  if b then (if ω.2 = 0 then 1 else if ω.2 = 1 then 3 else 6) else 0

private def psWitnessX (ω : Bool × Fin 3) : Bool :=
  decide (ω.2 = 2)

/-- **Concrete non-vacuous witness for principal stratification identification.** On the six-atom
probability space `Bool × Fin 3` with covariate $X(a, k) = \mathbf{1}_{\{k = 2\}}$, treatment
$A(a, k) = a$ satisfies joint conditional unconfoundedness given $\sigma(X)$, both the dissociative
and positive associative strata have strictly positive probability, finite-covariate
standardization recovers the positive-associative principal causal effect ($9/2$), and the two
stratum principal causal effects are strictly distinct ($1 \ne 9/2$). -/
theorem exists_principalStratification_identification_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (A : Ω → Bool) (P : Bool → Ω → ℝ)
      (Y : Bool → Ω → ℝ) (X : Ω → Bool) (hX : Measurable X),
      Measurable A ∧ Measurable (P false) ∧ Measurable (P true) ∧
      Measurable (Y false) ∧ Measurable (Y true) ∧
      IsJointlyUnconfounded A P Y (MeasurableSpace.comap X inferInstance) hX.comap_le μ ∧
      μ (dissociativeStratumBySet (fun p₀ p₁ ↦ p₁ - p₀) P) ≠ 0 ∧
      μ (posAssociativeStratumBySet (fun p₀ p₁ ↦ p₁ - p₀) P) ≠ 0 ∧
      (∀ x : Bool,
        μ (posAssociativeStratumBySet (fun p₀ p₁ ↦ p₁ - p₀) P ∩ {ω | X ω = x}) ≠ 0 →
        μ (posAssociativeStratumBySet (fun p₀ p₁ ↦ p₁ - p₀) P ∩ {ω | X ω = x} ∩
            {ω | A ω = true}) ≠ 0 ∧
          μ (posAssociativeStratumBySet (fun p₀ p₁ ↦ p₁ - p₀) P ∩ {ω | X ω = x} ∩
            {ω | A ω = false}) ≠ 0) ∧
      principalCausalEffectBy (fun p₀ p₁ ↦ p₁ - p₀) Y P (Ioi 0) μ =
        ∑ x : Bool,
          ((μ.real (posAssociativeStratumBySet (fun p₀ p₁ ↦ p₁ - p₀) P ∩ {ω | X ω = x})) /
            (μ.real (posAssociativeStratumBySet (fun p₀ p₁ ↦ p₁ - p₀) P))) •
            ((⨍ ω in posAssociativeStratumBySet (fun p₀ p₁ ↦ p₁ - p₀) P ∩ {ω | X ω = x} ∩
                {ω | A ω = true}, realizedOutcome A Y ω ∂μ) -
              (⨍ ω in posAssociativeStratumBySet (fun p₀ p₁ ↦ p₁ - p₀) P ∩ {ω | X ω = x} ∩
                {ω | A ω = false}, realizedOutcome A Y ω ∂μ)) ∧
      principalCausalEffectBy (fun p₀ p₁ ↦ p₁ - p₀) Y P {0} μ ≠
        principalCausalEffectBy (fun p₀ p₁ ↦ p₁ - p₀) Y P (Ioi 0) μ := by
  have : DiscreteMeasurableSpace (Fin 3) := inferInstance
  have : StandardBorelSpace (Fin 3) := inferInstance
  have hΩ_sb : StandardBorelSpace (Bool × Fin 3) := inferInstance
  let g : ℝ → ℝ → ℝ := fun p₀ p₁ ↦ p₁ - p₀
  have hX_meas : Measurable psWitnessX := fun _ _ ↦ measurableSet_psWitness _
  have hP₀_meas : Measurable (psWitnessP false) := fun _ _ ↦ measurableSet_psWitness _
  have hP₁_meas : Measurable (psWitnessP true) := fun _ _ ↦ measurableSet_psWitness _
  have hY₀_meas : Measurable (psWitnessY false) := fun _ _ ↦ measurableSet_psWitness _
  have hY₁_meas : Measurable (psWitnessY true) := fun _ _ ↦ measurableSet_psWitness _
  have hSnd_meas : Measurable (Prod.snd : Bool × Fin 3 → Fin 3) := measurable_snd
  have hX_le_snd : MeasurableSpace.comap psWitnessX inferInstance ≤
      MeasurableSpace.comap (Prod.snd : Bool × Fin 3 → Fin 3) inferInstance := by
    have hfac : psWitnessX = (fun k : Fin 3 ↦ decide (k = 2)) ∘ Prod.snd := rfl
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hPY_le_snd :
      MeasurableSpace.comap (fun ω : Bool × Fin 3 ↦
          ((psWitnessP false ω, psWitnessP true ω), (psWitnessY false ω, psWitnessY true ω)))
        inferInstance ≤
      MeasurableSpace.comap (Prod.snd : Bool × Fin 3 → Fin 3) inferInstance := by
    let φ : Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) := fun k ↦
      ((psWitnessP false (false, k), psWitnessP true (false, k)),
       (psWitnessY false (false, k), psWitnessY true (false, k)))
    have hfac : (fun ω : Bool × Fin 3 ↦
        ((psWitnessP false ω, psWitnessP true ω), (psWitnessY false ω, psWitnessY true ω))) =
        φ ∘ Prod.snd := by
      ext ⟨a, k⟩ <;> fin_cases k <;> simp [φ, psWitnessP, psWitnessY]
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hCI_bot : CondIndep (⊥ : MeasurableSpace (Bool × Fin 3))
      (MeasurableSpace.comap Prod.fst inferInstance)
      (MeasurableSpace.comap (Prod.snd : Bool × Fin 3 → Fin 3) inferInstance)
      bot_le psWitnessMeasure := by
    refine CondIndep.symm (TauCeti.Probability.condIndep_of_indicator_condExp_eq
      hSnd_meas.comap_le bot_le measurable_fst.comap_le fun s hs ↦ ?_)
    rw [sup_bot_eq, condExp_bot]
    have hs_int : Integrable (s.indicator fun _ : Bool × Fin 3 ↦ (1 : ℝ)) psWitnessMeasure :=
      (integrable_const 1).indicator (measurable_fst.comap_le s hs)
    refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
      hSnd_meas hs_int (integrable_const _)
      stronglyMeasurable_const.aestronglyMeasurable fun k ↦ ?_).symm
    have hmk : MeasurableSet ((Prod.snd : Bool × Fin 3 → Fin 3) ⁻¹' {k}) :=
      measurableSet_psWitness _
    rw [← integral_indicator hmk, ← integral_indicator hmk, integral_psWitnessMeasure,
      integral_psWitnessMeasure, integral_psWitnessMeasure]
    rcases hs with ⟨t, _, rfl⟩
    by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
    · fin_cases k <;> simp [ht, hf] <;> ring
    · fin_cases k <;> simp [ht, hf] <;> ring
    · fin_cases k <;> simp [ht, hf] <;> ring
    · fin_cases k <;> simp [ht, hf]
  have hUnc : IsJointlyUnconfounded Prod.fst psWitnessP psWitnessY
      (MeasurableSpace.comap psWitnessX inferInstance)
      hX_meas.comap_le psWitnessMeasure := by
    have hwu := TauCeti.Probability.condIndep_of_condIndep_of_le_of_le
      measurable_fst.comap_le bot_le hSnd_meas.comap_le hCI_bot bot_le hX_le_snd
    exact isJointlyUnconfounded_iff.mpr (condIndep_of_condIndep_of_le_right hwu hPY_le_snd)
  have hdis_real : psWitnessMeasure.real (dissociativeStratumBySet g psWitnessP) = 1 / 3 := by
    rw [measureReal_psWitnessMeasure_eq_sum, integral_psWitnessMeasure]
    dsimp only [g]
    simp [psWitnessP]
    norm_num
  have hpos_real : psWitnessMeasure.real (posAssociativeStratumBySet g psWitnessP) = 2 / 3 := by
    rw [measureReal_psWitnessMeasure_eq_sum, integral_psWitnessMeasure]
    dsimp only [g]
    simp [psWitnessP]
    norm_num
  have hdis_ne : psWitnessMeasure (dissociativeStratumBySet g psWitnessP) ≠ 0 := fun h0 ↦ by
    have h1 : psWitnessMeasure.real (dissociativeStratumBySet g psWitnessP) = 0 := by
      simp [measureReal_def, h0]
    rw [hdis_real] at h1
    norm_num at h1
  have hpos_ne : psWitnessMeasure (posAssociativeStratumBySet g psWitnessP) ≠ 0 := fun h0 ↦ by
    have h1 : psWitnessMeasure.real (posAssociativeStratumBySet g psWitnessP) = 0 := by
      simp [measureReal_def, h0]
    rw [hpos_real] at h1
    norm_num at h1
  have hcell_ne (x : Bool) (b : Bool) :
      psWitnessMeasure (posAssociativeStratumBySet g psWitnessP ∩ {ω | psWitnessX ω = x} ∩
        {ω | Prod.fst ω = b}) ≠ 0 := by
    intro h0
    have hreal0 :
        psWitnessMeasure.real (posAssociativeStratumBySet g psWitnessP ∩ {ω | psWitnessX ω = x} ∩
          {ω | Prod.fst ω = b}) = 0 := by
      simp [measureReal_def, h0]
    rw [measureReal_psWitnessMeasure_eq_sum, integral_psWitnessMeasure] at hreal0
    dsimp only [g] at hreal0
    cases x <;> cases b <;> simp [psWitnessP, psWitnessX] at hreal0
  have hP₀_comap : Measurable[MeasurableSpace.comap
      (fun ω ↦ (psWitnessP false ω, psWitnessP true ω)) inferInstance] (psWitnessP false) :=
    measurable_fst.comp (comap_measurable (fun ω ↦ (psWitnessP false ω, psWitnessP true ω)))
  have hP₁_comap : Measurable[MeasurableSpace.comap
      (fun ω ↦ (psWitnessP false ω, psWitnessP true ω)) inferInstance] (psWitnessP true) :=
    measurable_snd.comp (comap_measurable (fun ω ↦ (psWitnessP false ω, psWitnessP true ω)))
  have hES_meas : MeasurableSet[MeasurableSpace.comap psWitnessX inferInstance ⊔
      MeasurableSpace.comap (fun ω ↦ (psWitnessP false ω, psWitnessP true ω)) inferInstance]
      (principalStratumBySet g psWitnessP (Ioi 0)) :=
    .principalStratumBySet (measurable_snd.sub measurable_fst)
      (hP₀_comap.mono le_sup_right le_rfl) (hP₁_comap.mono le_sup_right le_rfl) measurableSet_Ioi
  have hY₀_int : Integrable (psWitnessY false) psWitnessMeasure := Integrable.of_finite
  have hY₁_int : Integrable (psWitnessY true) psWitnessMeasure := Integrable.of_finite
  have hstd := principalCausalEffectBy_eq_sum_covariate_cells
    (g := g) (S := Ioi 0) measurable_fst hP₀_meas hP₁_meas hY₀_meas hY₁_meas hX_meas
    hY₀_int hY₁_int hUnc hES_meas
    (fun x _ ↦ ⟨hcell_ne x true, hcell_ne x false⟩)
  have hpce_zero : principalCausalEffectBy g psWitnessY psWitnessP {0} psWitnessMeasure = 1 := by
    rw [principalCausalEffectBy_def, ← dissociativeStratumBySet_eq_principalStratumBySet,
      setAverage_eq, hdis_real, ← integral_indicator (measurableSet_psWitness _),
      integral_psWitnessMeasure]
    dsimp only [g]
    simp [psWitnessP, psWitnessY]
    norm_num
  have hpce_pos :
      principalCausalEffectBy g psWitnessY psWitnessP (Ioi 0) psWitnessMeasure = 9 / 2 := by
    rw [principalCausalEffectBy_def, ← posAssociativeStratumBySet_eq_principalStratumBySet,
      setAverage_eq, hpos_real, ← integral_indicator (measurableSet_psWitness _),
      integral_psWitnessMeasure]
    dsimp only [g]
    simp [psWitnessP, psWitnessY]
    norm_num
  refine ⟨Bool × Fin 3, inferInstance, hΩ_sb, inferInstance, psWitnessMeasure,
    inferInstance, Prod.fst, psWitnessP, psWitnessY, psWitnessX, hX_meas, measurable_fst,
    hP₀_meas, hP₁_meas, hY₀_meas, hY₁_meas, hUnc, hdis_ne, hpos_ne,
    fun x _ ↦ ⟨hcell_ne x true, hcell_ne x false⟩, hstd, ?_⟩
  rw [hpce_zero, hpce_pos]
  norm_num

end Witness

end

end ProbabilityTheory
