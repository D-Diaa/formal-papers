module

public import PaperLib.Statistics.Bayesian.CredibleConfidence
public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Relative Belief Ratio, Evidence Regions, Savage--Dickey, and Invariance

Develops the Bayesian relative belief framework on measurable spaces under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): conditional prior predictive kernels
(`condPriorPredictive`, `posterior_deterministic_comp_map`), relative belief ratios and regions
(`relativeBeliefRatio`, `plausibleRegion`, `implausibleRegion`, `neutralRegion`,
`indifferentDataSet`, `IsAbsurd`), Savage--Dickey identities and density specializations,
discrete Bayes factors (`bayesFactorDiscrete`),
and reparameterization invariance under measurable equivalences.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

private lemma setLIntegral_singleton_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (f : α → ℝ≥0∞) (a₀ : α) :
    ∫⁻ a in {a₀}, f a ∂μ = μ {a₀} * f a₀ := by
  rw [setLIntegral_congr_fun (measurableSet_singleton a₀)
    (g := fun _ ↦ f a₀) (fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]),
    setLIntegral_const, mul_comm]

/-! ### Induced marginal model -/

section MarginalModel

variable {Θ 𝒳 Ψ' : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳] [MeasurableSpace Ψ']

/-- Conditional prior predictive kernel $M(\cdot \mid \psi) = \kappa \circ_k \pi_{\mathrm{cond}}$.
-/
@[expose] noncomputable def condPriorPredictive (κ : Kernel Θ 𝒳) (condPrior : Kernel Ψ' Θ) :
    Kernel Ψ' 𝒳 := κ ∘ₖ condPrior

/-- Unfolding equation for `ProbabilityTheory.condPriorPredictive`. -/
theorem condPriorPredictive_def (κ : Kernel Θ 𝒳) (condPrior : Kernel Ψ' Θ) :
    condPriorPredictive κ condPrior = κ ∘ₖ condPrior := rfl

/-- Evaluation of `ProbabilityTheory.condPriorPredictive` on $\psi$ and measurable $A$. -/
@[simp] theorem condPriorPredictive_apply (κ : Kernel Θ 𝒳) (condPrior : Kernel Ψ' Θ) (ψ : Ψ')
    {A : Set 𝒳} (hA : MeasurableSet A) :
    condPriorPredictive κ condPrior ψ A = ∫⁻ θ, κ θ A ∂(condPrior ψ) :=
  Kernel.comp_apply' κ condPrior ψ hA

instance instIsMarkovKernelCondPriorPredictive (κ : Kernel Θ 𝒳) [IsMarkovKernel κ]
    (condPrior : Kernel Ψ' Θ) [IsMarkovKernel condPrior] :
    IsMarkovKernel (condPriorPredictive κ condPrior) := by
  rw [condPriorPredictive_def]; infer_instance

/-- Disintegrating $\pi_0$ along a measurable map $\psi \colon \Theta \to \Psi'$ on a nonempty
standard Borel space $\Theta$ satisfies
$(\mathrm{deterministic}(\psi)^\dagger \pi_0) \circ_m (\pi_0.\mathrm{map}\,\psi) = \pi_0$. -/
theorem posterior_deterministic_comp_map [StandardBorelSpace Θ] [Nonempty Θ]
    (pi0 : Measure Θ) [IsFiniteMeasure pi0] {psi : Θ → Ψ'} (hpsi : Measurable psi) :
    ((Kernel.deterministic psi hpsi)†pi0) ∘ₘ (pi0.map psi) = pi0 := by
  rw [← Measure.deterministic_comp_eq_map hpsi, posterior_comp_self]

/-- Marginalizing `condPriorPredictive κ condPrior` against `pi0.map psi` recovers
`priorPredictive pi0 κ` whenever `condPrior ∘ₘ (pi0.map psi) = pi0`. -/
theorem condPriorPredictive_comp_map (κ : Kernel Θ 𝒳) (pi0 : Measure Θ) {psi : Θ → Ψ'}
    (condPrior : Kernel Ψ' Θ) (hpi : condPrior ∘ₘ (pi0.map psi) = pi0) :
    condPriorPredictive κ condPrior ∘ₘ (pi0.map psi) = priorPredictive pi0 κ := by
  rw [condPriorPredictive_def, ← Measure.comp_assoc, hpi, priorPredictive_eq_comp]

end MarginalModel

/-! ### Relative belief ratio, evidence regions, and absurdity -/

section RelativeBeliefRatio

variable {𝒳 Ψ' : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ψ']

/-- Relative belief ratio
$RB_{\Psi}(\psi \mid x) = \frac{\mathrm{d}\eta_{\Psi}(x)}{\mathrm{d}\pi_{\Psi}}(\psi)$. -/
@[expose] noncomputable def relativeBeliefRatio (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ')
    (x : 𝒳) (ψ : Ψ') : ℝ≥0∞ := (ηΨ x).rnDeriv πΨ ψ

/-- Unfolding equation for `ProbabilityTheory.relativeBeliefRatio`. -/
theorem relativeBeliefRatio_def (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') :
    relativeBeliefRatio πΨ ηΨ = fun x ψ ↦ (ηΨ x).rnDeriv πΨ ψ := rfl

/-- Pointwise evaluation equation for `ProbabilityTheory.relativeBeliefRatio`. -/
@[simp]
theorem relativeBeliefRatio_apply (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) (ψ : Ψ') :
    relativeBeliefRatio πΨ ηΨ x ψ = (ηΨ x).rnDeriv πΨ ψ := rfl

/-- Measurability of $\psi \mapsto RB_{\Psi}(\psi \mid x)$ for each fixed observation $x$. -/
theorem measurable_relativeBeliefRatio_right (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) :
    Measurable fun ψ ↦ relativeBeliefRatio πΨ ηΨ x ψ :=
  Measure.measurable_rnDeriv (ηΨ x) πΨ

/-- For each $x$, `relativeBeliefRatio πΨ ηΨ x` agrees $\pi_{\Psi}$-a.e. with
`ηΨ.rnDeriv (Kernel.const 𝒳 πΨ) x`. -/
theorem relativeBeliefRatio_ae_eq_kernel_rnDeriv
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 Ψ']
    (πΨ : Measure Ψ') [IsFiniteMeasure πΨ] (ηΨ : Kernel 𝒳 Ψ') [IsFiniteKernel ηΨ] (x : 𝒳) :
    relativeBeliefRatio πΨ ηΨ x =ᵐ[πΨ] ηΨ.rnDeriv (Kernel.const 𝒳 πΨ) x := by
  simpa only [relativeBeliefRatio_def, Kernel.const_apply] using
    (Kernel.rnDeriv_eq_rnDeriv_measure (κ := ηΨ) (η := Kernel.const 𝒳 πΨ) (a := x)).symm

/-- Plausible region $Pl_{\Psi}(x) = \{\psi \mid 1 < RB_{\Psi}(\psi \mid x)\}$. -/
@[expose] def plausibleRegion (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) : Set Ψ' :=
  {ψ | 1 < relativeBeliefRatio πΨ ηΨ x ψ}

/-- Unfolding equation for `ProbabilityTheory.plausibleRegion`. -/
theorem plausibleRegion_def (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) :
    plausibleRegion πΨ ηΨ x = {ψ | 1 < relativeBeliefRatio πΨ ηΨ x ψ} := rfl

/-- Membership characterization for `ProbabilityTheory.plausibleRegion`. -/
@[simp]
theorem mem_plausibleRegion_iff {πΨ : Measure Ψ'} {ηΨ : Kernel 𝒳 Ψ'} {x : 𝒳} {ψ : Ψ'} :
    ψ ∈ plausibleRegion πΨ ηΨ x ↔ 1 < relativeBeliefRatio πΨ ηΨ x ψ := Iff.rfl

/-- Implausible region $Im_{\Psi}(x) = \{\psi \mid RB_{\Psi}(\psi \mid x) < 1\}$. -/
@[expose] def implausibleRegion (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) : Set Ψ' :=
  {ψ | relativeBeliefRatio πΨ ηΨ x ψ < 1}

/-- Unfolding equation for `ProbabilityTheory.implausibleRegion`. -/
theorem implausibleRegion_def (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) :
    implausibleRegion πΨ ηΨ x = {ψ | relativeBeliefRatio πΨ ηΨ x ψ < 1} := rfl

/-- Membership characterization for `ProbabilityTheory.implausibleRegion`. -/
@[simp]
theorem mem_implausibleRegion_iff {πΨ : Measure Ψ'} {ηΨ : Kernel 𝒳 Ψ'} {x : 𝒳} {ψ : Ψ'} :
    ψ ∈ implausibleRegion πΨ ηΨ x ↔ relativeBeliefRatio πΨ ηΨ x ψ < 1 := Iff.rfl

/-- Neutral region $A(x) = \{\psi \mid RB_{\Psi}(\psi \mid x) = 1\}$. -/
@[expose] def neutralRegion (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) : Set Ψ' :=
  {ψ | relativeBeliefRatio πΨ ηΨ x ψ = 1}

/-- Unfolding equation for `ProbabilityTheory.neutralRegion`. -/
theorem neutralRegion_def (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) :
    neutralRegion πΨ ηΨ x = {ψ | relativeBeliefRatio πΨ ηΨ x ψ = 1} := rfl

/-- Membership characterization for `ProbabilityTheory.neutralRegion`. -/
@[simp]
theorem mem_neutralRegion_iff {πΨ : Measure Ψ'} {ηΨ : Kernel 𝒳 Ψ'} {x : 𝒳} {ψ : Ψ'} :
    ψ ∈ neutralRegion πΨ ηΨ x ↔ relativeBeliefRatio πΨ ηΨ x ψ = 1 := Iff.rfl

/-- Measurability of `plausibleRegion πΨ ηΨ x`. -/
theorem measurableSet_plausibleRegion (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) :
    MeasurableSet (plausibleRegion πΨ ηΨ x) :=
  (measurable_relativeBeliefRatio_right πΨ ηΨ x) measurableSet_Ioi

/-- Measurability of `implausibleRegion πΨ ηΨ x`. -/
theorem measurableSet_implausibleRegion (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) :
    MeasurableSet (implausibleRegion πΨ ηΨ x) :=
  (measurable_relativeBeliefRatio_right πΨ ηΨ x) measurableSet_Iio

/-- Measurability of `neutralRegion πΨ ηΨ x`. -/
theorem measurableSet_neutralRegion (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) :
    MeasurableSet (neutralRegion πΨ ηΨ x) :=
  (measurable_relativeBeliefRatio_right πΨ ηΨ x) (measurableSet_singleton 1)

/-- Partition identity when `plausibleRegion πΨ ηΨ x = ∅`. -/
theorem neutral_union_implausible_eq_univ_of_plausible_empty {πΨ : Measure Ψ'}
    {ηΨ : Kernel 𝒳 Ψ'} {x : 𝒳} (hempty : plausibleRegion πΨ ηΨ x = ∅) :
    neutralRegion πΨ ηΨ x ∪ implausibleRegion πΨ ηΨ x = Set.univ := by
  ext ψ; simp only [Set.mem_union, mem_neutralRegion_iff, mem_implausibleRegion_iff, Set.mem_univ,
    iff_true]
  refine eq_or_lt_of_le (not_lt.mp fun hgt ↦ ?_)
  have hmem : ψ ∈ plausibleRegion πΨ ηΨ x := mem_plausibleRegion_iff.mpr hgt
  rw [hempty] at hmem; exact hmem

/-- Disjointness of `neutralRegion` and `implausibleRegion`. -/
theorem disjoint_neutral_implausible (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) :
    Disjoint (neutralRegion πΨ ηΨ x) (implausibleRegion πΨ ηΨ x) := by
  rw [Set.disjoint_left]; intro ψ h1 h2
  rw [mem_neutralRegion_iff] at h1; rw [mem_implausibleRegion_iff, h1] at h2; exact lt_irrefl _ h2

/-- Set of observations $F = \{x \mid RB_{\Psi}(\psi \mid x) = 1 \text{ a.e. } \pi_{\Psi}\}$. -/
@[expose] def indifferentDataSet (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') : Set 𝒳 :=
  {x | ∀ᵐ ψ ∂πΨ, relativeBeliefRatio πΨ ηΨ x ψ = 1}

/-- Unfolding equation for `ProbabilityTheory.indifferentDataSet`. -/
theorem indifferentDataSet_def (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') :
    indifferentDataSet πΨ ηΨ = {x | ∀ᵐ ψ ∂πΨ, relativeBeliefRatio πΨ ηΨ x ψ = 1} := rfl

/-- Membership characterization for `ProbabilityTheory.indifferentDataSet`. -/
@[simp]
theorem mem_indifferentDataSet_iff {πΨ : Measure Ψ'} {ηΨ : Kernel 𝒳 Ψ'} {x : 𝒳} :
    x ∈ indifferentDataSet πΨ ηΨ ↔ ∀ᵐ ψ ∂πΨ, relativeBeliefRatio πΨ ηΨ x ψ = 1 := Iff.rfl

end RelativeBeliefRatio

section IsAbsurdDefs

variable {𝒳 Ψ' : Type*} [MeasurableSpace 𝒳]

/-- Region estimator $C \colon \mathcal{X} \to \mathcal{P}(\Psi')$ is **absurd** under $M$ if
$C(x) = \emptyset$ or $C(x) = \Psi'$ with positive $M$-probability. -/
@[expose] def IsAbsurd (M : Measure 𝒳) (C : 𝒳 → Set Ψ') : Prop :=
  0 < M {x | C x = ∅} ∨ 0 < M {x | C x = Set.univ}

/-- Unfolding equation for `ProbabilityTheory.IsAbsurd`. -/
theorem isAbsurd_def (M : Measure 𝒳) (C : 𝒳 → Set Ψ') :
    IsAbsurd M C = (0 < M {x | C x = ∅} ∨ 0 < M {x | C x = Set.univ}) := rfl

/-- Characterization of non-absurdity `¬ IsAbsurd M C`. -/
theorem not_isAbsurd_iff (M : Measure 𝒳) (C : 𝒳 → Set Ψ') :
    ¬ IsAbsurd M C ↔ M {x | C x = ∅} = 0 ∧ M {x | C x = Set.univ} = 0 := by
  rw [isAbsurd_def, not_or, not_lt, not_lt, nonpos_iff_eq_zero, nonpos_iff_eq_zero]

end IsAbsurdDefs

/-! ### Savage--Dickey identities -/

section SavageDickey

variable {𝒳 Ψ' : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ψ']

/-- Kernel-level Savage--Dickey identity ($\pi_{\Psi}$-then-$M$ order). -/
theorem kernel_rnDeriv_posterior_ae_eq [StandardBorelSpace Ψ'] [Nonempty Ψ']
    [MeasurableSpace.CountableOrCountablyGenerated Ψ' 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 Ψ']
    (πΨ : Measure Ψ') [IsFiniteMeasure πΨ] (κΨ : Kernel Ψ' 𝒳) [IsFiniteKernel κΨ]
    (h_ac : ∀ᵐ ψ ∂πΨ, κΨ ψ ≪ priorPredictive πΨ κΨ) :
    ∀ᵐ ψ ∂πΨ, ∀ᵐ x ∂(priorPredictive πΨ κΨ),
      (κΨ†πΨ).rnDeriv (Kernel.const 𝒳 πΨ) x ψ =
        κΨ.rnDeriv (Kernel.const Ψ' (priorPredictive πΨ κΨ)) ψ x :=
  rnDeriv_posterior h_ac

/-- Symmetric Savage--Dickey identity ($M$-then-$\pi_{\Psi}$ order). -/
theorem relativeBeliefRatio_posterior_ae_eq_kernel_rnDeriv_symm [StandardBorelSpace Ψ']
    [Nonempty Ψ'] [MeasurableSpace.CountableOrCountablyGenerated Ψ' 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 Ψ']
    (πΨ : Measure Ψ') [IsFiniteMeasure πΨ] (κΨ : Kernel Ψ' 𝒳) [IsFiniteKernel κΨ]
    (h_ac : ∀ᵐ ψ ∂πΨ, κΨ ψ ≪ priorPredictive πΨ κΨ) :
    ∀ᵐ x ∂(priorPredictive πΨ κΨ), ∀ᵐ ψ ∂πΨ, relativeBeliefRatio πΨ (κΨ†πΨ) x ψ =
      κΨ.rnDeriv (Kernel.const Ψ' (priorPredictive πΨ κΨ)) ψ x := by
  filter_upwards [rnDeriv_posterior_symm (κ := κΨ) (μ := πΨ) h_ac] with x hx
  filter_upwards [relativeBeliefRatio_ae_eq_kernel_rnDeriv πΨ (κΨ†πΨ) x, hx] with ψ h1 h2
  exact h1.trans h2

/-- Savage--Dickey identity ($\pi_{\Psi}$-then-$M$ order) for countable $\mathcal{X}$. -/
theorem relativeBeliefRatio_posterior_ae_eq_kernel_rnDeriv [StandardBorelSpace Ψ'] [Nonempty Ψ']
    [Countable 𝒳] [MeasurableSpace.CountableOrCountablyGenerated Ψ' 𝒳]
    (πΨ : Measure Ψ') [IsFiniteMeasure πΨ] (κΨ : Kernel Ψ' 𝒳) [IsFiniteKernel κΨ]
    (h_ac : ∀ᵐ ψ ∂πΨ, κΨ ψ ≪ priorPredictive πΨ κΨ) :
    ∀ᵐ ψ ∂πΨ, ∀ᵐ x ∂(priorPredictive πΨ κΨ), relativeBeliefRatio πΨ (κΨ†πΨ) x ψ =
      κΨ.rnDeriv (Kernel.const Ψ' (priorPredictive πΨ κΨ)) ψ x := by
  filter_upwards [ae_all_iff.mpr fun x ↦ relativeBeliefRatio_ae_eq_kernel_rnDeriv πΨ (κΨ†πΨ) x,
    rnDeriv_posterior (κ := κΨ) (μ := πΨ) h_ac] with ψ hψ1 hψ2
  filter_upwards [hψ2] with x hx; exact (hψ1 x).trans hx

/-- Savage--Dickey identity ($\pi_{\Psi}$-then-$M$ order) under joint measurability. -/
theorem relativeBeliefRatio_posterior_ae_eq_kernel_rnDeriv_of_measurable [StandardBorelSpace Ψ']
    [Nonempty Ψ'] [MeasurableSpace.CountableOrCountablyGenerated Ψ' 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 Ψ']
    (πΨ : Measure Ψ') [IsFiniteMeasure πΨ] (κΨ : Kernel Ψ' 𝒳) [IsFiniteKernel κΨ]
    (h_ac : ∀ᵐ ψ ∂πΨ, κΨ ψ ≪ priorPredictive πΨ κΨ)
    (hmeas : Measurable (Function.uncurry (relativeBeliefRatio πΨ (κΨ†πΨ)))) :
    ∀ᵐ ψ ∂πΨ, ∀ᵐ x ∂(priorPredictive πΨ κΨ), relativeBeliefRatio πΨ (κΨ†πΨ) x ψ =
      κΨ.rnDeriv (Kernel.const Ψ' (priorPredictive πΨ κΨ)) ψ x := by
  have hS : MeasurableSet {p : 𝒳 × Ψ' | relativeBeliefRatio πΨ (κΨ†πΨ) p.1 p.2 =
      κΨ.rnDeriv (Kernel.const Ψ' (priorPredictive πΨ κΨ)) p.2 p.1} :=
    measurableSet_eq_fun hmeas ((Kernel.measurable_rnDeriv _ _).comp measurable_swap)
  rw [Measure.ae_ae_comm (hS.preimage measurable_swap)]
  exact relativeBeliefRatio_posterior_ae_eq_kernel_rnDeriv_symm πΨ κΨ h_ac

/-- For $M$-almost every $x$, $x \in F$ iff
$\frac{\mathrm{d}\kappa_{\Psi}(\psi)}{\mathrm{d}M}(x) = 1$ for $\pi_{\Psi}$-a.e. $\psi$. -/
theorem mem_indifferentDataSet_iff_ae_eq_one [StandardBorelSpace Ψ'] [Nonempty Ψ']
    [MeasurableSpace.CountableOrCountablyGenerated Ψ' 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 Ψ']
    (πΨ : Measure Ψ') [IsFiniteMeasure πΨ] (κΨ : Kernel Ψ' 𝒳) [IsFiniteKernel κΨ]
    (h_ac : ∀ᵐ ψ ∂πΨ, κΨ ψ ≪ priorPredictive πΨ κΨ) :
    ∀ᵐ x ∂(priorPredictive πΨ κΨ), (x ∈ indifferentDataSet πΨ (κΨ†πΨ) ↔
        ∀ᵐ ψ ∂πΨ, κΨ.rnDeriv (Kernel.const Ψ' (priorPredictive πΨ κΨ)) ψ x = 1) := by
  filter_upwards [relativeBeliefRatio_posterior_ae_eq_kernel_rnDeriv_symm πΨ κΨ h_ac] with x hx
  rw [mem_indifferentDataSet_iff]; exact eventually_congr (hx.mono fun ψ hψ ↦ by rw [hψ])

/-- Density-ratio specialization of `relativeBeliefRatio`:
$RB_{\Psi}(\psi \mid x) = q(x, \psi) / p(\psi)$ $\pi_{\Psi}$-a.e. -/
theorem relativeBeliefRatio_withDensity_ae_eq {μ : Measure Ψ'} [SigmaFinite μ]
    {ηΨ : Kernel 𝒳 Ψ'} {p : Ψ' → ℝ} {q : 𝒳 → Ψ' → ℝ}
    (hp_meas : Measurable p) (hp_pos : ∀ᵐ ψ ∂μ, 0 < p ψ)
    (hq_meas : ∀ x, Measurable (q x)) (hq_nn : ∀ x ψ, 0 ≤ q x ψ)
    (hη_eq : ∀ x, ηΨ x = μ.withDensity (fun ψ ↦ ENNReal.ofReal (q x ψ))) (x : 𝒳) :
    relativeBeliefRatio (μ.withDensity (fun ψ ↦ ENNReal.ofReal (p ψ))) ηΨ x =ᵐ[
        μ.withDensity (fun ψ ↦ ENNReal.ofReal (p ψ))]
      fun ψ ↦ ENNReal.ofReal (q x ψ / p ψ) := by
  have _ : SigmaFinite (μ.withDensity (fun ψ ↦ ENNReal.ofReal (q x ψ))) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h1 := Measure.rnDeriv_withDensity_right (μ.withDensity (fun ψ ↦ ENNReal.ofReal (q x ψ))) μ
    hp_meas.ennreal_ofReal.aemeasurable (hp_pos.mono fun ψ hψ ↦ by simp [hψ])
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hac := withDensity_absolutelyContinuous μ (fun ψ ↦ ENNReal.ofReal (p ψ))
  filter_upwards [hac h1, hac (Measure.rnDeriv_withDensity μ (hq_meas x).ennreal_ofReal),
    hac hp_pos] with ψ h1ψ h2ψ hpψ
  rw [relativeBeliefRatio_apply, hη_eq x, h1ψ, h2ψ, div_eq_mul_inv, mul_comm,
    ← ENNReal.ofReal_inv_of_pos hpψ, ← ENNReal.ofReal_mul (hq_nn x ψ)]

/-- Density-ratio specialization of the forward likelihood Radon--Nikodym derivative. -/
theorem kernel_rnDeriv_withDensity_ae_eq [MeasurableSpace.CountableOrCountablyGenerated Ψ' 𝒳]
    {ν : Measure 𝒳} [SigmaFinite ν] (κΨ : Kernel Ψ' 𝒳) [IsFiniteKernel κΨ]
    (M : Measure 𝒳) [IsFiniteMeasure M] {mCond : Ψ' → 𝒳 → ℝ} {mPred : 𝒳 → ℝ}
    (hmCond_meas : ∀ ψ, Measurable (mCond ψ))
    (hmPred_meas : Measurable mPred) (hmPred_pos : ∀ᵐ x ∂ν, 0 < mPred x)
    (hκ_eq : ∀ ψ, κΨ ψ = ν.withDensity (fun x ↦ ENNReal.ofReal (mCond ψ x)))
    (hM_eq : M = ν.withDensity (fun x ↦ ENNReal.ofReal (mPred x))) (ψ : Ψ') :
    κΨ.rnDeriv (Kernel.const Ψ' M) ψ =ᵐ[M] fun x ↦ ENNReal.ofReal (mCond ψ x / mPred x) := by
  have _ : SigmaFinite (ν.withDensity (fun x ↦ ENNReal.ofReal (mCond ψ x))) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h1 := Measure.rnDeriv_withDensity_right
    (ν.withDensity (fun x ↦ ENNReal.ofReal (mCond ψ x))) ν hmPred_meas.ennreal_ofReal.aemeasurable
    (hmPred_pos.mono fun x hx ↦ by simp [hx]) (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hac : M ≪ ν := by rw [hM_eq]; exact withDensity_absolutelyContinuous ν _
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κΨ) (η := Kernel.const Ψ' M) (a := ψ),
    hac h1, hac (Measure.rnDeriv_withDensity ν (hmCond_meas ψ).ennreal_ofReal), hac hmPred_pos]
    with x hkx h1x h2x hmx
  rw [hkx, Kernel.const_apply, hκ_eq ψ, hM_eq, h1x, h2x, div_eq_mul_inv, mul_comm,
    ← ENNReal.ofReal_inv_of_pos hmx]
  by_cases hnn : 0 ≤ mCond ψ x
  · rw [← ENNReal.ofReal_mul hnn]
  · have hle : mCond ψ x ≤ 0 := le_of_not_ge hnn
    rw [ENNReal.ofReal_of_nonpos hle, zero_mul,
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hle (inv_nonneg.mpr hmx.le))]

/-- Explicit Savage--Dickey density formula: $RB_{\Psi}(\psi \mid x) = m(x \mid \psi) / m(x)$ for
$M$-a.e. $x$ and $\pi_{\Psi}$-a.e. $\psi$. -/
theorem relativeBeliefRatio_posterior_withDensity_ae_eq [StandardBorelSpace Ψ'] [Nonempty Ψ']
    [MeasurableSpace.CountableOrCountablyGenerated Ψ' 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 Ψ']
    (πΨ : Measure Ψ') [IsFiniteMeasure πΨ] (κΨ : Kernel Ψ' 𝒳) [IsFiniteKernel κΨ]
    {ν : Measure 𝒳} [SigmaFinite ν] {mCond : Ψ' → 𝒳 → ℝ} {mPred : 𝒳 → ℝ}
    (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmPred_meas : Measurable mPred) (hmPred_pos : ∀ᵐ x ∂ν, 0 < mPred x)
    (hκ_eq : ∀ ψ, κΨ ψ = ν.withDensity (fun x ↦ ENNReal.ofReal (mCond ψ x)))
    (hM_eq : priorPredictive πΨ κΨ = ν.withDensity (fun x ↦ ENNReal.ofReal (mPred x))) :
    ∀ᵐ x ∂(priorPredictive πΨ κΨ), ∀ᵐ ψ ∂πΨ,
      relativeBeliefRatio πΨ (κΨ†πΨ) x ψ = ENNReal.ofReal (mCond ψ x / mPred x) := by
  have h_ac : ∀ᵐ ψ ∂πΨ, κΨ ψ ≪ priorPredictive πΨ κΨ := ae_of_all _ fun ψ ↦ by
    rw [hκ_eq ψ, hM_eq]
    exact (withDensity_absolutelyContinuous ν _).trans
      (withDensity_absolutelyContinuous' hmPred_meas.ennreal_ofReal.aemeasurable
        (hmPred_pos.mono fun x hx ↦ by simp [hx]))
  have h_prod_meas : MeasurableSet {p : Ψ' × 𝒳 |
      κΨ.rnDeriv (Kernel.const Ψ' (priorPredictive πΨ κΨ)) p.1 p.2 =
        ENNReal.ofReal (mCond p.1 p.2 / mPred p.2)} :=
    measurableSet_eq_fun (Kernel.measurable_rnDeriv _ _)
      ((hmCond_meas.div (hmPred_meas.comp measurable_snd)).ennreal_ofReal)
  have h_comm : ∀ᵐ x ∂(priorPredictive πΨ κΨ), ∀ᵐ ψ ∂πΨ,
      κΨ.rnDeriv (Kernel.const Ψ' (priorPredictive πΨ κΨ)) ψ x =
        ENNReal.ofReal (mCond ψ x / mPred x) :=
    (Measure.ae_ae_comm h_prod_meas).mp (ae_of_all _ fun ψ ↦
      kernel_rnDeriv_withDensity_ae_eq κΨ (priorPredictive πΨ κΨ)
        (fun ψ' ↦ hmCond_meas.of_uncurry_left) hmPred_meas hmPred_pos hκ_eq hM_eq ψ)
  filter_upwards [relativeBeliefRatio_posterior_ae_eq_kernel_rnDeriv_symm πΨ κΨ h_ac, h_comm]
    with x hx1 hx2
  filter_upwards [hx1, hx2] with ψ h1 h2; exact h1.trans h2

/-- Density characterization of $F$: for $M$-almost every $x$,
$x \in F \iff m(x \mid \psi) = m(x)$ for $\pi_{\Psi}$-almost every $\psi$. -/
theorem indifferentDataSet_withDensity_ae_eq [StandardBorelSpace Ψ'] [Nonempty Ψ']
    [MeasurableSpace.CountableOrCountablyGenerated Ψ' 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 Ψ']
    (πΨ : Measure Ψ') [IsFiniteMeasure πΨ] (κΨ : Kernel Ψ' 𝒳) [IsFiniteKernel κΨ]
    [IsProbabilityMeasure (priorPredictive πΨ κΨ)]
    {ν : Measure 𝒳} [SigmaFinite ν] {mCond : Ψ' → 𝒳 → ℝ} {mPred : 𝒳 → ℝ}
    (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmPred_meas : Measurable mPred) (hmPred_pos : ∀ᵐ x ∂ν, 0 < mPred x)
    (hκ_eq : ∀ ψ, κΨ ψ = ν.withDensity (fun x ↦ ENNReal.ofReal (mCond ψ x)))
    (hM_eq : priorPredictive πΨ κΨ = ν.withDensity (fun x ↦ ENNReal.ofReal (mPred x))) :
    ∀ᵐ x ∂(priorPredictive πΨ κΨ),
      x ∈ indifferentDataSet πΨ (κΨ†πΨ) ↔ ∀ᵐ ψ ∂πΨ, mCond ψ x = mPred x := by
  have hac : priorPredictive πΨ κΨ ≪ ν :=
    hM_eq ▸ withDensity_absolutelyContinuous ν (fun x ↦ ENNReal.ofReal (mPred x))
  have hm_pos : ∀ᵐ x ∂(priorPredictive πΨ κΨ), 0 < mPred x :=
    (mem_ae_iff_prob_eq_one (hmPred_meas measurableSet_Ioi)).mpr
      ((prob_compl_eq_zero_iff (hmPred_meas measurableSet_Ioi)).mp (hac (ae_iff.mp hmPred_pos)))
  filter_upwards [relativeBeliefRatio_posterior_withDensity_ae_eq πΨ κΨ hmCond_meas hmPred_meas
    hmPred_pos hκ_eq hM_eq, hm_pos] with x hrb hx_pos
  rw [mem_indifferentDataSet_iff]
  exact eventually_congr (hrb.mono fun ψ hψ ↦ by
    rw [hψ, ENNReal.ofReal_eq_one, div_eq_one_iff_eq hx_pos.ne'])

end SavageDickey

/-! ### Discrete Bayes factors -/

section DiscreteBayesFactor

variable {𝒳 Ψ' : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ψ']

/-- Discrete Bayes factor for testing $H_0 : \Psi = \psi$ against $H_1 : \Psi \ne \psi$:
$BF_{\Psi}(\psi \mid x) = \frac{\eta_{\Psi}(x, \{\psi\}) / (1 - \eta_{\Psi}(x, \{\psi\}))}
{\pi_{\Psi}(\{\psi\}) / (1 - \pi_{\Psi}(\{\psi\}))}$. -/
@[expose] noncomputable def bayesFactorDiscrete (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ')
    (x : 𝒳) (ψ : Ψ') : ℝ :=
  ((ηΨ x).real {ψ} / (1 - (ηΨ x).real {ψ})) / (πΨ.real {ψ} / (1 - πΨ.real {ψ}))

/-- Unfolding equation for `ProbabilityTheory.bayesFactorDiscrete`. -/
theorem bayesFactorDiscrete_def (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') :
    bayesFactorDiscrete πΨ ηΨ = fun x ψ ↦
      ((ηΨ x).real {ψ} / (1 - (ηΨ x).real {ψ})) / (πΨ.real {ψ} / (1 - πΨ.real {ψ})) := rfl

/-- Pointwise evaluation equation for `ProbabilityTheory.bayesFactorDiscrete`. -/
@[simp]
theorem bayesFactorDiscrete_apply (πΨ : Measure Ψ') (ηΨ : Kernel 𝒳 Ψ') (x : 𝒳) (ψ : Ψ') :
    bayesFactorDiscrete πΨ ηΨ x ψ =
      ((ηΨ x).real {ψ} / (1 - (ηΨ x).real {ψ})) / (πΨ.real {ψ} / (1 - πΨ.real {ψ})) := rfl

/-- At an atom $\{\psi\}$ with $0 < \pi_{\Psi}(\{\psi\}) < \infty$, `relativeBeliefRatio` equals
the ratio of singleton masses. -/
theorem relativeBeliefRatio_singleton_eq [MeasurableSingletonClass Ψ']
    (πΨ : Measure Ψ') [SigmaFinite πΨ] (ηΨ : Kernel 𝒳 Ψ') [IsFiniteKernel ηΨ]
    {x : 𝒳} {ψ : Ψ'} (hπ₀ : πΨ {ψ} ≠ 0) (hπ_top : πΨ {ψ} ≠ ⊤) :
    relativeBeliefRatio πΨ ηΨ x ψ = ENNReal.ofReal ((ηΨ x).real {ψ} / πΨ.real {ψ}) := by
  obtain ⟨s, _, hs1, hs2⟩ := Measure.mutuallySingular_singularPart (ηΨ x) πΨ
  have hψs : ψ ∈ s := by_contra fun hnot ↦
    hπ₀ (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hnot)).trans_eq hs2) zero_le)
  have hsing : (ηΨ x).singularPart πΨ {ψ} = 0 :=
    le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hψs)).trans_eq hs1) zero_le
  have hdecomp := congrArg (fun m : Measure Ψ' ↦ m {ψ}) (Measure.rnDeriv_add_singularPart (ηΨ x) πΨ)
  rw [add_apply, hsing, add_zero, withDensity_apply _ (measurableSet_singleton ψ),
    setLIntegral_singleton_eq] at hdecomp
  have hrn : (ηΨ x).rnDeriv πΨ ψ = (ηΨ x) {ψ} / πΨ {ψ} :=
    (ENNReal.mul_right_inj hπ₀ hπ_top).mp (hdecomp.trans (ENNReal.mul_div_cancel hπ₀ hπ_top).symm)
  rw [relativeBeliefRatio_apply, hrn, Measure.real, Measure.real,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hπ₀ hπ_top),
    ENNReal.ofReal_toReal (measure_ne_top (ηΨ x) {ψ}), ENNReal.ofReal_toReal hπ_top]

/-- Point-hypothesis Bayes factor threshold equivalence for evidence against. -/
theorem bayesFactorDiscrete_lt_one_iff {πΨ : Measure Ψ'} {ηΨ : Kernel 𝒳 Ψ'}
    {x : 𝒳} {ψ : Ψ'} (hπ_pos : 0 < πΨ.real {ψ}) (hπ_lt : πΨ.real {ψ} < 1)
    (hη_lt : (ηΨ x).real {ψ} < 1)
    (hrb : relativeBeliefRatio πΨ ηΨ x ψ = ENNReal.ofReal ((ηΨ x).real {ψ} / πΨ.real {ψ})) :
    bayesFactorDiscrete πΨ ηΨ x ψ < 1 ↔ relativeBeliefRatio πΨ ηΨ x ψ < 1 := by
  have h1p := sub_pos.mpr hπ_lt; have h1q := sub_pos.mpr hη_lt
  rw [bayesFactorDiscrete_apply, div_lt_one (div_pos hπ_pos h1p),
    div_lt_div_iff₀ h1q h1p, hrb, ENNReal.ofReal_lt_one, div_lt_one hπ_pos]
  constructor <;> intro h <;> nlinarith

/-- Point-hypothesis Bayes factor threshold equivalence for evidence in favor. -/
theorem one_lt_bayesFactorDiscrete_iff {πΨ : Measure Ψ'} {ηΨ : Kernel 𝒳 Ψ'}
    {x : 𝒳} {ψ : Ψ'} (hπ_pos : 0 < πΨ.real {ψ}) (hπ_lt : πΨ.real {ψ} < 1)
    (hη_lt : (ηΨ x).real {ψ} < 1)
    (hrb : relativeBeliefRatio πΨ ηΨ x ψ = ENNReal.ofReal ((ηΨ x).real {ψ} / πΨ.real {ψ})) :
    1 < bayesFactorDiscrete πΨ ηΨ x ψ ↔ 1 < relativeBeliefRatio πΨ ηΨ x ψ := by
  have h1p := sub_pos.mpr hπ_lt; have h1q := sub_pos.mpr hη_lt
  rw [bayesFactorDiscrete_apply, one_lt_div (div_pos hπ_pos h1p),
    div_lt_div_iff₀ h1p h1q, hrb, ENNReal.one_lt_ofReal, one_lt_div hπ_pos]
  constructor <;> intro h <;> nlinarith

end DiscreteBayesFactor

/-! ### Reparameterization invariance -/

section ReparameterizationInvariance

variable {𝒳 Ψ' Ω' : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ψ'] [MeasurableSpace Ω']

/-- **Reparameterization invariance of `relativeBeliefRatio`** under measurable equivalences. -/
theorem relativeBeliefRatio_map_measurableEquiv (e : Ψ' ≃ᵐ Ω') (πΨ : Measure Ψ')
    [SigmaFinite πΨ] (ηΨ : Kernel 𝒳 Ψ') [IsFiniteKernel ηΨ] (x : 𝒳) :
    (fun ψ ↦ relativeBeliefRatio (πΨ.map e) (ηΨ.map e) x (e ψ)) =ᵐ[πΨ]
      relativeBeliefRatio πΨ ηΨ x := by
  filter_upwards [e.measurableEmbedding.rnDeriv_map (ηΨ x) πΨ] with ψ hψ
  simpa only [relativeBeliefRatio_apply, Kernel.map_apply _ e.measurable] using hψ

/-- **Reparameterization invariance of `plausibleRegion`** ($\pi_{\Psi}$-a.e.). -/
theorem plausibleRegion_map_measurableEquiv_ae (e : Ψ' ≃ᵐ Ω') (πΨ : Measure Ψ') [SigmaFinite πΨ]
    (ηΨ : Kernel 𝒳 Ψ') [IsFiniteKernel ηΨ] (x : 𝒳) :
    e ⁻¹' plausibleRegion (πΨ.map e) (ηΨ.map e) x =ᵐ[πΨ] plausibleRegion πΨ ηΨ x :=
  Filter.eventuallyEqSet_iff.mpr ((relativeBeliefRatio_map_measurableEquiv e πΨ ηΨ x).mono
    fun ψ hψ ↦ by dsimp only at hψ; simp only [Set.mem_preimage, mem_plausibleRegion_iff, hψ])

/-- **Reparameterization invariance of `implausibleRegion`** ($\pi_{\Psi}$-a.e.). -/
theorem implausibleRegion_map_measurableEquiv_ae (e : Ψ' ≃ᵐ Ω') (πΨ : Measure Ψ')
    [SigmaFinite πΨ] (ηΨ : Kernel 𝒳 Ψ') [IsFiniteKernel ηΨ] (x : 𝒳) :
    e ⁻¹' implausibleRegion (πΨ.map e) (ηΨ.map e) x =ᵐ[πΨ] implausibleRegion πΨ ηΨ x :=
  Filter.eventuallyEqSet_iff.mpr ((relativeBeliefRatio_map_measurableEquiv e πΨ ηΨ x).mono
    fun ψ hψ ↦ by dsimp only at hψ; simp only [Set.mem_preimage, mem_implausibleRegion_iff, hψ])

/-- **Reparameterization invariance of the indifferent data set $F$**. -/
theorem indifferentDataSet_map_measurableEquiv_iff (e : Ψ' ≃ᵐ Ω') (πΨ : Measure Ψ')
    [SigmaFinite πΨ] (ηΨ : Kernel 𝒳 Ψ') [IsFiniteKernel ηΨ] (x : 𝒳) :
    x ∈ indifferentDataSet (πΨ.map e) (ηΨ.map e) ↔ x ∈ indifferentDataSet πΨ ηΨ := by
  rw [mem_indifferentDataSet_iff, mem_indifferentDataSet_iff, e.measurableEmbedding.ae_map_iff]
  exact eventually_congr ((relativeBeliefRatio_map_measurableEquiv e πΨ ηΨ x).mono
    fun ψ hψ ↦ by dsimp only at hψ ⊢; rw [hψ])

end ReparameterizationInvariance

end ProbabilityTheory
