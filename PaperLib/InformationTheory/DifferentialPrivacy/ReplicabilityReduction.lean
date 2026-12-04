/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.DifferentialPrivacy.CorrelatedSampling
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.Replicability

import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy

/-!
# General Reduction from Differential Privacy to Replicability and Accuracy Transfer

This module combines full $n$-sample group privacy
(`PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy`) with the $K$-step correlated
rejection sampler (`PaperLib.InformationTheory.DifferentialPrivacy.CorrelatedSampling`) to
convert any measure-valued differentially private learning rule $A$ on a finite outcome space $Y$
into a universally $\rho$-replicable seed-based learner
(`PaperLib.InformationTheory.privacyToReplicabilityLearner`) while transferring statistical failure
bounds up to the exponentially vanishing rejection tail $(1 - |Y|^{-1})^K$. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.InformationTheory.privacyToReplicabilityLearner`: $K$-step correlated rejection learner
  converting a measure-valued rule $A : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ with
  fallback $y_0 \in Y$ into a seed-based rule over $\mathrm{Fin}\,K \to Y \times \mathbb{R}$.
- `PaperLib.InformationTheory.prefixDataset`: $n$-sample prefix projection on
  $\mathrm{Fin}\,m \to Z$ for $n \le m$.

## Main results

- `PaperLib.InformationTheory.measurable_prefixDataset`,
  `PaperLib.InformationTheory.measurePreserving_prefixDataset`: measurability and measure
  preservation of `prefixDataset` from `sampleMeasure μD m` to `sampleMeasure μD n` ($n \le m$).
- `PaperLib.InformationTheory.isDifferentiallyPrivate_zero_one`,
  `PaperLib.InformationTheory.correlatedSeedMeasure_real_mem_privacyToReplicabilityLearner_le`,
  `PaperLib.InformationTheory.IsDifferentiallyPrivate.correlatedSeedMeasure_real_ne_le`:
  trivial $(0, 1)$-privacy, pointwise seed accuracy, and full-group-privacy seed disagreement.
- `PaperLib.InformationTheory.isSampleReplicable_privacyToReplicabilityLearner_of_goodSet`,
  `PaperLib.InformationTheory.IsDifferentiallyPrivate.isUniversallyReplicable`,
  `PaperLib.InformationTheory.IsDifferentiallyPrivate.isUniversallyReplicable_prefixDataset`,
  `PaperLib.InformationTheory.IsSeedDifferentiallyPrivate.isUniversallyReplicable`:
  event-conditioned `IsSampleReplicable` and universal `IsUniversallyReplicable` conversions.
- `PaperLib.InformationTheory.integrable_measureReal_slice`,
  `PaperLib.InformationTheory.measureReal_prod_mem_privacyToReplicabilityLearner_slice_le`,
  `PaperLib.InformationTheory.measureReal_prod_mem_privacyToReplicabilityLearner_le`,
  `PaperLib.InformationTheory.measureReal_prod_mem_privacyToReplicabilityLearner_le_add`,
  `PaperLib.InformationTheory.measureReal_prod_mem_privacyToReplicabilityLearner_prefix_le`,
  and `IsDifferentiallyPrivate.exists_horizon_isUniversallyReplicable_and_mem_le` (in
  `PaperLib.InformationTheory`): Bochner integrability of slice probabilities, statistical failure
  transfer, and simultaneous finite-horizon replicability and accuracy.
- `PaperLib.InformationTheory.sampleMeasure_uniformDiscreteMeasure_bool_real_singleton`,
  `PaperLib.InformationTheory.isDifferentiallyPrivate_dirac_eval_zero_bool`,
  `not_isUniversallyReplicable_privacyToReplicabilityLearner_dirac_eval_zero` (in
  `PaperLib.InformationTheory`),
  `PaperLib.InformationTheory.isDifferentiallyPrivate_const_dirac_true_bool`,
  `PaperLib.InformationTheory.measureReal_prod_privacyToReplicabilityLearner_const_dirac_true_zero`:
  sharpness counterexamples on `Bool`.

## References

* M. Bun, M. Gaboardi, M. Hopkins, R. Impagliazzo, R. Lei, T. Pitassi, S. Sivakumar, and
  J. Sorrell, *Stability Is Stable: Connections between Replicability, Privacy, and Adaptive
  Generalization* (2023), Proceedings of the 55th Annual ACM Symposium on Theory of Computing
  (STOC 2023).
* R. Impagliazzo, R. Lei, T. Pitassi, and J. Sorrell, *Reproducibility in Learning* (2022),
  Proceedings of the 54th Annual ACM Symposium on Theory of Computing (STOC 2022).
* C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy* (2014), Foundations
  and Trends in Theoretical Computer Science 9(3-4), 211-407.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland, Ch. 1 & Ch. 4,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* [V. I. Bogachev, *Measure Theory*, Vol. I][bogachev2007] (2007), Springer-Verlag, Berlin, Ch. 3,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

differential privacy, algorithmic replicability, correlated sampling, group privacy,
accuracy transfer
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

namespace PaperLib.InformationTheory

/-! ### Privacy-to-replicability learner conversion -/

section LearnerConversion

variable {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}

/-- Converted seed-based learner $\mathcal{L}_{K, y_0}[A](S, r) :=
\mathcal{C}_K(y \mapsto A(S)(\{y\}), y_0, r)$ associated with a measure-valued learning rule
$A : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$, fallback outcome $y_0 \in Y$, and dart
horizon $K \in \mathbb{N}$. -/
@[expose]
noncomputable def privacyToReplicabilityLearner (A : (Fin n → Z) → Measure Y) (y₀ : Y) (K : ℕ)
    (S : Fin n → Z) (r : Fin K → Y × ℝ) : Y :=
  correlatedSampler (fun y ↦ (A S).real {y}) y₀ r

/-- Unfolding formula for `PaperLib.InformationTheory.privacyToReplicabilityLearner`. -/
lemma privacyToReplicabilityLearner_def (A : (Fin n → Z) → Measure Y) (y₀ : Y) (K : ℕ) :
    privacyToReplicabilityLearner A y₀ K =
      fun S r ↦ correlatedSampler (fun y ↦ (A S).real {y}) y₀ r := rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.privacyToReplicabilityLearner` in terms of
`InformationTheory.correlatedSampler`. -/
@[grind =]
lemma privacyToReplicabilityLearner_apply (A : (Fin n → Z) → Measure Y) (y₀ : Y) (K : ℕ)
    (S : Fin n → Z) (r : Fin K → Y × ℝ) :
    privacyToReplicabilityLearner A y₀ K S r =
      correlatedSampler (fun y ↦ (A S).real {y}) y₀ r := rfl

/-- Base evaluation of `PaperLib.InformationTheory.privacyToReplicabilityLearner` at horizon
$K = 0$. -/
@[simp, grind =]
lemma privacyToReplicabilityLearner_zero (A : (Fin n → Z) → Measure Y) (y₀ : Y)
    (S : Fin n → Z) (r : Fin 0 → Y × ℝ) :
    privacyToReplicabilityLearner A y₀ 0 S r = y₀ := rfl

/-- One-step recurrence of `PaperLib.InformationTheory.privacyToReplicabilityLearner` at horizon
$K + 1$. -/
lemma privacyToReplicabilityLearner_succ (A : (Fin n → Z) → Measure Y) (y₀ : Y) (K : ℕ)
    (S : Fin n → Z) (r : Fin (K + 1) → Y × ℝ) :
    privacyToReplicabilityLearner A y₀ (K + 1) S r =
      if (r 0).2 ≤ (A S).real {(r 0).1} then (r 0).1
      else privacyToReplicabilityLearner A y₀ K S (Fin.tail r) := rfl

end LearnerConversion

/-! ### Prefix dataset projection and i.i.d. sample measure preservation -/

section PrefixProjection

/-- The $n$-sample prefix projection $\pi_{n, m} : (\mathrm{Fin}\,m \to Z) \to
(\mathrm{Fin}\,n \to Z)$ restricting an $m$-tuple $S$ to its first $n$ coordinates via `Fin.castLE`
when $n \le m$. -/
def prefixDataset {Z : Type*} {n m : ℕ} (hnm : n ≤ m) (S : Fin m → Z) : Fin n → Z :=
  fun i ↦ S (Fin.castLE hnm i)

/-- Unfolding formula for `PaperLib.InformationTheory.prefixDataset`. -/
lemma prefixDataset_def {Z : Type*} {n m : ℕ} (hnm : n ≤ m) :
    prefixDataset (Z := Z) hnm = fun S i ↦ S (Fin.castLE hnm i) := by rfl

/-- Coordinate evaluation of `PaperLib.InformationTheory.prefixDataset`. -/
@[simp, grind =]
lemma prefixDataset_apply {Z : Type*} {n m : ℕ} (hnm : n ≤ m) (S : Fin m → Z) (i : Fin n) :
    prefixDataset hnm S i = S (Fin.castLE hnm i) := by rfl

/-- Measurability of `PaperLib.InformationTheory.prefixDataset` on product measurable spaces. -/
@[fun_prop]
theorem measurable_prefixDataset {Z : Type*} [MeasurableSpace Z] {n m : ℕ} (hnm : n ≤ m) :
    Measurable (prefixDataset (Z := Z) hnm) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castLE hnm i)

/-- Prefix projection invariance: for any $n \le m$ and probability measure $\mu_D$ on $Z$,
`PaperLib.InformationTheory.prefixDataset hnm` is measure-preserving from `sampleMeasure μD m` to
`sampleMeasure μD n`. -/
theorem measurePreserving_prefixDataset {Z : Type*} [MeasurableSpace Z] (μD : Measure Z)
    [IsProbabilityMeasure μD] {n m : ℕ} (hnm : n ≤ m) :
    MeasurePreserving (prefixDataset hnm) (sampleMeasure μD m) (sampleMeasure μD n) := by
  let p : Fin m → Prop := fun j ↦ (j : ℕ) < n
  let eSub : {j : Fin m // p j} ≃ Fin n :=
    { toFun := fun j ↦ ⟨j.1.1, j.2⟩
      invFun := fun i ↦ ⟨Fin.castLE hnm i, i.2⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  have hcomp :
      prefixDataset (Z := Z) hnm =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Z) eSub) ∘
          Prod.fst ∘
            (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ Z) p) := rfl
  rw [hcomp, sampleMeasure_def, sampleMeasure_def]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μD) eSub).comp
    (measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ μD) p))

end PrefixProjection

/-! ### Trivial $(0, 1)$-privacy, pointwise accuracy, and pairwise seed disagreement -/

section PointwiseAccuracyAndDisagreement

/-- Every learning rule $A : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ whose outputs are
probability measures for all datasets $S$ is $(0, 1)$-differentially private. -/
theorem isDifferentiallyPrivate_zero_one {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {A : (Fin n → Z) → Measure Y} (hProb : ∀ S, IsProbabilityMeasure (A S)) :
    IsDifferentiallyPrivate A 0 1 := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' _
  have : IsProbabilityMeasure (A S) := hProb S
  have : IsProbabilityMeasure (A S') := hProb S'
  rw [isApproxIndistinguishable_iff_forall]
  intro E _
  rw [approxIndistinguishableReal_iff, Real.exp_zero, one_mul, one_mul]
  have hES : (A S).real E ≤ 1 := measureReal_le_one
  have hES' : (A S').real E ≤ 1 := measureReal_le_one
  have h0S : 0 ≤ (A S).real E := measureReal_nonneg
  have h0S' : 0 ≤ (A S').real E := measureReal_nonneg
  exact ⟨by linarith, by linarith⟩

variable {Z Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {n : ℕ}

/-- Pointwise seed-measure accuracy bound: when $A(S)$ is a probability measure on a finite
measurable space $Y$ with measurable singletons, for every fallback $y_0 \in Y$, horizon $K \in
\mathbb{N}$, and subset $B \subseteq Y$,
`μ_seed(Y, K).real {r | L_{K, y₀}[A](S, r) ∈ B} ≤ (A S).real B + (1 - |Y|⁻¹) ^ K`. -/
theorem correlatedSeedMeasure_real_mem_privacyToReplicabilityLearner_le
    (A : (Fin n → Z) → Measure Y) (y₀ : Y) (K : ℕ) (S : Fin n → Z)
    [IsProbabilityMeasure (A S)] (B : Set Y) :
    (correlatedSeedMeasure Y K).real
        {r | privacyToReplicabilityLearner A y₀ K S r ∈ B} ≤
      (A S).real B + (1 - (Fintype.card Y : ℝ)⁻¹) ^ K := by
  have hPS : IsProbDist (fun y : Y ↦ (A S).real {y}) := isProbDist_measureReal_singleton (A S)
  calc
    (correlatedSeedMeasure Y K).real {r | privacyToReplicabilityLearner A y₀ K S r ∈ B}
      ≤ (∑ y : Y, B.indicator (fun y ↦ (A S).real {y}) y) +
          (1 - (Fintype.card Y : ℝ)⁻¹) ^ K :=
          correlatedSeedMeasure_real_mem_le hPS y₀ K B
    _ = (A S).real B + (1 - (Fintype.card Y : ℝ)⁻¹) ^ K := by
          rw [← measureReal_eq_sum_singleton (A S) B]

/-- Pairwise seed-disagreement bound from full $n$-sample group privacy: if $A$ is
$(\alpha, \beta)$-differentially private ($\alpha, \beta \ge 0$) and $A(S), A(S')$ are probability
measures on $Y$, then the real seed probability that $\mathcal{L}_{K, y_0}[A](S, r)$ and
$\mathcal{L}_{K, y_0}[A](S', r)$ disagree is at most
$(e^{n \alpha} - 1) + |Y| n e^{n \alpha} \beta$. -/
theorem IsDifferentiallyPrivate.correlatedSeedMeasure_real_ne_le
    {A : (Fin n → Z) → Measure Y} {α β : ℝ} (hDP : IsDifferentiallyPrivate A α β)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (y₀ : Y) (K : ℕ) (S S' : Fin n → Z)
    [IsProbabilityMeasure (A S)] [IsProbabilityMeasure (A S')] :
    (correlatedSeedMeasure Y K).real
        {r | privacyToReplicabilityLearner A y₀ K S r ≠
          privacyToReplicabilityLearner A y₀ K S' r} ≤
      (Real.exp (n * α) - 1) + (Fintype.card Y : ℝ) * (n * Real.exp (n * α) * β) := by
  have hPS : IsProbDist (fun y : Y ↦ (A S).real {y}) := isProbDist_measureReal_singleton (A S)
  have hPS' : ∀ y : Y, 0 ≤ (A S').real {y} ∧ (A S').real {y} ≤ 1 :=
    fun y ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  calc
    (correlatedSeedMeasure Y K).real
        {r | privacyToReplicabilityLearner A y₀ K S r ≠
          privacyToReplicabilityLearner A y₀ K S' r}
      ≤ ∑ y : Y, |(A S).real {y} - (A S').real {y}| :=
          InformationTheory.correlatedSeedMeasure_real_ne_le hPS hPS' y₀ K
    _ ≤ (Real.exp (n * α) - 1) + (Fintype.card Y : ℝ) * (n * Real.exp (n * α) * β) :=
          hDP.sum_abs_measureReal_singleton_sub_le hα hβ S S'

end PointwiseAccuracyAndDisagreement

/-! ### Event-conditioned, universal, prefix, and seed-based $\rho$-replicability -/

section ReplicabilityConversion

section Measurability

variable {Z Y : Type*} [MeasurableSpace Z] [Finite Y] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] {n : ℕ}

/-- Joint measurability of $(S, r) \mapsto \mathcal{L}_{K, y_0}[A](S, r)$ when all singleton mass
functions $S \mapsto A(S)(\{y\})$ are measurable. -/
@[fun_prop]
theorem measurable_privacyToReplicabilityLearner_uncurry
    {A : (Fin n → Z) → Measure Y} (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y}))
    (y₀ : Y) (K : ℕ) :
    Measurable (fun p : (Fin n → Z) × (Fin K → Y × ℝ) ↦
      privacyToReplicabilityLearner A y₀ K p.1 p.2) :=
  measurable_correlatedSampler_uncurry hMeas y₀

/-- Measurability of `sampleDisagreementSet (privacyToReplicabilityLearner A y₀ K)` on the joint
two-sample and seed product space when all singleton mass maps $S \mapsto A(S)(\{y\})$ are
measurable. -/
@[measurability]
lemma measurableSet_sampleDisagreementSet_privacyToReplicabilityLearner
    {A : (Fin n → Z) → Measure Y} (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y}))
    (y₀ : Y) (K : ℕ) :
    MeasurableSet (sampleDisagreementSet (privacyToReplicabilityLearner A y₀ K)) := by
  have h1 : Measurable (fun p : ((Fin n → Z) × (Fin n → Z)) × (Fin K → Y × ℝ) ↦
      privacyToReplicabilityLearner A y₀ K p.1.1 p.2) :=
    (measurable_privacyToReplicabilityLearner_uncurry hMeas y₀ K).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun p : ((Fin n → Z) × (Fin n → Z)) × (Fin K → Y × ℝ) ↦
      privacyToReplicabilityLearner A y₀ K p.1.2 p.2) :=
    (measurable_privacyToReplicabilityLearner_uncurry hMeas y₀ K).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  rw [sampleDisagreementSet_def]
  exact (h1.prodMk h2) {q : Y × Y | q.1 ≠ q.2}.toFinite.measurableSet

end Measurability

variable {Z Y : Type*} [MeasurableSpace Z] [Fintype Y] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] {n : ℕ}

/-- High-probability $\ell_1$-conditioned replicability conversion: if $A(S)$ is a probability
measure for all $S$, each $S \mapsto A(S)(\{y\})$ is measurable, and $G \subseteq Z^n \times Z^n$
satisfies $\sum_{y \in Y} |A(S)(\{y\}) - A(S')(\{y\})| \le \rho_0$ ($\rho_0 \ge 0$) on $G$ with
$(\mu_D^{\otimes n} \otimes \mu_D^{\otimes n})(G^c) + \rho_0 \le \rho$, then
`privacyToReplicabilityLearner A y₀ K` is $n$-sample $\rho$-replicable for
`(μD, correlatedSeedMeasure Y K)`. -/
theorem isSampleReplicable_privacyToReplicabilityLearner_of_goodSet
    {A : (Fin n → Z) → Measure Y} (hProb : ∀ S, IsProbabilityMeasure (A S))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y})) (y₀ : Y) (K : ℕ)
    (μD : Measure Z) [IsProbabilityMeasure μD] {ρ₀ ρ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    {G : Set ((Fin n → Z) × (Fin n → Z))}
    (hG : ∀ p ∈ G, ∑ y : Y, |(A p.1).real {y} - (A p.2).real {y}| ≤ ρ₀)
    (hρ : ((sampleMeasure μD n).prod (sampleMeasure μD n)).real Gᶜ + ρ₀ ≤ ρ) :
    IsSampleReplicable (privacyToReplicabilityLearner A y₀ K) μD
      (correlatedSeedMeasure Y K) ρ := by
  have : Nonempty Y := ⟨y₀⟩
  let μΩ := (sampleMeasure μD n).prod (sampleMeasure μD n)
  let P : (Fin n → Z) × (Fin n → Z) → Y → ℝ := fun ω y ↦ (A ω.1).real {y}
  let Q : (Fin n → Z) × (Fin n → Z) → Y → ℝ := fun ω y ↦ (A ω.2).real {y}
  have hPm : ∀ y : Y, Measurable (fun ω ↦ P ω y) :=
    fun y ↦ (hMeas y).comp measurable_fst
  have hQm : ∀ y : Y, Measurable (fun ω ↦ Q ω y) :=
    fun y ↦ (hMeas y).comp measurable_snd
  have hGgood : G ⊆ {ω | IsProbDist (P ω) ∧ (∀ y, 0 ≤ Q ω y ∧ Q ω y ≤ 1) ∧
      ∑ y : Y, |P ω y - Q ω y| ≤ ρ₀} := fun ω hω ↦ by
    have : IsProbabilityMeasure (A ω.1) := hProb ω.1
    have : IsProbabilityMeasure (A ω.2) := hProb ω.2
    exact ⟨isProbDist_measureReal_singleton (A ω.1),
      fun y ↦ ⟨measureReal_nonneg, measureReal_le_one⟩, hG ω hω⟩
  rw [isSampleReplicable_iff, sampleDisagreementSet_def]
  refine ⟨measure_ne_top μD Set.univ, measure_ne_top (correlatedSeedMeasure Y K) Set.univ, ?_⟩
  exact (correlatedSeedMeasure_prod_real_ne_le μΩ hPm hQm y₀ K hρ₀ hGgood).trans hρ

/-- Universal conversion from $(\alpha, \beta)$-differential privacy to universal $n$-sample
$\rho$-replicability: if $A$ is $(\alpha, \beta)$-differentially private ($\alpha, \beta \ge 0$),
every $A(S)$ is a probability measure, each $S \mapsto A(S)(\{y\})$ is measurable, and
$(e^{n \alpha} - 1) + |Y| n e^{n \alpha} \beta \le \rho$, then
`privacyToReplicabilityLearner A y₀ K` is universally $n$-sample $\rho$-replicable under
`correlatedSeedMeasure Y K`. -/
theorem IsDifferentiallyPrivate.isUniversallyReplicable
    {A : (Fin n → Z) → Measure Y} {α β ρ : ℝ} (hDP : IsDifferentiallyPrivate A α β)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hProb : ∀ S, IsProbabilityMeasure (A S))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y})) (y₀ : Y) (K : ℕ)
    (hρ : (Real.exp (n * α) - 1) + (Fintype.card Y : ℝ) * (n * Real.exp (n * α) * β) ≤ ρ) :
    IsUniversallyReplicable (privacyToReplicabilityLearner A y₀ K)
      (correlatedSeedMeasure Y K) ρ := by
  let ρ₀ : ℝ := (Real.exp (n * α) - 1) + (Fintype.card Y : ℝ) * (n * Real.exp (n * α) * β)
  have hρ₀ : 0 ≤ ρ₀ := by
    have hexp : 1 ≤ Real.exp (n * α) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hα)
    have hterm : 0 ≤ (Fintype.card Y : ℝ) * (n * Real.exp (n * α) * β) := by positivity
    linarith
  rw [isUniversallyReplicable_iff]
  intro μD hμD
  have : IsProbabilityMeasure μD := hμD
  refine isSampleReplicable_privacyToReplicabilityLearner_of_goodSet hProb hMeas y₀ K μD hρ₀
    (G := Set.univ) (fun p _ ↦ ?_) ?_
  · have : IsProbabilityMeasure (A p.1) := hProb p.1
    exact hDP.sum_abs_measureReal_singleton_sub_le hα hβ p.1 p.2
  · simp only [Set.compl_univ, measureReal_empty, zero_add]
    exact hρ

/-- Universal $m$-sample $\rho$-replicability of the $n$-sample prefix learner
$(S, r) \mapsto \mathcal{L}_{K, y_0}[A](\pi_{n, m}(S), r)$ for $n \le m$ when $A$ satisfies the
$(\alpha, \beta)$-differential privacy hypotheses on $n$ samples. -/
theorem IsDifferentiallyPrivate.isUniversallyReplicable_prefixDataset
    {m : ℕ} (hnm : n ≤ m) {A : (Fin n → Z) → Measure Y} {α β ρ : ℝ}
    (hDP : IsDifferentiallyPrivate A α β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hProb : ∀ S, IsProbabilityMeasure (A S))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y})) (y₀ : Y) (K : ℕ)
    (hρ : (Real.exp (n * α) - 1) + (Fintype.card Y : ℝ) * (n * Real.exp (n * α) * β) ≤ ρ) :
    IsUniversallyReplicable
      (fun (S : Fin m → Z) r ↦ privacyToReplicabilityLearner A y₀ K (prefixDataset hnm S) r)
      (correlatedSeedMeasure Y K) ρ := by
  have : Nonempty Y := ⟨y₀⟩
  have hUnivN := IsDifferentiallyPrivate.isUniversallyReplicable hDP hα hβ hProb hMeas y₀ K hρ
  have hmD : MeasurableSet (sampleDisagreementSet (privacyToReplicabilityLearner A y₀ K)) :=
    measurableSet_sampleDisagreementSet_privacyToReplicabilityLearner hMeas y₀ K
  rw [isUniversallyReplicable_iff]
  intro μD hμD
  have : IsProbabilityMeasure μD := hμD
  have hRepN := (isUniversallyReplicable_iff.mp hUnivN) μD hμD
  have hmpSample : MeasurePreserving (prefixDataset hnm) (sampleMeasure μD m)
      (sampleMeasure μD n) :=
    measurePreserving_prefixDataset μD hnm
  have hmpJoint :
      MeasurePreserving
        (Prod.map (Prod.map (prefixDataset hnm) (prefixDataset hnm)) id)
        (((sampleMeasure μD m).prod (sampleMeasure μD m)).prod (correlatedSeedMeasure Y K))
        (((sampleMeasure μD n).prod (sampleMeasure μD n)).prod (correlatedSeedMeasure Y K)) :=
    (hmpSample.prod hmpSample).prod (MeasurePreserving.id (correlatedSeedMeasure Y K))
  rw [isSampleReplicable_iff]
  refine ⟨hRepN.measure_univ_ne_top_sample, hRepN.measure_univ_ne_top_seed, ?_⟩
  have hpre :
      sampleDisagreementSet
          (fun (S : Fin m → Z) r ↦ privacyToReplicabilityLearner A y₀ K (prefixDataset hnm S) r) =
        Prod.map (Prod.map (prefixDataset hnm) (prefixDataset hnm)) id ⁻¹'
          sampleDisagreementSet (privacyToReplicabilityLearner A y₀ K) := by
    ext p
    simp
  rw [hpre, hmpJoint.measureReal_preimage hmD.nullMeasurableSet]
  exact hRepN.measureReal_sampleDisagreementSet_le

/-- Universal conversion from seed-based $(\alpha, \beta)$-differential privacy
(`IsSeedDifferentiallyPrivate`) to universal $n$-sample $\rho$-replicability via the pushforward
learning rule $S \mapsto (\mu_R)_*(A_{\mathrm{seed}}(S))$. -/
theorem IsSeedDifferentiallyPrivate.isUniversallyReplicable
    {R : Type*} [MeasurableSpace R] {A : (Fin n → Z) → R → Y} {μR : Measure R}
    {α β ρ : ℝ} (hSeed : IsSeedDifferentiallyPrivate A μR α β)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hProb : ∀ S, IsProbabilityMeasure (μR.map (A S)))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (μR.map (A S)).real {y}))
    (y₀ : Y) (K : ℕ)
    (hρ : (Real.exp (n * α) - 1) + (Fintype.card Y : ℝ) * (n * Real.exp (n * α) * β) ≤ ρ) :
    IsUniversallyReplicable
      (privacyToReplicabilityLearner (fun S ↦ μR.map (A S)) y₀ K)
      (correlatedSeedMeasure Y K) ρ :=
  IsDifferentiallyPrivate.isUniversallyReplicable
    ((isSeedDifferentiallyPrivate_iff A μR α β).mp hSeed) hα hβ hProb hMeas y₀ K hρ

end ReplicabilityConversion

/-! ### Statistical failure transfer and finite-horizon existence -/

section FailureTransferAndExistence

/-- Bochner integrability of dataset failure-slice probabilities: if each $A(S)$ is a probability
measure on a finite measurable space $Y$ with measurable singletons, each singleton map
$S \mapsto A(S)(\{y\})$ is measurable, $\mu_D$ is a probability measure on $Z$, and
$F \subseteq Z^n \times Y$ is measurable, then $S \mapsto A(S)(\{y \mid (S, y) \in F\})$ is
integrable with respect to `sampleMeasure μD n`. -/
@[fun_prop]
theorem integrable_measureReal_slice {Z Y : Type*} [MeasurableSpace Z] [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {n : ℕ}
    {A : (Fin n → Z) → Measure Y}
    (hProb : ∀ S, IsProbabilityMeasure (A S))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y}))
    (μD : Measure Z) [IsProbabilityMeasure μD]
    {F : Set ((Fin n → Z) × Y)} (hF : MeasurableSet F) :
    Integrable (fun S ↦ (A S).real {y : Y | (S, y) ∈ F}) (sampleMeasure μD n) := by
  cases nonempty_fintype Y
  let ins : Y → (Fin n → Z) → (Fin n → Z) × Y := fun y S ↦ (S, y)
  have hEq :
      (fun S ↦ (A S).real {y : Y | (S, y) ∈ F}) =
        fun S ↦ ∑ y : Y, (ins y ⁻¹' F).indicator (fun S' ↦ (A S').real {y}) S := by
    ext S
    have : IsProbabilityMeasure (A S) := hProb S
    rw [measureReal_eq_sum_singleton (A S) {y : Y | (S, y) ∈ F}]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : (S, y) ∈ F <;> simp [ins, hy]
  rw [hEq]
  refine integrable_finsetSum Finset.univ fun y _ ↦ ?_
  have hmSy : MeasurableSet (ins y ⁻¹' F) := (measurable_id.prodMk measurable_const) hF
  refine Integrable.of_bound ((hMeas y).indicator hmSy).aestronglyMeasurable 1
    (ae_of_all _ fun S ↦ ?_)
  have : IsProbabilityMeasure (A S) := hProb S
  rw [Real.norm_eq_abs]
  by_cases hmem : S ∈ ins y ⁻¹' F
  · simp only [Set.indicator_of_mem hmem, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · simp [Set.indicator_of_notMem hmem]

variable {Z Y : Type*} [MeasurableSpace Z] [Fintype Y] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] {n : ℕ}

/-- Statistical failure transfer for measurable relations $F \subseteq Z^n \times Y$: under
`sampleMeasure μD n` paired with `correlatedSeedMeasure Y K`, the real probability that
$(S, \mathcal{L}_{K, y_0}[A](S, r)) \in F$ is at most
$\int_S A(S)(F_S)\, d\mu_D^{\otimes n}(S) + (1 - |Y|^{-1})^K$. -/
theorem measureReal_prod_mem_privacyToReplicabilityLearner_slice_le
    {A : (Fin n → Z) → Measure Y} (hProb : ∀ S, IsProbabilityMeasure (A S))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y}))
    (y₀ : Y) (K : ℕ) (μD : Measure Z) [IsProbabilityMeasure μD]
    {F : Set ((Fin n → Z) × Y)} (hF : MeasurableSet F) :
    ((sampleMeasure μD n).prod (correlatedSeedMeasure Y K)).real
        {p : (Fin n → Z) × (Fin K → Y × ℝ) |
          (p.1, privacyToReplicabilityLearner A y₀ K p.1 p.2) ∈ F} ≤
      (∫ S, (A S).real {y : Y | (S, y) ∈ F} ∂sampleMeasure μD n) +
        (1 - (Fintype.card Y : ℝ)⁻¹) ^ K := by
  have : Nonempty Y := ⟨y₀⟩
  let μS := sampleMeasure μD n
  let ν := correlatedSeedMeasure Y K
  let E : Set ((Fin n → Z) × (Fin K → Y × ℝ)) :=
    {p | (p.1, privacyToReplicabilityLearner A y₀ K p.1 p.2) ∈ F}
  -- Step 1: measurability and integrability of the failure slice
  have hmE : MeasurableSet E :=
    (measurable_fst.prodMk (measurable_privacyToReplicabilityLearner_uncurry hMeas y₀ K)) hF
  have hint : Integrable (fun S ↦ (A S).real {y : Y | (S, y) ∈ F}) μS :=
    integrable_measureReal_slice hProb hMeas μD hF
  have hc : 0 ≤ (1 - (Fintype.card Y : ℝ)⁻¹) ^ K :=
    pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨y₀⟩)))) K
  -- Step 2: fiberwise seed-measure bound integrated via Tonelli (`Measure.prod_apply`)
  have hpoint (S : Fin n → Z) :
      ν (Prod.mk S ⁻¹' E) ≤
        ENNReal.ofReal ((A S).real {y : Y | (S, y) ∈ F}) +
          ENNReal.ofReal ((1 - (Fintype.card Y : ℝ)⁻¹) ^ K) := by
    have : IsProbabilityMeasure (A S) := hProb S
    have hfib : ν.real (Prod.mk S ⁻¹' E) ≤
        (A S).real {y : Y | (S, y) ∈ F} + (1 - (Fintype.card Y : ℝ)⁻¹) ^ K :=
      correlatedSeedMeasure_real_mem_privacyToReplicabilityLearner_le A y₀ K S {y : Y | (S, y) ∈ F}
    rw [← ENNReal.ofReal_add measureReal_nonneg hc, ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal hfib
  have hprod :
      (μS.prod ν) E ≤
        ENNReal.ofReal (∫ S, (A S).real {y : Y | (S, y) ∈ F} ∂μS) +
          ENNReal.ofReal ((1 - (Fintype.card Y : ℝ)⁻¹) ^ K) := by
    rw [Measure.prod_apply hmE]
    calc
      ∫⁻ S, ν (Prod.mk S ⁻¹' E) ∂μS
        ≤ ∫⁻ S, (ENNReal.ofReal ((A S).real {y : Y | (S, y) ∈ F}) +
            ENNReal.ofReal ((1 - (Fintype.card Y : ℝ)⁻¹) ^ K)) ∂μS := lintegral_mono hpoint
      _ = (∫⁻ S, ENNReal.ofReal ((A S).real {y : Y | (S, y) ∈ F}) ∂μS) +
            ∫⁻ _, ENNReal.ofReal ((1 - (Fintype.card Y : ℝ)⁻¹) ^ K) ∂μS :=
            lintegral_add_right _ measurable_const
      _ = ENNReal.ofReal (∫ S, (A S).real {y : Y | (S, y) ∈ F} ∂μS) +
            ENNReal.ofReal ((1 - (Fintype.card Y : ℝ)⁻¹) ^ K) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
              lintegral_const, measure_univ, mul_one]
  -- Step 3: convert the product-measure bound back to `ℝ`
  have hintNonneg : 0 ≤ ∫ S, (A S).real {y : Y | (S, y) ∈ F} ∂μS :=
    integral_nonneg fun _ ↦ measureReal_nonneg
  rw [← ENNReal.ofReal_add hintNonneg hc] at hprod
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hintNonneg hc) hprod

/-- Joint sample-seed failure bound for a dataset-independent subset $B \subseteq Y$ with exact
$(1 - |Y|^{-1})^K$ rejection tail. -/
theorem measureReal_prod_mem_privacyToReplicabilityLearner_le
    {A : (Fin n → Z) → Measure Y} (hProb : ∀ S, IsProbabilityMeasure (A S))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y}))
    (y₀ : Y) (K : ℕ) (μD : Measure Z) [IsProbabilityMeasure μD] (B : Set Y) :
    ((sampleMeasure μD n).prod (correlatedSeedMeasure Y K)).real
        {p : (Fin n → Z) × (Fin K → Y × ℝ) |
          privacyToReplicabilityLearner A y₀ K p.1 p.2 ∈ B} ≤
      (∫ S, (A S).real B ∂sampleMeasure μD n) + (1 - (Fintype.card Y : ℝ)⁻¹) ^ K := by
  have hF : MeasurableSet ((Set.univ : Set (Fin n → Z)) ×ˢ B) :=
    MeasurableSet.univ.prod B.toFinite.measurableSet
  simpa using measureReal_prod_mem_privacyToReplicabilityLearner_slice_le hProb hMeas y₀ K μD hF

/-- Joint sample-seed failure bound for a subset $B \subseteq Y$ under a dart-slack bound
$(1 - |Y|^{-1})^K \le \delta_{\mathrm{dart}}$. -/
theorem measureReal_prod_mem_privacyToReplicabilityLearner_le_add
    {A : (Fin n → Z) → Measure Y} (hProb : ∀ S, IsProbabilityMeasure (A S))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y}))
    (y₀ : Y) (K : ℕ) (μD : Measure Z) [IsProbabilityMeasure μD] (B : Set Y)
    {δ : ℝ} (hδ : (1 - (Fintype.card Y : ℝ)⁻¹) ^ K ≤ δ) :
    ((sampleMeasure μD n).prod (correlatedSeedMeasure Y K)).real
        {p : (Fin n → Z) × (Fin K → Y × ℝ) |
          privacyToReplicabilityLearner A y₀ K p.1 p.2 ∈ B} ≤
      (∫ S, (A S).real B ∂sampleMeasure μD n) + δ :=
  (measureReal_prod_mem_privacyToReplicabilityLearner_le hProb hMeas y₀ K μD B).trans
    (add_le_add le_rfl hδ)

/-- Prefix-learner statistical failure bound on $m \ge n$ samples in integral form. -/
theorem measureReal_prod_mem_privacyToReplicabilityLearner_prefix_le_integral
    {m : ℕ} (hnm : n ≤ m) {A : (Fin n → Z) → Measure Y}
    (hProb : ∀ S, IsProbabilityMeasure (A S))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y}))
    (y₀ : Y) (K : ℕ) (μD : Measure Z) [IsProbabilityMeasure μD] (B : Set Y) :
    ((sampleMeasure μD m).prod (correlatedSeedMeasure Y K)).real
        {p : (Fin m → Z) × (Fin K → Y × ℝ) |
          privacyToReplicabilityLearner A y₀ K (prefixDataset hnm p.1) p.2 ∈ B} ≤
      (∫ S, (A S).real B ∂sampleMeasure μD n) + (1 - (Fintype.card Y : ℝ)⁻¹) ^ K := by
  have : Nonempty Y := ⟨y₀⟩
  have hmEn :
      MeasurableSet {p : (Fin n → Z) × (Fin K → Y × ℝ) |
        privacyToReplicabilityLearner A y₀ K p.1 p.2 ∈ B} :=
    (measurable_privacyToReplicabilityLearner_uncurry hMeas y₀ K) B.toFinite.measurableSet
  have hmp :
      MeasurePreserving (Prod.map (prefixDataset hnm) id)
        ((sampleMeasure μD m).prod (correlatedSeedMeasure Y K))
        ((sampleMeasure μD n).prod (correlatedSeedMeasure Y K)) :=
    (measurePreserving_prefixDataset μD hnm).prod (MeasurePreserving.id (correlatedSeedMeasure Y K))
  have hpre :
      {p : (Fin m → Z) × (Fin K → Y × ℝ) |
          privacyToReplicabilityLearner A y₀ K (prefixDataset hnm p.1) p.2 ∈ B} =
        Prod.map (prefixDataset hnm) id ⁻¹'
          {p : (Fin n → Z) × (Fin K → Y × ℝ) |
            privacyToReplicabilityLearner A y₀ K p.1 p.2 ∈ B} := rfl
  rw [hpre, hmp.measureReal_preimage hmEn.nullMeasurableSet]
  exact measureReal_prod_mem_privacyToReplicabilityLearner_le hProb hMeas y₀ K μD B

/-- Prefix-learner statistical failure bound on $m \ge n$ samples when the $n$-sample expected
failure probability is at most $\delta_0$. -/
theorem measureReal_prod_mem_privacyToReplicabilityLearner_prefix_le
    {m : ℕ} (hnm : n ≤ m) {A : (Fin n → Z) → Measure Y}
    (hProb : ∀ S, IsProbabilityMeasure (A S))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y}))
    (y₀ : Y) (K : ℕ) (μD : Measure Z) [IsProbabilityMeasure μD] (B : Set Y)
    {δ₀ : ℝ} (hδ₀ : (∫ S, (A S).real B ∂sampleMeasure μD n) ≤ δ₀) :
    ((sampleMeasure μD m).prod (correlatedSeedMeasure Y K)).real
        {p : (Fin m → Z) × (Fin K → Y × ℝ) |
          privacyToReplicabilityLearner A y₀ K (prefixDataset hnm p.1) p.2 ∈ B} ≤
      δ₀ + (1 - (Fintype.card Y : ℝ)⁻¹) ^ K :=
  (measureReal_prod_mem_privacyToReplicabilityLearner_prefix_le_integral
    hnm hProb hMeas y₀ K μD B).trans (add_le_add hδ₀ le_rfl)

/-- Finite-horizon existence: for any $(\alpha, \beta)$-differentially private probability-measure
rule $A$ ($\alpha, \beta \ge 0$) with measurable singleton maps satisfying
$(e^{n \alpha} - 1) + |Y| n e^{n \alpha} \beta \le \rho$, and for every
$\delta_{\mathrm{dart}} > 0$, there exists a finite dart horizon $K \in \mathbb{N}$ such that
`privacyToReplicabilityLearner A y₀ K` is universally $n$-sample $\rho$-replicable and satisfies
the additive $\delta_{\mathrm{dart}}$ failure bound simultaneously across all probability measures
$\mu_D$ on $Z$ and all subsets $B \subseteq Y$. -/
theorem IsDifferentiallyPrivate.exists_horizon_isUniversallyReplicable_and_mem_le
    {A : (Fin n → Z) → Measure Y} {α β ρ δ : ℝ}
    (hDP : IsDifferentiallyPrivate A α β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hProb : ∀ S, IsProbabilityMeasure (A S))
    (hMeas : ∀ y : Y, Measurable (fun S ↦ (A S).real {y})) (y₀ : Y)
    (hρ : (Real.exp (n * α) - 1) + (Fintype.card Y : ℝ) * (n * Real.exp (n * α) * β) ≤ ρ)
    (hδ : 0 < δ) :
    ∃ K : ℕ,
      IsUniversallyReplicable (privacyToReplicabilityLearner A y₀ K)
        (correlatedSeedMeasure Y K) ρ ∧
      ∀ (μD : Measure Z) [IsProbabilityMeasure μD] (B : Set Y),
        ((sampleMeasure μD n).prod (correlatedSeedMeasure Y K)).real
          {p : (Fin n → Z) × (Fin K → Y × ℝ) |
            privacyToReplicabilityLearner A y₀ K p.1 p.2 ∈ B} ≤
          (∫ S, (A S).real B ∂sampleMeasure μD n) + δ := by
  have : Nonempty Y := ⟨y₀⟩
  have hcardPos : (0 : ℝ) < Fintype.card Y := by
    exact_mod_cast Fintype.card_pos
  have hlt1 : 1 - (Fintype.card Y : ℝ)⁻¹ < 1 := by
    linarith [inv_pos.mpr hcardPos]
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ hlt1
  refine ⟨K,
    IsDifferentiallyPrivate.isUniversallyReplicable hDP hα hβ hProb hMeas y₀ K hρ,
    fun μD _ B ↦
      measureReal_prod_mem_privacyToReplicabilityLearner_le_add hProb hMeas y₀ K μD B hK.le⟩

end FailureTransferAndExistence

/-! ### Sharpness counterexamples on `Bool` -/

section SharpnessBool

/-- Under the $n$-sample uniform measure on `Bool`, every singleton dataset $\{S\}$ has real
probability $2^{-n}$. -/
@[grind =]
theorem sampleMeasure_uniformDiscreteMeasure_bool_real_singleton
    (n : ℕ) (S : Fin n → Bool) :
    (sampleMeasure (uniformDiscreteMeasure Bool) n).real {S} = (2 : ℝ)⁻¹ ^ n := by
  rw [sampleMeasure_real_singleton]
  simp [uniformDiscreteMeasure_real_singleton]

/-- The empirical Dirac rule $A_{\mathrm{emp}}(S) := \delta_{S(0)}$ on $2$-sample Boolean datasets
is $(0, 1)$-differentially private. -/
theorem isDifferentiallyPrivate_dirac_eval_zero_bool :
    IsDifferentiallyPrivate (fun S : Fin 2 → Bool ↦ Measure.dirac (S 0)) 0 1 :=
  isDifferentiallyPrivate_zero_one fun _ ↦ inferInstance

/-- Sharpness of the nontrivial privacy requirement in replicability conversion: although
$A_{\mathrm{emp}}(S) = \delta_{S(0)}$ is $2$-sample $(0, 1)$-differentially private, its $1$-dart
converted learner with fallback `false` is not universally $2$-sample $0$-replicable under
`correlatedSeedMeasure Bool 1`. -/
theorem not_isUniversallyReplicable_privacyToReplicabilityLearner_dirac_eval_zero :
    ¬ IsUniversallyReplicable
        (privacyToReplicabilityLearner
          (fun S : Fin 2 → Bool ↦ Measure.dirac (S 0)) false 1)
        (correlatedSeedMeasure Bool 1) 0 := by
  let Aemp : (Fin 2 → Bool) → Measure Bool := fun S ↦ Measure.dirac (S 0)
  let μD := uniformDiscreteMeasure Bool
  let ν := correlatedSeedMeasure Bool 1
  let joint := ((sampleMeasure μD 2).prod (sampleMeasure μD 2)).prod ν
  let S₁ : Fin 2 → Bool := fun _ ↦ true
  let S₀ : Fin 2 → Bool := fun _ ↦ false
  let Eseed : Set (Fin 1 → Bool × ℝ) :=
    {r | (r 0).1 = true ∧ 0 < (r 0).2 ∧ (r 0).2 ≤ 1}
  let E : Set (((Fin 2 → Bool) × (Fin 2 → Bool)) × (Fin 1 → Bool × ℝ)) :=
    (({S₁} : Set (Fin 2 → Bool)) ×ˢ ({S₀} : Set (Fin 2 → Bool))) ×ˢ Eseed
  intro hUniv
  have hRep := (isUniversallyReplicable_iff.mp hUniv) μD inferInstance
  -- Step 1: embed `{S₁} × {S₀} × Eseed` into the disagreement set
  have hSub : E ⊆ sampleDisagreementSet (privacyToReplicabilityLearner Aemp false 1) := by
    rintro ⟨⟨S, S'⟩, r⟩ ⟨⟨hS, hS'⟩, hr1, hr0, hrle⟩
    rw [Set.mem_singleton_iff] at hS hS'
    subst hS hS'
    rw [mem_sampleDisagreementSet_iff]
    change privacyToReplicabilityLearner Aemp false 1 S₁ r ≠
      privacyToReplicabilityLearner Aemp false 1 S₀ r
    change (r 0).1 = true at hr1
    change 0 < (r 0).2 at hr0
    change (r 0).2 ≤ 1 at hrle
    rw [privacyToReplicabilityLearner_apply, privacyToReplicabilityLearner_apply]
    have hacc : (r 0).2 ≤ (Aemp S₁).real {(r 0).1} := by
      have h1 : (Aemp S₁).real {(r 0).1} = 1 := by simp [Aemp, S₁, hr1]
      linarith
    have hrej : (Aemp S₀).real {(r 0).1} < (r 0).2 := by
      have h0 : (Aemp S₀).real {(r 0).1} = 0 := by simp [Aemp, S₀, hr1]
      linarith
    rw [correlatedSampler_succ_of_le false hacc, correlatedSampler_succ_of_lt false hrej,
      correlatedSampler_zero, hr1]
    decide
  -- Step 2: evaluate the `1`-dart seed event measure `1 / 2`
  have hSeed : ν.real Eseed = 1 / 2 := by
    let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ Bool × ℝ) 0
    have hEeq : Eseed =
        e₀ ⁻¹' ((({true} : Set Bool) ×ˢ Set.Ioc (0 : ℝ) 1) ×ˢ Set.univ) := by
      ext r
      have he1 : (e₀ r).1 = r 0 := rfl
      simp [Eseed, Set.mem_Ioc, he1]
    rw [hEeq, correlatedSeedMeasure_real_piFinSuccAbove_preimage, measureReal_prod_prod,
      probReal_univ, mul_one, dartMeasure_def, measureReal_prod_prod,
      uniformDiscreteMeasure_real_singleton,
      volume_restrict_Icc_zero_one_real_Ioc (le_refl 0) (le_refl 1)]
    norm_num
  -- Step 3: conclude positive disagreement mass on the joint product space
  have hPos : 0 < joint.real E := by
    dsimp only [joint, E, μD]
    rw [measureReal_prod_prod, measureReal_prod_prod,
      sampleMeasure_uniformDiscreteMeasure_bool_real_singleton 2 S₁,
      sampleMeasure_uniformDiscreteMeasure_bool_real_singleton 2 S₀, hSeed]
    norm_num
  linarith [measureReal_mono (μ := joint) hSub, hRep.measureReal_sampleDisagreementSet_le]

/-- The constant Dirac rule $A_{\mathrm{const}}(S) := \delta_{\mathrm{true}}$ on $2$-sample Boolean
datasets is $(0, 0)$-differentially private. -/
theorem isDifferentiallyPrivate_const_dirac_true_bool :
    IsDifferentiallyPrivate (fun _ : Fin 2 → Bool ↦ Measure.dirac true) 0 0 :=
  isDifferentiallyPrivate_const (Measure.dirac true)

/-- The constant Dirac rule $A_{\mathrm{const}}(S) := \delta_{\mathrm{true}}$ assigns real mass $0$
to `{false}` for every dataset $S \in \mathrm{Bool}^2$. -/
theorem measureReal_const_dirac_true_singleton_false_bool :
    ∀ S : Fin 2 → Bool, ((fun _ : Fin 2 → Bool ↦ Measure.dirac true) S).real {false} = 0 :=
  fun _ ↦ by simp

/-- Sharpness of the $(1 - |Y|^{-1})^K$ accuracy slack at $K = 0$: although $S \mapsto
\delta_{\mathrm{true}}$ is $(0, 0)$-differentially private and assigns mass $0$ to `{false}`, its
$0$-dart converted learner with fallback `false` lands in `{false}` with joint real probability $1$
under `sampleMeasure (uniformDiscreteMeasure Bool) 2` and `correlatedSeedMeasure Bool 0`. -/
theorem measureReal_prod_privacyToReplicabilityLearner_const_dirac_true_zero :
    ((sampleMeasure (uniformDiscreteMeasure Bool) 2).prod (correlatedSeedMeasure Bool 0)).real
      {p : (Fin 2 → Bool) × (Fin 0 → Bool × ℝ) |
        privacyToReplicabilityLearner (fun _ : Fin 2 → Bool ↦ Measure.dirac true)
          false 0 p.1 p.2 ∈ ({false} : Set Bool)} = 1 := by
  have hset :
      {p : (Fin 2 → Bool) × (Fin 0 → Bool × ℝ) |
        privacyToReplicabilityLearner (fun _ : Fin 2 → Bool ↦ Measure.dirac true)
          false 0 p.1 p.2 ∈ ({false} : Set Bool)} = Set.univ := by
    ext p
    simp
  rw [hset, probReal_univ]

end SharpnessBool

end PaperLib.InformationTheory
