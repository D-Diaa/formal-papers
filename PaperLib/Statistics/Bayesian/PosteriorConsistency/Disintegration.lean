module

public import PaperLib.Statistics.Bayesian.PosteriorConsistency.Basic
public import Mathlib.Probability.Kernel.Posterior

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Bayesian Posterior Disintegration, Predictive Densities, and Parameter Recovery

Measure-theoretic Bayesian disintegration, dominated predictive Radon–Nikodym densities,
pullback conditional-expectation representations, and consistent Borel parameter recovery under
identifiability on standard Borel parameter spaces:

1. **Bayesian posterior and posterior predictive kernels**:
   single-observation, finite-sample, and countable-sample Bayesian posterior and posterior
   predictive Markov kernels (`PaperLib.ProbabilityTheory.posteriorPredictiveKernel`,
   `PaperLib.ProbabilityTheory.samplePosteriorKernel`,
   `PaperLib.ProbabilityTheory.infinitePosteriorKernel`,
   `PaperLib.ProbabilityTheory.samplePosteriorPredictiveKernel`,
   `PaperLib.ProbabilityTheory.infinitePosteriorPredictiveKernel`) defined without redundant
   `[Nonempty Θ]` binders under a probability prior `Q`, together with rectangle disintegration
   formulas for `Q ⊗ₘ K`.
2. **Dominated posterior predictive densities**:
   for any dominated finite/Markov kernel `P` with jointly measurable real density `p` against a
   `σ`-finite measure `μ` and any finite/Markov mixing kernel `κ`, the integrated density
   `PaperLib.ProbabilityTheory.posteriorPredictiveDensity κ p y ω = ∫ θ, p θ ω ∂(κ y)` is jointly
   measurable, slice-integrable `μ`-almost everywhere, integrates over measurable events to
   `((P ∘ₖ κ) y).real`, and agrees `μ`-almost everywhere with the real Radon–Nikodym derivative of
   `(P ∘ₖ κ) y`.
3. **Posterior kernel uniqueness and pullback conditional expectations**:
   almost-everywhere uniqueness of posterior kernels from rectangle integrals
   (`PaperLib.ProbabilityTheory.ae_eq_posterior_of_forall_prod_eq` and
   `PaperLib.ProbabilityTheory.kernel_ae_eq_of_forall_setLIntegral_prod_eq`) and the
   conditional-expectation representation
   `PaperLib.ProbabilityTheory.condExp_fst_comap_snd_ae_eq_integral_posterior` of parameter
   observables `f ∈ L¹(Q)` given a pullback observation `σ`-algebra.
4. **Consistent Borel parameter recovery under identifiability**:
   for any countably generated sample space `Ω` (covering standard Borel sample spaces) and
   nonempty standard Borel parameter space `Θ`, every injective Markov kernel `P : Kernel Θ Ω`
   admits a Borel measurable estimator `θHat : (ℕ → Ω) → Θ` recovering `θ` almost surely under
   `infiniteSampleKernel P θ`
   (`PaperLib.ProbabilityTheory.exists_measurable_ae_eq_of_injective_kernel`), verified on the
   unit-variance Gaussian location family on `(ℝ, volume)`.

## Main declarations

- `PaperLib.ProbabilityTheory.posteriorPredictiveKernel`,
  `PaperLib.ProbabilityTheory.samplePosteriorKernel`,
  `PaperLib.ProbabilityTheory.infinitePosteriorKernel`,
  `PaperLib.ProbabilityTheory.samplePosteriorPredictiveKernel`,
  `PaperLib.ProbabilityTheory.infinitePosteriorPredictiveKernel`,
  `PaperLib.ProbabilityTheory.compProd_apply_prod_eq_setLIntegral_posterior`,
  `PaperLib.ProbabilityTheory.measureReal_compProd_prod_eq_setIntegral_posterior`: Bayesian
  posterior and posterior predictive Markov kernels and rectangle disintegration formulas.
- `PaperLib.ProbabilityTheory.posteriorPredictiveDensity`,
  `PaperLib.ProbabilityTheory.measurable_uncurry_posteriorPredictiveDensity`,
  `PaperLib.ProbabilityTheory.absolutelyContinuous_comp_of_dominated`,
  `PaperLib.ProbabilityTheory.ae_integrable_posteriorPredictiveDensity_slice`,
  `PaperLib.ProbabilityTheory.integrable_posteriorPredictiveDensity`,
  `PaperLib.ProbabilityTheory.measureReal_comp_eq_setIntegral_posteriorPredictiveDensity`,
  `PaperLib.ProbabilityTheory.posteriorPredictiveDensity_ae_eq_toReal_rnDeriv`: Fubini–Tonelli
  predictive density and Radon–Nikodym identification for dominated kernel compositions.
- `PaperLib.ProbabilityTheory.ae_eq_posterior_of_forall_prod_eq`,
  `PaperLib.ProbabilityTheory.kernel_ae_eq_of_forall_setLIntegral_prod_eq`,
  `PaperLib.ProbabilityTheory.map_prodMap_id_compProd`,
  `PaperLib.ProbabilityTheory.map_comp_of_kernel_map_eq`,
  `PaperLib.ProbabilityTheory.integrable_fst_compProd`,
  `PaperLib.ProbabilityTheory.ae_integrable_posterior`,
  `PaperLib.ProbabilityTheory.condExp_fst_comap_snd_ae_eq_integral_posterior`: uniqueness of
  Bayesian posterior kernels and pullback conditional-expectation representation.
- `PaperLib.ProbabilityTheory.exists_measurable_ae_eq_of_injective_kernel`,
  `PaperLib.ProbabilityTheory.exists_measurable_ae_eq_gaussianReal_location`,
  `PaperLib.ProbabilityTheory.samplePosteriorPredictiveKernel_gaussianReal_dominated`: consistent
  Borel parameter recovery for identifiable Markov kernels and Gaussian location benchmarks.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Bayesian posterior and posterior predictive kernels -/

section PosteriorPredictiveKernels

/-- Single-observation Bayesian posterior predictive kernel $P \circ (P^{\dagger} Q)$ on $\Omega$
associated to a finite kernel $P : \mathrm{Kernel}\,\Theta\,\Omega$ and a probability prior $Q$ on
a standard Borel space $\Theta$. -/
noncomputable def posteriorPredictiveKernel {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsFiniteKernel P] : Kernel Ω Ω :=
  let _ := nonempty_of_isProbabilityMeasure Q
  P ∘ₖ P†Q

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.posteriorPredictiveKernel`. -/
theorem posteriorPredictiveKernel_def {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsFiniteKernel P] :
    posteriorPredictiveKernel P Q =
      (let _ := nonempty_of_isProbabilityMeasure Q; P ∘ₖ P†Q) := by
  rfl

@[simp, grind =]
theorem posteriorPredictiveKernel_apply {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsFiniteKernel P] (ω : Ω) :
    posteriorPredictiveKernel P Q ω =
      (let _ := nonempty_of_isProbabilityMeasure Q; (P ∘ₖ P†Q) ω) := by
  rfl

/-- Evaluating `posteriorPredictiveKernel P Q ω` on a measurable event $A \subseteq \Omega$
integrates $\theta \mapsto P_\theta(A)$ against the Bayesian posterior $(P^{\dagger} Q)_\omega$. -/
theorem posteriorPredictiveKernel_apply' {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsFiniteKernel P]
    (ω : Ω) {A : Set Ω} (hA : MeasurableSet A) :
    ((posteriorPredictiveKernel P Q) ω) A =
      ∫⁻ θ, P θ A ∂((let _ := nonempty_of_isProbabilityMeasure Q; P†Q) ω) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  exact Kernel.comp_apply' P (P†Q) ω hA

/-- Real-valued event evaluation of `posteriorPredictiveKernel P Q ω` as a Bochner integral of
$\theta \mapsto P_\theta(A)$ against $(P^{\dagger} Q)_\omega$. -/
theorem measureReal_posteriorPredictiveKernel_apply {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsFiniteKernel P]
    (ω : Ω) {A : Set Ω} (hA : MeasurableSet A) :
    ((posteriorPredictiveKernel P Q) ω).real A =
      ∫ θ, (P θ).real A ∂((let _ := nonempty_of_isProbabilityMeasure Q; P†Q) ω) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  dsimp only
  simp_rw [measureReal_def]
  rw [posteriorPredictiveKernel_apply' P Q ω hA,
    ← integral_toReal (P.measurable_coe hA).aemeasurable
      (ae_of_all _ fun θ ↦ measure_lt_top (P θ) A)]

/-- `posteriorPredictiveKernel P Q` is a finite kernel whenever `P` is a finite kernel. -/
instance instIsFiniteKernelPosteriorPredictiveKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsFiniteKernel P] :
    IsFiniteKernel (posteriorPredictiveKernel P Q) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  rw [posteriorPredictiveKernel_def]
  infer_instance

/-- `posteriorPredictiveKernel P Q` is a Markov kernel whenever `P` is a Markov kernel. -/
instance instIsMarkovKernelPosteriorPredictiveKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    IsMarkovKernel (posteriorPredictiveKernel P Q) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  rw [posteriorPredictiveKernel_def]
  infer_instance

/-- Finite-sample Bayesian posterior Markov kernel $((P^{(n)})^{\dagger} Q) :
\mathrm{Kernel}\,(\mathrm{Fin}\,n \to \Omega)\,\Theta$ given $n$ i.i.d. observations from $P$ under
prior $Q$. -/
noncomputable def samplePosteriorKernel {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] (n : ℕ) :
    Kernel (Fin n → Ω) Θ :=
  let _ := nonempty_of_isProbabilityMeasure Q
  (iidSampleKernel P n)†Q

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.samplePosteriorKernel`. -/
theorem samplePosteriorKernel_def {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] (n : ℕ) :
    samplePosteriorKernel P Q n =
      (let _ := nonempty_of_isProbabilityMeasure Q; (iidSampleKernel P n)†Q) := by
  rfl

@[simp, grind =]
theorem samplePosteriorKernel_apply {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P]
    (n : ℕ) (x : Fin n → Ω) :
    samplePosteriorKernel P Q n x =
      (let _ := nonempty_of_isProbabilityMeasure Q; ((iidSampleKernel P n)†Q) x) := by
  rfl

/-- `samplePosteriorKernel P Q n` is a Markov kernel. -/
instance instIsMarkovKernelSamplePosteriorKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] (n : ℕ) :
    IsMarkovKernel (samplePosteriorKernel P Q n) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  rw [samplePosteriorKernel_def]
  infer_instance

/-- Infinite-sample Bayesian posterior Markov kernel $((P^{\mathbb{N}})^{\dagger} Q) :
\mathrm{Kernel}\,(\mathbb{N} \to \Omega)\,\Theta$ given a countable i.i.d. sample path from $P$
under prior $Q$. -/
noncomputable def infinitePosteriorKernel {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    Kernel (ℕ → Ω) Θ :=
  let _ := nonempty_of_isProbabilityMeasure Q
  (infiniteSampleKernel P)†Q

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infinitePosteriorKernel`. -/
theorem infinitePosteriorKernel_def {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    infinitePosteriorKernel P Q =
      (let _ := nonempty_of_isProbabilityMeasure Q; (infiniteSampleKernel P)†Q) := by
  rfl

@[simp, grind =]
theorem infinitePosteriorKernel_apply {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] (ω : ℕ → Ω) :
    infinitePosteriorKernel P Q ω =
      (let _ := nonempty_of_isProbabilityMeasure Q; ((infiniteSampleKernel P)†Q) ω) := by
  rfl

/-- `infinitePosteriorKernel P Q` is a Markov kernel. -/
instance instIsMarkovKernelInfinitePosteriorKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    IsMarkovKernel (infinitePosteriorKernel P Q) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  rw [infinitePosteriorKernel_def]
  infer_instance

/-- Finite-sample Bayesian posterior predictive Markov kernel
$P \circ ((P^{(n)})^{\dagger} Q) : \mathrm{Kernel}\,(\mathrm{Fin}\,n \to \Omega)\,\Omega$. -/
noncomputable def samplePosteriorPredictiveKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] (n : ℕ) :
    Kernel (Fin n → Ω) Ω :=
  P ∘ₖ samplePosteriorKernel P Q n

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.samplePosteriorPredictiveKernel`. -/
theorem samplePosteriorPredictiveKernel_def {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] (n : ℕ) :
    samplePosteriorPredictiveKernel P Q n = P ∘ₖ samplePosteriorKernel P Q n := by
  rfl

@[simp, grind =]
theorem samplePosteriorPredictiveKernel_apply {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P]
    (n : ℕ) (x : Fin n → Ω) :
    samplePosteriorPredictiveKernel P Q n x = (P ∘ₖ samplePosteriorKernel P Q n) x := by
  rfl

/-- Event evaluation of `samplePosteriorPredictiveKernel P Q n x` on a measurable set $A$. -/
theorem samplePosteriorPredictiveKernel_apply' {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P]
    (n : ℕ) (x : Fin n → Ω) {A : Set Ω} (hA : MeasurableSet A) :
    ((samplePosteriorPredictiveKernel P Q n) x) A =
      ∫⁻ θ, P θ A ∂(samplePosteriorKernel P Q n x) :=
  Kernel.comp_apply' P (samplePosteriorKernel P Q n) x hA

/-- Real-valued event evaluation of `samplePosteriorPredictiveKernel P Q n x` as a Bochner integral
against `samplePosteriorKernel P Q n x`. -/
theorem measureReal_samplePosteriorPredictiveKernel_apply {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P]
    (n : ℕ) (x : Fin n → Ω) {A : Set Ω} (hA : MeasurableSet A) :
    ((samplePosteriorPredictiveKernel P Q n) x).real A =
      ∫ θ, (P θ).real A ∂(samplePosteriorKernel P Q n x) := by
  simp_rw [measureReal_def]
  rw [samplePosteriorPredictiveKernel_apply' P Q n x hA,
    ← integral_toReal (P.measurable_coe hA).aemeasurable
      (ae_of_all _ fun θ ↦ measure_lt_top (P θ) A)]

/-- `samplePosteriorPredictiveKernel P Q n` is a Markov kernel. -/
instance instIsMarkovKernelSamplePosteriorPredictiveKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] (n : ℕ) :
    IsMarkovKernel (samplePosteriorPredictiveKernel P Q n) := by
  rw [samplePosteriorPredictiveKernel_def]
  infer_instance

/-- Infinite-sample Bayesian posterior predictive Markov kernel
$P \circ ((P^{\mathbb{N}})^{\dagger} Q) : \mathrm{Kernel}\,(\mathbb{N} \to \Omega)\,\Omega$. -/
noncomputable def infinitePosteriorPredictiveKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    Kernel (ℕ → Ω) Ω :=
  P ∘ₖ infinitePosteriorKernel P Q

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infinitePosteriorPredictiveKernel`. -/
theorem infinitePosteriorPredictiveKernel_def {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    infinitePosteriorPredictiveKernel P Q = P ∘ₖ infinitePosteriorKernel P Q := by
  rfl

@[simp, grind =]
theorem infinitePosteriorPredictiveKernel_apply {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] (ω : ℕ → Ω) :
    infinitePosteriorPredictiveKernel P Q ω = (P ∘ₖ infinitePosteriorKernel P Q) ω := by
  rfl

/-- Event evaluation of `infinitePosteriorPredictiveKernel P Q ω` on a measurable set $A$. -/
theorem infinitePosteriorPredictiveKernel_apply' {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P]
    (ω : ℕ → Ω) {A : Set Ω} (hA : MeasurableSet A) :
    ((infinitePosteriorPredictiveKernel P Q) ω) A =
      ∫⁻ θ, P θ A ∂(infinitePosteriorKernel P Q ω) :=
  Kernel.comp_apply' P (infinitePosteriorKernel P Q) ω hA

/-- Real-valued event evaluation of `infinitePosteriorPredictiveKernel P Q ω` as a Bochner integral
against `infinitePosteriorKernel P Q ω`. -/
theorem measureReal_infinitePosteriorPredictiveKernel_apply {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P]
    (ω : ℕ → Ω) {A : Set Ω} (hA : MeasurableSet A) :
    ((infinitePosteriorPredictiveKernel P Q) ω).real A =
      ∫ θ, (P θ).real A ∂(infinitePosteriorKernel P Q ω) := by
  simp_rw [measureReal_def]
  rw [infinitePosteriorPredictiveKernel_apply' P Q ω hA,
    ← integral_toReal (P.measurable_coe hA).aemeasurable
      (ae_of_all _ fun θ ↦ measure_lt_top (P θ) A)]

/-- `infinitePosteriorPredictiveKernel P Q` is a Markov kernel. -/
instance instIsMarkovKernelInfinitePosteriorPredictiveKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ)
    [StandardBorelSpace Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    IsMarkovKernel (infinitePosteriorPredictiveKernel P Q) := by
  rw [infinitePosteriorPredictiveKernel_def]
  infer_instance

/-- **Rectangle Bayesian disintegration formula**: for a probability prior $Q$ on a standard Borel
space $\Theta$ and a finite kernel $K : \mathrm{Kernel}\,\Theta\,Y$,
$(Q \otimes K)(T \times B) = \int_B (K^{\dagger} Q)_y(T)\,\mathrm{d}(K \circ Q)(y)$ for all
measurable $T \subseteq \Theta$ and $B \subseteq Y$. -/
theorem compProd_apply_prod_eq_setLIntegral_posterior {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] [StandardBorelSpace Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (K : Kernel Θ Y) [IsFiniteKernel K]
    {T : Set Θ} {B : Set Y} (hT : MeasurableSet T) (hB : MeasurableSet B) :
    (Q ⊗ₘ K) (T ×ˢ B) =
      ∫⁻ y in B, ((let _ := nonempty_of_isProbabilityMeasure Q; K†Q) y) T ∂(K ∘ₘ Q) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  have hswap := congrArg (fun ν : Measure (Y × Θ) ↦ ν (B ×ˢ T))
    (compProd_posterior_eq_map_swap (κ := K) (μ := Q))
  rw [Measure.compProd_apply_prod hB hT, Measure.map_apply measurable_swap (hB.prod hT),
    Set.preimage_swap_prod] at hswap
  exact hswap.symm

/-- **Real-valued rectangle Bayesian disintegration formula**: for a probability prior $Q$ on a
standard Borel space $\Theta$ and a finite kernel $K : \mathrm{Kernel}\,\Theta\,Y$,
$(Q \otimes K).\mathrm{real}(T \times B) =
\int_B ((K^{\dagger} Q)_y).\mathrm{real}(T)\,\mathrm{d}(K \circ Q)(y)$. -/
theorem measureReal_compProd_prod_eq_setIntegral_posterior {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] [StandardBorelSpace Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (K : Kernel Θ Y) [IsFiniteKernel K]
    {T : Set Θ} {B : Set Y} (hT : MeasurableSet T) (hB : MeasurableSet B) :
    (Q ⊗ₘ K).real (T ×ˢ B) =
      ∫ y in B, (((let _ := nonempty_of_isProbabilityMeasure Q; K†Q) y).real T) ∂(K ∘ₘ Q) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  dsimp only
  simp_rw [measureReal_def]
  rw [compProd_apply_prod_eq_setLIntegral_posterior Q K hT hB,
    ← integral_toReal ((K†Q).measurable_coe hT).aemeasurable
      (ae_of_all _ fun y ↦ measure_lt_top ((K†Q) y) T)]

end PosteriorPredictiveKernels

/-! ### Dominated predictive densities and Fubini–Tonelli Radon–Nikodym identification -/

section DominatedPredictiveDensity

/-- Integrated predictive density $\hat{p}(y, \omega) = \int_\Theta p_\theta(\omega)\,
\mathrm{d}\kappa_y(\theta)$ induced by a kernel $\kappa : \mathrm{Kernel}\,Y\,\Theta$ and a
parameterized real density $p : \Theta \to \Omega \to \mathbb{R}$. -/
noncomputable def posteriorPredictiveDensity {Y Θ Ω : Type*} [MeasurableSpace Y]
    [MeasurableSpace Θ] (κ : Kernel Y Θ) (p : Θ → Ω → ℝ) (y : Y) (ω : Ω) : ℝ :=
  ∫ θ, p θ ω ∂(κ y)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.posteriorPredictiveDensity`. -/
theorem posteriorPredictiveDensity_def {Y Θ Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (κ : Kernel Y Θ) (p : Θ → Ω → ℝ) :
    posteriorPredictiveDensity κ p = fun y ω ↦ ∫ θ, p θ ω ∂(κ y) := by
  rfl

@[simp, grind =]
theorem posteriorPredictiveDensity_apply {Y Θ Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (κ : Kernel Y Θ) (p : Θ → Ω → ℝ) (y : Y) (ω : Ω) :
    posteriorPredictiveDensity κ p y ω = ∫ θ, p θ ω ∂(κ y) := by
  rfl

/-- If $p : \Theta \times \Omega \to \mathbb{R}$ is jointly measurable and $\kappa :
\mathrm{Kernel}\,Y\,\Theta$ is $s$-finite (in particular, any Markov or finite kernel), then
$(y, \omega) \mapsto \mathrm{posteriorPredictiveDensity}\,\kappa\,p\,y\,\omega$ is jointly
measurable on $Y \times \Omega$. -/
@[fun_prop]
theorem measurable_uncurry_posteriorPredictiveDensity {Y Θ Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace Ω]
    (κ : Kernel Y Θ) [IsSFiniteKernel κ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) :
    Measurable (Function.uncurry (posteriorPredictiveDensity κ p)) := by
  let κ' : Kernel (Y × Ω) Θ := κ.comap Prod.fst measurable_fst
  have hf : StronglyMeasurable (fun u : (Y × Ω) × Θ ↦ p u.2 u.1.2) :=
    (hp_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
  have heq : Function.uncurry (posteriorPredictiveDensity κ p) =
      fun x : Y × Ω ↦ ∫ θ, p θ x.2 ∂(κ' x) :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [heq]
  exact (hf.integral_kernel_prod_right' (κ := κ')).measurable

/-- If every slice $P_\theta$ of $P : \mathrm{Kernel}\,\Theta\,\Omega$ is absolutely continuous with
respect to $\mu$, then every slice $(P \circ \kappa)_y$ of the composed kernel $P \circ \kappa$ is
absolutely continuous with respect to $\mu$. -/
theorem absolutelyContinuous_comp_of_dominated {Y Θ Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace Ω]
    {P : Kernel Θ Ω} (κ : Kernel Y Θ) {μ : Measure Ω}
    (h_ac : ∀ θ, P θ ≪ μ) (y : Y) :
    (P ∘ₖ κ) y ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
  rw [Kernel.comp_apply' P κ y hA]
  simp [fun θ ↦ (h_ac θ) hμA]

private lemma ae_ae_nonneg_of_dominated_rnDeriv {Y Θ Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace Ω]
    {P : Kernel Θ Ω} (κ : Kernel Y Θ) [IsFiniteKernel κ]
    {μ : Measure Ω} [SigmaFinite μ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P θ).rnDeriv μ ω).toReal) (y : Y) :
    ∀ᵐ ω ∂μ, ∀ᵐ θ ∂(κ y), 0 ≤ p θ ω := by
  have hmeas_set : MeasurableSet {z : Ω × Θ | 0 ≤ p z.2 z.1} :=
    measurableSet_le measurable_const (hp_meas.comp measurable_swap)
  rw [Measure.ae_ae_comm (μ := μ) (ν := κ y) hmeas_set]
  exact ae_of_all _ fun θ ↦ (h_rn θ).mono fun ω hω ↦ hω.symm ▸ ENNReal.toReal_nonneg

private lemma ae_lintegral_ofReal_lt_top_of_dominated_rnDeriv {Y Θ Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace Ω]
    {P : Kernel Θ Ω} [IsFiniteKernel P] (κ : Kernel Y Θ) [IsFiniteKernel κ]
    {μ : Measure Ω} [SigmaFinite μ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (h_ac : ∀ θ, P θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P θ).rnDeriv μ ω).toReal) (y : Y) :
    ∀ᵐ ω ∂μ, ∫⁻ θ, ENNReal.ofReal (p θ ω) ∂(κ y) < ∞ := by
  have hmeas_slice : Measurable fun ω ↦ ∫⁻ θ, ENNReal.ofReal (p θ ω) ∂(κ y) :=
    (hp_meas.ennreal_ofReal.comp measurable_swap).lintegral_prod_right'
  refine ae_lt_top hmeas_slice ?_
  have hswap_meas :
      AEMeasurable (Function.uncurry fun ω θ ↦ ENNReal.ofReal (p θ ω)) (μ.prod (κ y)) :=
    (hp_meas.ennreal_ofReal.comp measurable_swap).aemeasurable
  rw [lintegral_lintegral_swap hswap_meas]
  have h_univ : ∀ θ, ∫⁻ ω, ENNReal.ofReal (p θ ω) ∂μ = P θ Set.univ := fun θ ↦ by
    have hwd := congrArg (fun ν : Measure Ω ↦ ν Set.univ)
      (eq_withDensity_of_dominated_rnDeriv (h_ac θ) (h_rn θ))
    simpa [withDensity_apply _ MeasurableSet.univ] using hwd.symm
  simp_rw [h_univ, ← Kernel.comp_apply' P κ y MeasurableSet.univ]
  exact measure_ne_top ((P ∘ₖ κ) y) Set.univ

/-- **Almost-everywhere parameter-slice integrability of dominated densities**: for a
$\sigma$-finite dominating measure $\mu$, a finite kernel $P$ dominated by $\mu$ with jointly
measurable real density $p$, and a finite kernel $\kappa : \mathrm{Kernel}\,Y\,\Theta$, the
parameter slice $\theta \mapsto p_\theta(\omega)$ is $(\kappa_y)$-integrable for $\mu$-almost every
$\omega \in \Omega$. -/
theorem ae_integrable_posteriorPredictiveDensity_slice {Y Θ Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace Ω]
    {P : Kernel Θ Ω} [IsFiniteKernel P] (κ : Kernel Y Θ) [IsFiniteKernel κ]
    {μ : Measure Ω} [SigmaFinite μ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (h_ac : ∀ θ, P θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P θ).rnDeriv μ ω).toReal) (y : Y) :
    ∀ᵐ ω ∂μ, Integrable (fun θ ↦ p θ ω) (κ y) := by
  filter_upwards [ae_ae_nonneg_of_dominated_rnDeriv κ hp_meas h_rn y,
    ae_lintegral_ofReal_lt_top_of_dominated_rnDeriv κ hp_meas h_ac h_rn y] with ω hnn hfin
  refine ⟨(hp_meas.comp measurable_prodMk_right).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun θ ↦ ‖p θ ω‖ₑ) =ᵐ[κ y] fun θ ↦ ENNReal.ofReal (p θ ω) := by
    filter_upwards [hnn] with θ hθ
    rw [Real.eNorm_eq_ofReal hθ]
  rwa [lintegral_congr_ae heq]

private lemma comp_apply_eq_setLIntegral_posteriorPredictiveDensity {Y Θ Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace Ω]
    {P : Kernel Θ Ω} [IsFiniteKernel P] (κ : Kernel Y Θ) [IsFiniteKernel κ]
    {μ : Measure Ω} [SigmaFinite μ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (h_ac : ∀ θ, P θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P θ).rnDeriv μ ω).toReal)
    (y : Y) {A : Set Ω} (hA : MeasurableSet A) :
    ((P ∘ₖ κ) y) A =
      ∫⁻ ω in A, ENNReal.ofReal (posteriorPredictiveDensity κ p y ω) ∂μ := by
  rw [Kernel.comp_apply' P κ y hA]
  have hslice : ∀ θ, P θ A = ∫⁻ ω in A, ENNReal.ofReal (p θ ω) ∂μ := fun θ ↦ by
    have hwd := congrArg (fun ν : Measure Ω ↦ ν A)
      (eq_withDensity_of_dominated_rnDeriv (h_ac θ) (h_rn θ))
    simpa [withDensity_apply _ hA] using hwd
  simp_rw [hslice]
  have hswap_meas :
      AEMeasurable (Function.uncurry fun θ ω ↦ ENNReal.ofReal (p θ ω))
        ((κ y).prod (μ.restrict A)) :=
    hp_meas.ennreal_ofReal.aemeasurable
  rw [lintegral_lintegral_swap hswap_meas]
  refine setLIntegral_congr_fun_ae hA ?_
  filter_upwards [ae_ae_nonneg_of_dominated_rnDeriv κ hp_meas h_rn y,
    ae_integrable_posteriorPredictiveDensity_slice κ hp_meas h_ac h_rn y] with ω hnn hint _
  rw [posteriorPredictiveDensity_apply, ofReal_integral_eq_lintegral_ofReal hint hnn]

/-- Under a $\sigma$-finite dominating measure $\mu$, the integrated predictive density
$\omega \mapsto \mathrm{posteriorPredictiveDensity}\,\kappa\,p\,y\,\omega$ is $\mu$-integrable and
$\mu$-almost-everywhere nonnegative. -/
theorem integrable_posteriorPredictiveDensity {Y Θ Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace Ω]
    {P : Kernel Θ Ω} [IsFiniteKernel P] (κ : Kernel Y Θ) [IsFiniteKernel κ]
    {μ : Measure Ω} [SigmaFinite μ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (h_ac : ∀ θ, P θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P θ).rnDeriv μ ω).toReal) (y : Y) :
    Integrable (posteriorPredictiveDensity κ p y) μ := by
  have hmeas : Measurable (posteriorPredictiveDensity κ p y) :=
    (measurable_uncurry_posteriorPredictiveDensity κ hp_meas).comp measurable_prodMk_left
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ posteriorPredictiveDensity κ p y ω := by
    filter_upwards [ae_ae_nonneg_of_dominated_rnDeriv κ hp_meas h_rn y] with ω hω
    exact integral_nonneg_of_ae hω
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun ω ↦ ‖posteriorPredictiveDensity κ p y ω‖ₑ) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (posteriorPredictiveDensity κ p y ω) := by
    filter_upwards [hnn] with ω hω
    rw [Real.eNorm_eq_ofReal hω]
  rw [lintegral_congr_ae heq, ← setLIntegral_univ,
    ← comp_apply_eq_setLIntegral_posteriorPredictiveDensity κ hp_meas h_ac h_rn y .univ]
  exact measure_lt_top ((P ∘ₖ κ) y) Set.univ

/-- **Fubini–Tonelli event-mass formula for `posteriorPredictiveDensity`**: for every measurable
event $A \subseteq \Omega$, $((P \circ \kappa)_y).\mathrm{real}(A) =
\int_A \mathrm{posteriorPredictiveDensity}\,\kappa\,p\,y\,\omega\,\mathrm{d}\mu(\omega)$. -/
theorem measureReal_comp_eq_setIntegral_posteriorPredictiveDensity {Y Θ Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace Ω]
    {P : Kernel Θ Ω} [IsFiniteKernel P] (κ : Kernel Y Θ) [IsFiniteKernel κ]
    {μ : Measure Ω} [SigmaFinite μ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (h_ac : ∀ θ, P θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P θ).rnDeriv μ ω).toReal)
    (y : Y) {A : Set Ω} (hA : MeasurableSet A) :
    ((P ∘ₖ κ) y).real A = ∫ ω in A, posteriorPredictiveDensity κ p y ω ∂μ := by
  have hint := integrable_posteriorPredictiveDensity κ hp_meas h_ac h_rn y
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ posteriorPredictiveDensity κ p y ω := by
    filter_upwards [ae_ae_nonneg_of_dominated_rnDeriv κ hp_meas h_rn y] with ω hω
    exact integral_nonneg_of_ae hω
  rw [measureReal_def,
    comp_apply_eq_setLIntegral_posteriorPredictiveDensity κ hp_meas h_ac h_rn y hA,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_restrict_of_ae hnn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hnn))]

/-- **Radon–Nikodym derivative identification for `posteriorPredictiveDensity`**: for every $y \in
Y$, $\omega \mapsto \mathrm{posteriorPredictiveDensity}\,\kappa\,p\,y\,\omega$ agrees $\mu$-almost
everywhere with the real Radon–Nikodym derivative of $(P \circ \kappa)_y$ with respect to $\mu$. -/
theorem posteriorPredictiveDensity_ae_eq_toReal_rnDeriv {Y Θ Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace Ω]
    {P : Kernel Θ Ω} [IsFiniteKernel P] (κ : Kernel Y Θ) [IsFiniteKernel κ]
    {μ : Measure Ω} [SigmaFinite μ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (h_ac : ∀ θ, P θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P θ).rnDeriv μ ω).toReal) (y : Y) :
    posteriorPredictiveDensity κ p y =ᵐ[μ] fun ω ↦ (((P ∘ₖ κ) y).rnDeriv μ ω).toReal := by
  have hint := integrable_posteriorPredictiveDensity κ hp_meas h_ac h_rn y
  have hac_y := absolutelyContinuous_comp_of_dominated κ h_ac y
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ _ ↦ hint.integrableOn)
    (fun A _ _ ↦ Measure.integrable_toReal_rnDeriv.integrableOn)
    fun A hA _ ↦ ?_
  rw [← measureReal_comp_eq_setIntegral_posteriorPredictiveDensity κ hp_meas h_ac h_rn y hA,
    Measure.setIntegral_toReal_rnDeriv hac_y A]

end DominatedPredictiveDensity

/-! ### Posterior kernel uniqueness and pullback conditional expectations -/

section UniquenessAndCondExp

/-- **Almost-everywhere characterization of the Bayesian posterior kernel via rectangle integrals**:
if a finite kernel $\kappa : \mathrm{Kernel}\,Y\,\Theta$ into a standard Borel space $\Theta$
satisfies $\int_B \kappa_y(T)\,\mathrm{d}(K \circ Q)(y) = (Q \otimes K)(T \times B)$ for all
measurable $T \subseteq \Theta$ and $B \subseteq Y$, then $\kappa = K^{\dagger} Q$
$(K \circ Q)$-almost everywhere. -/
theorem ae_eq_posterior_of_forall_prod_eq {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] [StandardBorelSpace Θ]
    {Q : Measure Θ} [IsProbabilityMeasure Q] {K : Kernel Θ Y} [IsFiniteKernel K]
    {κ : Kernel Y Θ} [IsFiniteKernel κ]
    (hκ : ∀ (T : Set Θ) (B : Set Y), MeasurableSet T → MeasurableSet B →
      ∫⁻ y in B, κ y T ∂(K ∘ₘ Q) = (Q ⊗ₘ K) (T ×ˢ B)) :
    κ =ᵐ[K ∘ₘ Q] (let _ := nonempty_of_isProbabilityMeasure Q; K†Q) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  refine ae_eq_posterior_of_compProd_eq ?_
  refine Measure.ext_prod fun {B} {T} hB hT ↦ ?_
  rw [Measure.compProd_apply_prod hB hT, hκ T B hT hB,
    Measure.map_apply measurable_swap (hB.prod hT), Set.preimage_swap_prod]

/-- **Almost-everywhere uniqueness of Bayesian posterior kernels**: any two finite kernels
$\kappa_1, \kappa_2 : \mathrm{Kernel}\,Y\,\Theta$ into a standard Borel space $\Theta$ satisfying
the rectangle disintegration identity for $Q \otimes K$ over $K \circ Q$ agree $(K \circ Q)$-almost
everywhere. -/
theorem kernel_ae_eq_of_forall_setLIntegral_prod_eq {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] [StandardBorelSpace Θ]
    {Q : Measure Θ} [IsProbabilityMeasure Q] {K : Kernel Θ Y} [IsFiniteKernel K]
    {κ₁ κ₂ : Kernel Y Θ} [IsFiniteKernel κ₁] [IsFiniteKernel κ₂]
    (h₁ : ∀ (T : Set Θ) (B : Set Y), MeasurableSet T → MeasurableSet B →
      ∫⁻ y in B, κ₁ y T ∂(K ∘ₘ Q) = (Q ⊗ₘ K) (T ×ˢ B))
    (h₂ : ∀ (T : Set Θ) (B : Set Y), MeasurableSet T → MeasurableSet B →
      ∫⁻ y in B, κ₂ y T ∂(K ∘ₘ Q) = (Q ⊗ₘ K) (T ×ˢ B)) :
    κ₁ =ᵐ[K ∘ₘ Q] κ₂ :=
  (ae_eq_posterior_of_forall_prod_eq h₁).trans (ae_eq_posterior_of_forall_prod_eq h₂).symm

/-- Pushing the joint semidirect product $Q \otimes L$ forward along $(\mathrm{id}_\Theta, \varphi)$
yields $Q \otimes K$ whenever $L.\mathrm{map}\,\varphi = K$. -/
theorem map_prodMap_id_compProd {Θ Z Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Z] [MeasurableSpace Y]
    (Q : Measure Θ) [IsFiniteMeasure Q] {L : Kernel Θ Z} [IsFiniteKernel L]
    {K : Kernel Θ Y} {φ : Z → Y} (hφ : Measurable φ) (hLK : L.map φ = K) :
    (Q ⊗ₘ L).map (Prod.map id φ) = Q ⊗ₘ K := by
  subst hLK
  refine Measure.ext_prod fun {T} {B} hT hB ↦ ?_
  have hpre : Prod.map id φ ⁻¹' (T ×ˢ B) = T ×ˢ (φ ⁻¹' B) := by ext ⟨θ, z⟩; simp
  rw [Measure.map_apply (measurable_id.prodMap hφ) (hT.prod hB), hpre,
    Measure.compProd_apply_prod hT (hφ hB), Measure.compProd_apply_prod hT hB]
  refine setLIntegral_congr_fun hT fun θ _ ↦ ?_
  rw [Kernel.map_apply' L hφ θ hB]

/-- Pushing the marginal mixture $L \circ Q$ forward along a measurable map $\varphi : Z \to Y$ with
$L.\mathrm{map}\,\varphi = K$ yields $K \circ Q$. -/
theorem map_comp_of_kernel_map_eq {Θ Z Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Z] [MeasurableSpace Y]
    (Q : Measure Θ) {L : Kernel Θ Z} {K : Kernel Θ Y} {φ : Z → Y}
    (hφ : Measurable φ) (hLK : L.map φ = K) :
    (L ∘ₘ Q).map φ = K ∘ₘ Q := by
  rw [Measure.map_comp Q L hφ, hLK]

/-- Pulling an integrable parameter observable $f \in L^1(Q)$ back along the first projection yields
an integrable function $(\theta, z) \mapsto f(\theta)$ on $Q \otimes L$ for any Markov kernel $L$.
-/
theorem integrable_fst_compProd {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    {Q : Measure Θ} [SFinite Q] (L : Kernel Θ Z) [IsMarkovKernel L]
    {f : Θ → ℝ} (hf : Integrable f Q) :
    Integrable (fun p : Θ × Z ↦ f p.1) (Q ⊗ₘ L) := by
  have hfst : (Q ⊗ₘ L).map Prod.fst = Q := Measure.fst_compProd Q L
  rw [← hfst] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp hf

/-- Every prior-integrable observable $f \in L^1(Q)$ is $((K^{\dagger} Q)_y)$-integrable for
$(K \circ Q)$-almost every observation $y \in Y$. -/
theorem ae_integrable_posterior {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] [StandardBorelSpace Θ]
    {Q : Measure Θ} [IsProbabilityMeasure Q] (K : Kernel Θ Y) [IsMarkovKernel K]
    {f : Θ → ℝ} (hf : Integrable f Q) :
    ∀ᵐ y ∂(K ∘ₘ Q), Integrable f ((let _ := nonempty_of_isProbabilityMeasure Q; K†Q) y) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  have hcomp : Integrable f ((K†Q) ∘ₘ (K ∘ₘ Q)) := by rwa [posterior_comp_self]
  exact Measure.ae_integrable_of_integrable_comp hcomp

/-- **Pullback conditional-expectation representation of Bayesian posterior means**: if
$L : \mathrm{Kernel}\,\Theta\,Z$ and $K : \mathrm{Kernel}\,\Theta\,Y$ are Markov kernels related by
$L.\mathrm{map}\,\varphi = K$ for measurable $\varphi : Z \to Y$, then for every $f \in L^1(Q)$, the
conditional expectation of $(\theta, z) \mapsto f(\theta)$ under $Q \otimes L$ given the pullback
observation $\sigma$-algebra $\sigma((\theta, z) \mapsto \varphi(z))$ agrees $(Q \otimes L)$-almost
everywhere with $(\theta, z) \mapsto \int_\Theta f(\vartheta)\,
\mathrm{d}(K^{\dagger} Q)_{\varphi(z)}(\vartheta)$. -/
theorem condExp_fst_comap_snd_ae_eq_integral_posterior {Θ Z Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Θ]
    {Q : Measure Θ} [IsProbabilityMeasure Q]
    {L : Kernel Θ Z} [IsMarkovKernel L] {K : Kernel Θ Y} [IsMarkovKernel K]
    {φ : Z → Y} (hφ : Measurable φ) (hLK : L.map φ = K)
    {f : Θ → ℝ} (hf : Integrable f Q) :
    (Q ⊗ₘ L)[fun p : Θ × Z ↦ f p.1 |
      MeasurableSpace.comap (fun p : Θ × Z ↦ φ p.2) inferInstance] =ᵐ[Q ⊗ₘ L]
      fun p ↦ ∫ θ', f θ' ∂((let _ := nonempty_of_isProbabilityMeasure Q; K†Q) (φ p.2)) := by
  let _ := nonempty_of_isProbabilityMeasure Q
  let ψ : Θ × Z → Y := fun p ↦ φ p.2
  have hψ : Measurable ψ := hφ.comp measurable_snd
  have hm : MeasurableSpace.comap ψ inferInstance ≤
      (inferInstance : MeasurableSpace (Θ × Z)) := hψ.comap_le
  have hmap_ψ : (Q ⊗ₘ L).map ψ = K ∘ₘ Q := by
    calc (Q ⊗ₘ L).map (φ ∘ Prod.snd)
      _ = ((Q ⊗ₘ L).map Prod.snd).map φ := (Measure.map_map hφ measurable_snd).symm
      _ = (L ∘ₘ Q).map φ := by
        have hsnd : (Q ⊗ₘ L).map Prod.snd = L ∘ₘ Q := Measure.snd_compProd Q L
        rw [hsnd]
      _ = K ∘ₘ Q := map_comp_of_kernel_map_eq Q hφ hLK
  have hmp_fst : MeasurePreserving Prod.fst (Q ⊗ₘ L) Q := ⟨measurable_fst, Measure.fst_compProd Q L⟩
  have hmp_ψ : MeasurePreserving ψ (Q ⊗ₘ L) (K ∘ₘ Q) := ⟨hψ, hmap_ψ⟩
  let g : Θ → ℝ := hf.1.mk f
  have hg_sm : StronglyMeasurable g := hf.1.stronglyMeasurable_mk
  have hfg_Q : f =ᵐ[Q] g := hf.1.ae_eq_mk
  have hg_int : Integrable g Q := (integrable_congr hfg_Q).mp hf
  have hfg_QL : (fun p : Θ × Z ↦ f p.1) =ᵐ[Q ⊗ₘ L] fun p ↦ g p.1 :=
    hmp_fst.quasiMeasurePreserving.ae_eq_comp hfg_Q
  have hfg_post_KQ :
      (fun y ↦ ∫ θ', g θ' ∂((K†Q) y)) =ᵐ[K ∘ₘ Q] fun y ↦ ∫ θ', f θ' ∂((K†Q) y) := by
    have hfg_comp : ∀ᵐ θ ∂((K†Q) ∘ₘ (K ∘ₘ Q)), f θ = g θ := by
      rw [posterior_comp_self]
      exact hfg_Q
    filter_upwards [Measure.ae_ae_of_ae_comp hfg_comp] with y hy
    exact integral_congr_ae (hy.mono fun _ hθ ↦ hθ.symm)
  have hfg_post_QL :
      (fun p : Θ × Z ↦ ∫ θ', g θ' ∂((K†Q) (ψ p))) =ᵐ[Q ⊗ₘ L]
        fun p ↦ ∫ θ', f θ' ∂((K†Q) (ψ p)) :=
    hmp_ψ.quasiMeasurePreserving.ae_eq_comp hfg_post_KQ
  let h : Y → ℝ := fun y ↦ ∫ θ', g θ' ∂((K†Q) y)
  have hh_sm : StronglyMeasurable h := hg_sm.integral_kernel
  have hh_int_KQ : Integrable h (K ∘ₘ Q) := by
    have hg_comp : Integrable g (((K†Q) ∘ₖ Kernel.const Unit (K ∘ₘ Q)) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply, posterior_comp_self]
    simpa [h] using hg_comp.integral_comp
  have hhψ_int : Integrable (fun p : Θ × Z ↦ h (ψ p)) (Q ⊗ₘ L) :=
    (hmp_ψ.integrable_comp hh_sm.aestronglyMeasurable).mpr hh_int_KQ
  have hhψ_m :
      AEStronglyMeasurable[MeasurableSpace.comap ψ inferInstance]
        (fun p : Θ × Z ↦ h (ψ p)) (Q ⊗ₘ L) :=
    (hh_sm.measurable.comp (comap_measurable ψ)).stronglyMeasurable.aestronglyMeasurable
  have hg_cond :
      (fun p : Θ × Z ↦ h (ψ p)) =ᵐ[Q ⊗ₘ L]
        (Q ⊗ₘ L)[fun p : Θ × Z ↦ g p.1 | MeasurableSpace.comap ψ inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_fst_compProd L hg_int)
      (fun _ _ _ ↦ hhψ_int.integrableOn) (fun s hs _ ↦ ?_) hhψ_m
    rcases hs with ⟨B, hB, rfl⟩
    have h_lhs : ∫ p in ψ ⁻¹' B, h (ψ p) ∂(Q ⊗ₘ L) = ∫ y in B, h y ∂(K ∘ₘ Q) := by
      rw [← hmap_ψ, setIntegral_map hB hh_sm.aestronglyMeasurable hψ.aemeasurable]
    have hg_snd_sm : StronglyMeasurable (fun u : Y × Θ ↦ g u.2) :=
      hg_sm.comp_measurable measurable_snd
    have hg_fst_sm : StronglyMeasurable (fun p : Θ × Y ↦ g p.1) :=
      hg_sm.comp_measurable measurable_fst
    have hg_snd_int : Integrable (fun u : Y × Θ ↦ g u.2) ((K ∘ₘ Q) ⊗ₘ (K†Q)) := by
      rw [compProd_posterior_eq_map_swap]
      exact (integrable_map_measure hg_snd_sm.aestronglyMeasurable
        measurable_swap.aemeasurable).mpr (integrable_fst_compProd K hg_int)
    have h_mid : ∫ y in B, h y ∂(K ∘ₘ Q) = ∫ p in Set.univ ×ˢ B, g p.1 ∂(Q ⊗ₘ K) := by
      calc ∫ y in B, (∫ θ', g θ' ∂((K†Q) y)) ∂(K ∘ₘ Q)
        _ = ∫ u in B ×ˢ Set.univ, g u.2 ∂((K ∘ₘ Q) ⊗ₘ (K†Q)) := by
          simpa using (Measure.setIntegral_compProd hB .univ hg_snd_int.integrableOn).symm
        _ = ∫ u in B ×ˢ Set.univ, g u.2 ∂((Q ⊗ₘ K).map Prod.swap) := by
          rw [compProd_posterior_eq_map_swap]
        _ = ∫ p in Set.univ ×ˢ B, g p.1 ∂(Q ⊗ₘ K) := by
          rw [setIntegral_map (hB.prod .univ) hg_snd_sm.aestronglyMeasurable
            measurable_swap.aemeasurable, Set.preimage_swap_prod]
          rfl
    have h_rhs : ∫ p in Set.univ ×ˢ B, g p.1 ∂(Q ⊗ₘ K) = ∫ p in ψ ⁻¹' B, g p.1 ∂(Q ⊗ₘ L) := by
      have hpre : Prod.map id φ ⁻¹' (Set.univ ×ˢ B) = ψ ⁻¹' B := by ext ⟨θ, z⟩; simp [ψ]
      rw [← map_prodMap_id_compProd Q hφ hLK,
        setIntegral_map (MeasurableSet.univ.prod hB) hg_fst_sm.aestronglyMeasurable
          (measurable_id.prodMap hφ).aemeasurable, hpre]
      rfl
    exact h_lhs.trans (h_mid.trans h_rhs)
  exact (condExp_congr_ae hfg_QL).trans (hg_cond.symm.trans hfg_post_QL)

end UniquenessAndCondExp

/-! ### Consistent Borel parameter recovery under identifiability -/

section ParameterRecovery

/-- **Consistent Borel parameter recovery under identifiability**: if $\Omega$ is a countably
generated measurable space (in particular, any standard Borel space), $\Theta$ is a nonempty
standard Borel space, and $P : \mathrm{Kernel}\,\Theta\,\Omega$ is an injective Markov kernel, then
there exists a Borel measurable estimator $\hat{\theta} : (\mathbb{N} \to \Omega) \to \Theta$ such
that $\hat{\theta}(\omega) = \theta$ for $(P_\theta)^{\otimes \mathbb{N}}$-almost every sample path
$\omega \in \mathbb{N} \to \Omega$ and every $\theta \in \Theta$. -/
theorem exists_measurable_ae_eq_of_injective_kernel {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    {P : Kernel Θ Ω} [IsMarkovKernel P] (hP : Function.Injective P) :
    ∃ θHat : (ℕ → Ω) → Θ,
      Measurable θHat ∧ ∀ θ : Θ, ∀ᵐ ω ∂(infiniteSampleKernel P θ), θHat ω = θ := by
  let Idx := TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex Ω
  let Φ : Θ → (Idx → ℝ) := fun θ s ↦ (P θ).real s.1
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun s ↦
      (P.measurable_coe (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)
        |>.ennreal_toReal)
  have hΦ_inj : Function.Injective Φ := fun θ₁ θ₂ hΦeq ↦ by
    apply hP
    let P₁ : ProbabilityMeasure Ω := ⟨P θ₁, inferInstance⟩
    let P₂ : ProbabilityMeasure Ω := ⟨P θ₂, inferInstance⟩
    have hcode : TauCeti.MeasureTheory.probabilityMeasureCode P₁ =
        TauCeti.MeasureTheory.probabilityMeasureCode P₂ := by
      ext s
      rw [TauCeti.MeasureTheory.probabilityMeasureCode_apply,
        TauCeti.MeasureTheory.probabilityMeasureCode_apply]
      change (P θ₁) s.1 = (P θ₂) s.1
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P θ₁) s.1),
        ← ENNReal.ofReal_toReal (measure_ne_top (P θ₂) s.1)]
      exact congrArg ENNReal.ofReal (congrFun hΦeq s)
    exact congrArg ProbabilityMeasure.toMeasure
      (TauCeti.MeasureTheory.probabilityMeasureCode_injective hcode)
  have hEmb : MeasurableEmbedding Φ := hΦ_meas.measurableEmbedding hΦ_inj
  let empFreq : Idx → ℕ → (ℕ → Ω) → ℝ := fun s n ω ↦
    (∑ i ∈ Finset.range n, s.1.indicator (1 : Ω → ℝ) (ω i)) / (n : ℝ)
  have hemp_meas : ∀ (s : Idx) (n : ℕ), Measurable (empFreq s n) := fun s n ↦ by
    have hs : MeasurableSet s.1 :=
      TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
    refine (Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_).div_const (n : ℝ)
    exact (measurable_const.indicator hs).comp (measurable_pi_apply i)
  let YHat : (ℕ → Ω) → (Idx → ℝ) := fun ω s ↦
    (Filter.limsup (fun n : ℕ ↦ (empFreq s n ω : EReal)) atTop).toReal
  have hYHat_meas : Measurable YHat :=
    Measurable.of_eval fun s ↦
      (Measurable.limsup fun n ↦ (hemp_meas s n).coe_real_ereal).ereal_toReal
  refine ⟨fun ω ↦ hEmb.invFun (YHat ω), hEmb.measurable_invFun.comp hYHat_meas, fun θ ↦ ?_⟩
  have h_coord : ∀ s : Idx, ∀ᵐ ω ∂(infiniteSampleKernel P θ), YHat ω s = Φ θ s := fun s ↦ by
    rw [infiniteSampleKernel_apply]
    set μ : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ ↦ P θ
    have hs : MeasurableSet s.1 :=
      TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
    let g : Ω → ℝ := s.1.indicator (1 : Ω → ℝ)
    have hg_meas : Measurable g := measurable_const.indicator hs
    let X : ℕ → (ℕ → Ω) → ℝ := fun i ω ↦ g (ω i)
    have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hg_meas.comp (measurable_pi_apply i)
    have hX0_int : Integrable (X 0) μ := by
      refine Integrable.of_bound (hX_meas 0).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      dsimp only [X, g]
      by_cases hω : ω 0 ∈ s.1 <;> simp [hω]
    have hX_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) X) := by
      have hi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ P θ) (X := fun _ : ℕ ↦ g)
        (fun _ ↦ hg_meas)
      exact fun i j hij ↦ hi.indepFun hij
    have hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
      { aemeasurable_fst := (hX_meas i).aemeasurable
        aemeasurable_snd := (hX_meas 0).aemeasurable
        map_eq := by
          change μ.map (g ∘ fun ω : ℕ → Ω ↦ ω i) = μ.map (g ∘ fun ω : ℕ → Ω ↦ ω 0)
          rw [← Measure.map_map hg_meas (measurable_pi_apply i),
            ← Measure.map_map hg_meas (measurable_pi_apply 0),
            Measure.infinitePi_map_eval (fun _ : ℕ ↦ P θ) i,
            Measure.infinitePi_map_eval (fun _ : ℕ ↦ P θ) 0] }
    have hX0_mean : μ[X 0] = Φ θ s := by
      change ∫ ω, g (ω 0) ∂μ = (P θ).real s.1
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hg_meas.aestronglyMeasurable,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ P θ) 0]
      exact integral_indicator_one hs
    filter_upwards [strong_law_ae_real X hX0_int hX_indep hX_ident] with ω hω
    rw [hX0_mean] at hω
    have hω_ereal : Tendsto (fun n : ℕ ↦ (empFreq s n ω : EReal)) atTop (𝓝 (Φ θ s : EReal)) :=
      (continuous_coe_real_ereal.tendsto (Φ θ s)).comp hω
    dsimp only [YHat]
    rw [hω_ereal.limsup_eq, EReal.toReal_coe]
  filter_upwards [ae_all_iff.mpr h_coord] with ω hω
  have hY : YHat ω = Φ θ := funext hω
  rw [hY, hEmb.leftInverse_invFun θ]

end ParameterRecovery

/-! ### Gaussian location benchmarks on $(\mathbb{R}, \mathrm{volume})$ -/

section GaussianBenchmarks

private lemma gaussianPDFReal_ae_eq_toReal_rnDeriv_unit (θ : ℝ) :
    gaussianPDFReal θ 1 =ᵐ[volume] fun x ↦ ((gaussianReal θ 1).rnDeriv volume x).toReal := by
  filter_upwards [rnDeriv_gaussianReal θ 1] with x hx
  rw [hx, toReal_gaussianPDF]

private lemma injective_gaussianReal_unit :
    Function.Injective fun θ : ℝ ↦ gaussianReal θ 1 := fun θ₁ θ₂ h ↦ by
  have hmean := congrArg (fun ν : Measure ℝ ↦ ∫ x, x ∂ν) h
  simpa only [integral_id_gaussianReal] using hmean

/-- Non-vacuity benchmark for `exists_measurable_ae_eq_of_injective_kernel` on $(\mathbb{R},
\mathrm{volume})$: the unit-variance Gaussian location Markov kernel $\theta \mapsto
\mathcal{N}(\theta, 1)$ is injective via its mean functional and admits a Borel measurable
consistent parameter estimator $\hat{\theta} : (\mathbb{N} \to \mathbb{R}) \to \mathbb{R}$
recovering every $\theta \in \mathbb{R}$ almost surely under $\mathcal{N}(\theta, 1)^{\otimes
\mathbb{N}}$. -/
theorem exists_measurable_ae_eq_gaussianReal_location :
    Function.Injective (fun θ : ℝ ↦ gaussianReal θ 1) ∧
      ∃ θHat : (ℕ → ℝ) → ℝ, Measurable θHat ∧
        ∀ θ : ℝ, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1), θHat ω = θ := by
  have hp_meas : Measurable (Function.uncurry fun (θ' x : ℝ) ↦ gaussianPDFReal θ' 1 x) :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  let P : Kernel ℝ ℝ :=
    dominatedMarkovKernel (μ := volume) (fun θ' : ℝ ↦ gaussianReal θ' 1) hp_meas
      (fun θ' ↦ gaussianReal_absolutelyContinuous θ' one_ne_zero)
      gaussianPDFReal_ae_eq_toReal_rnDeriv_unit
  have hP_inj : Function.Injective P := fun θ₁ θ₂ h ↦
    injective_gaussianReal_unit (by simpa only [P, dominatedMarkovKernel_apply] using h)
  obtain ⟨θHat, hθHat_meas, hθHat_ae⟩ := exists_measurable_ae_eq_of_injective_kernel hP_inj
  refine ⟨injective_gaussianReal_unit, θHat, hθHat_meas, fun θ ↦ ?_⟩
  simpa only [infiniteSampleKernel_apply, P, dominatedMarkovKernel_apply] using hθHat_ae θ

/-- Non-vacuity benchmark for `samplePosteriorPredictiveKernel` and `posteriorPredictiveDensity` on
$(\mathbb{R}, \mathrm{volume})$: under the unit-variance Gaussian location model $\theta \mapsto
\mathcal{N}(\theta, 1)$ and standard Gaussian prior $Q = \mathcal{N}(0, 1)$, every $n$-sample
posterior predictive distribution is dominated by Lebesgue measure with Radon–Nikodym density
`posteriorPredictiveDensity (samplePosteriorKernel P Q n) (fun θ ω ↦ gaussianPDFReal θ 1 ω) x`. -/
theorem samplePosteriorPredictiveKernel_gaussianReal_dominated (n : ℕ) (x : Fin n → ℝ) :
    ∃ P : Kernel ℝ ℝ, ∃ _ : IsMarkovKernel P,
      (∀ θ, P θ = gaussianReal θ 1) ∧
      samplePosteriorPredictiveKernel P (gaussianReal 0 1) n x ≪ volume ∧
      posteriorPredictiveDensity (samplePosteriorKernel P (gaussianReal 0 1) n)
          (fun θ ω ↦ gaussianPDFReal θ 1 ω) x =ᵐ[volume]
        fun ω ↦
          (((samplePosteriorPredictiveKernel P (gaussianReal 0 1) n) x).rnDeriv volume ω).toReal :=
  by
  have hp_meas : Measurable (Function.uncurry fun (θ' ω : ℝ) ↦ gaussianPDFReal θ' 1 ω) :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h_ac : ∀ θ : ℝ, gaussianReal θ 1 ≪ volume :=
    fun θ ↦ gaussianReal_absolutelyContinuous θ one_ne_zero
  let P : Kernel ℝ ℝ :=
    dominatedMarkovKernel (μ := volume) (fun θ' : ℝ ↦ gaussianReal θ' 1) hp_meas
      h_ac gaussianPDFReal_ae_eq_toReal_rnDeriv_unit
  have hP_ac : ∀ θ, P θ ≪ volume := fun θ ↦ by
    rw [dominatedMarkovKernel_apply]
    exact h_ac θ
  have hP_rn : ∀ θ, gaussianPDFReal θ 1 =ᵐ[volume] fun ω ↦ ((P θ).rnDeriv volume ω).toReal :=
    fun θ ↦ by
      rw [dominatedMarkovKernel_apply]
      exact gaussianPDFReal_ae_eq_toReal_rnDeriv_unit θ
  refine ⟨P, inferInstance, fun θ ↦ dominatedMarkovKernel_apply _ _ _ _ θ, ?_, ?_⟩
  · rw [samplePosteriorPredictiveKernel_apply]
    exact absolutelyContinuous_comp_of_dominated
      (samplePosteriorKernel P (gaussianReal 0 1) n) hP_ac x
  · rw [samplePosteriorPredictiveKernel_apply]
    exact posteriorPredictiveDensity_ae_eq_toReal_rnDeriv
      (samplePosteriorKernel P (gaussianReal 0 1) n) hp_meas hP_ac hP_rn x

end GaussianBenchmarks

end PaperLib.ProbabilityTheory
