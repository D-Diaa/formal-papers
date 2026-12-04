module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.CompProd
public import TauCeti.Probability.Distributions.Logistic.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Learning Procedures, Statistical Experiments, and Regular Distributions

This module develops foundational measure-theoretic carriers for statistical parameter-inference
workflows and regular probability distributions under standard Lean axioms:

* measurable belief-updating *learning procedures*
  $\mu \colon \mathcal{P}(\Theta) \times Y \to \mathcal{P}(\Theta)$ and their induced Markov
  kernels;
* *statistical experiments* (data-generating models) $P \colon \Theta \to \mathcal{P}(Y)$ together
  with the hierarchical joint law $\mu_0 \otimes P$ on $\Theta \times Y$ and the marginal data law
  $Q = \int P_\theta \, \mathrm{d}\mu_0(\theta)$ on $Y$;
* *regular probability distributions* $\mathcal{P}_r(\Theta)$ admitting measurable, everywhere
  strictly positive densities with respect to a reference measure, characterized by mutual absolute
  continuity whenever the reference measure is $\sigma$-finite;
* canonical regular distribution families on $\mathbb{R}$ and $\mathbb{R}^d$, including
  non-degenerate univariate Gaussians, the standard normal distribution, logistic distributions,
  products of regular univariate laws pushed to $\mathbb{R}^d$, and positive-definite multivariate
  Gaussians.

## Main declarations

* `Statistics.LearningProcedure`, `Statistics.LearningProcedure.kernel`,
  `Statistics.LearningProcedure.ofKernel`: measurable belief-updating procedures and their
  equivalence with families of Markov kernels $Y \leadsto \Theta$.
* `Statistics.StatisticalExperiment`, `Statistics.StatisticalExperiment.kernel`,
  `Statistics.StatisticalExperiment.ofKernel`: statistical experiments
  $P \colon \Theta \to \mathcal{P}(Y)$ and their equivalence with Markov kernels
  $\Theta \leadsto Y$.
* `Statistics.jointLaw`, `Statistics.marginalDataLaw`: joint law on $\Theta \times Y$ and marginal
  data law on $Y$, with disintegration formulas for sets, Lebesgue integrals, Bochner integrals,
  and almost-everywhere predicates.
* `Statistics.IsRegularDist`, `Statistics.regularDists`,
  `Statistics.isRegularDist_iff_mutuallyAbsolutelyContinuous`: regular probability distributions
  with respect to a reference measure and their mutual absolute continuity characterization.
* `Statistics.gaussianRealProb`, `Statistics.stdNormalDist`, `Statistics.logisticProb`,
  `Statistics.piProb`, `Statistics.stdGaussianProb`, `Statistics.multivariateGaussianProb`:
  canonical probability-measure wrappers and proofs of Lebesgue regularity.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Statistics

/-! ### Learning procedures and statistical experiments -/

/-- A learning procedure maps an initial belief distribution $\mu_0 \in \mathcal{P}(\Theta)$ and an
observed dataset $y \in Y$ to an updated probability distribution $\mu(\mu_0, y) \in
\mathcal{P}(\Theta)$, measurably in $y$ for each fixed $\mu_0$. -/
structure LearningProcedure (Θ Y : Type*) [MeasurableSpace Θ] [MeasurableSpace Y] where
  /-- Underlying belief-updating map $(\mu_0, y) \mapsto \mu(\mu_0, y)$. -/
  toFun : ProbabilityMeasure Θ → Y → ProbabilityMeasure Θ
  /-- Measurability of $y \mapsto \mu(\mu_0, y)$ in the Giry measurable space for each $\mu_0$. -/
  measurable_snd : ∀ μ₀, Measurable fun y ↦ (toFun μ₀ y : Measure Θ)

/-- A statistical experiment (data-generating family) assigns to each parameter $\theta \in \Theta$
a probability distribution $P_\theta \in \mathcal{P}(Y)$, measurably in $\theta$. -/
structure StatisticalExperiment (Θ Y : Type*) [MeasurableSpace Θ] [MeasurableSpace Y] where
  /-- Underlying statistical family $\theta \mapsto P_\theta$. -/
  toFun : Θ → ProbabilityMeasure Y
  /-- Measurability of $\theta \mapsto P_\theta$ in the Giry measurable space. -/
  measurable_toFun : Measurable fun θ ↦ (toFun θ : Measure Y)

section Setup

variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]

/-- Coercion of a `LearningProcedure` to a two-argument function. -/
instance instCoeFunLearningProcedure :
    CoeFun (LearningProcedure Θ Y) (fun _ ↦ ProbabilityMeasure Θ → Y → ProbabilityMeasure Θ) where
  coe := LearningProcedure.toFun

@[simp]
theorem LearningProcedure.coe_mk (f : ProbabilityMeasure Θ → Y → ProbabilityMeasure Θ)
    (hf : ∀ μ₀, Measurable fun y ↦ (f μ₀ y : Measure Θ)) :
    ⇑(LearningProcedure.mk f hf) = f := by rfl

@[ext]
theorem LearningProcedure.ext {μ₁ μ₂ : LearningProcedure Θ Y}
    (h : ∀ μ₀ y, μ₁ μ₀ y = μ₂ μ₀ y) : μ₁ = μ₂ := by
  cases μ₁; cases μ₂; simp only [mk.injEq]; funext μ₀ y; exact h μ₀ y

@[fun_prop]
theorem LearningProcedure.measurable_apply_measure (μ : LearningProcedure Θ Y)
    (μ₀ : ProbabilityMeasure Θ) : Measurable fun y ↦ (μ μ₀ y : Measure Θ) :=
  μ.measurable_snd μ₀

@[fun_prop]
theorem LearningProcedure.measurable_apply (μ : LearningProcedure Θ Y)
    (μ₀ : ProbabilityMeasure Θ) : Measurable (μ μ₀) :=
  (μ.measurable_apply_measure μ₀).subtype_mk

/-- Markov kernel $Y \leadsto \Theta$ associated with a learning procedure $\mu$ at initial belief
distribution $\mu_0$. -/
def LearningProcedure.kernel (μ : LearningProcedure Θ Y) (μ₀ : ProbabilityMeasure Θ) :
    Kernel Y Θ where
  toFun y := (μ μ₀ y : Measure Θ)
  measurable' := μ.measurable_apply_measure μ₀

@[simp]
theorem LearningProcedure.kernel_apply (μ : LearningProcedure Θ Y) (μ₀ : ProbabilityMeasure Θ)
    (y : Y) : μ.kernel μ₀ y = (μ μ₀ y : Measure Θ) := by rfl

/-- The kernel induced by a `LearningProcedure` at any fixed belief distribution is Markov. -/
instance instIsMarkovKernelLearningProcedure (μ : LearningProcedure Θ Y)
    (μ₀ : ProbabilityMeasure Θ) : IsMarkovKernel (μ.kernel μ₀) where
  isProbabilityMeasure y := by rw [LearningProcedure.kernel_apply]; infer_instance

/-- Construct a `LearningProcedure` from a family of Markov kernels indexed by $\mu_0$. -/
def LearningProcedure.ofKernel (κ : ProbabilityMeasure Θ → Kernel Y Θ)
    [∀ μ₀, IsMarkovKernel (κ μ₀)] : LearningProcedure Θ Y where
  toFun μ₀ y := ⟨κ μ₀ y, IsMarkovKernel.isProbabilityMeasure y⟩
  measurable_snd μ₀ := (κ μ₀).measurable

@[simp]
theorem LearningProcedure.coe_ofKernel_apply (κ : ProbabilityMeasure Θ → Kernel Y Θ)
    [∀ μ₀, IsMarkovKernel (κ μ₀)] (μ₀ : ProbabilityMeasure Θ) (y : Y) :
    (LearningProcedure.ofKernel κ μ₀ y : Measure Θ) = κ μ₀ y := by rfl

@[simp]
theorem LearningProcedure.kernel_ofKernel (κ : ProbabilityMeasure Θ → Kernel Y Θ)
    [∀ μ₀, IsMarkovKernel (κ μ₀)] (μ₀ : ProbabilityMeasure Θ) :
    (LearningProcedure.ofKernel κ).kernel μ₀ = κ μ₀ := by
  ext y s hs; simp [LearningProcedure.kernel_apply]

/-- Coercion of a `StatisticalExperiment` to a parameter-indexed family of probability measures. -/
instance instCoeFunStatisticalExperiment :
    CoeFun (StatisticalExperiment Θ Y) (fun _ ↦ Θ → ProbabilityMeasure Y) where
  coe := StatisticalExperiment.toFun

@[simp]
theorem StatisticalExperiment.coe_mk (f : Θ → ProbabilityMeasure Y)
    (hf : Measurable fun θ ↦ (f θ : Measure Y)) :
    ⇑(StatisticalExperiment.mk f hf) = f := by rfl

@[ext]
theorem StatisticalExperiment.ext {P₁ P₂ : StatisticalExperiment Θ Y}
    (h : ∀ θ, P₁ θ = P₂ θ) : P₁ = P₂ := by
  cases P₁; cases P₂; simp only [mk.injEq]; funext θ; exact h θ

@[fun_prop]
theorem StatisticalExperiment.measurable_apply_measure (P : StatisticalExperiment Θ Y) :
    Measurable fun θ ↦ (P θ : Measure Y) :=
  P.measurable_toFun

@[fun_prop]
theorem StatisticalExperiment.measurable_apply (P : StatisticalExperiment Θ Y) :
    Measurable (⇑P) :=
  P.measurable_apply_measure.subtype_mk

/-- Markov kernel $\Theta \leadsto Y$ associated with a statistical experiment $P$. -/
def StatisticalExperiment.kernel (P : StatisticalExperiment Θ Y) : Kernel Θ Y where
  toFun θ := (P θ : Measure Y)
  measurable' := P.measurable_apply_measure

@[simp]
theorem StatisticalExperiment.kernel_apply (P : StatisticalExperiment Θ Y) (θ : Θ) :
    P.kernel θ = (P θ : Measure Y) := by rfl

/-- The kernel induced by a `StatisticalExperiment` is Markov. -/
instance instIsMarkovKernelStatisticalExperiment (P : StatisticalExperiment Θ Y) :
    IsMarkovKernel P.kernel where
  isProbabilityMeasure θ := by rw [StatisticalExperiment.kernel_apply]; infer_instance

/-- Construct a `StatisticalExperiment` from a Markov kernel $\Theta \leadsto Y$. -/
def StatisticalExperiment.ofKernel (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    StatisticalExperiment Θ Y where
  toFun θ := ⟨κ θ, IsMarkovKernel.isProbabilityMeasure θ⟩
  measurable_toFun := κ.measurable

@[simp]
theorem StatisticalExperiment.coe_ofKernel_apply (κ : Kernel Θ Y) [IsMarkovKernel κ] (θ : Θ) :
    (StatisticalExperiment.ofKernel κ θ : Measure Y) = κ θ := by rfl

@[simp]
theorem StatisticalExperiment.kernel_ofKernel (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    (StatisticalExperiment.ofKernel κ).kernel = κ := by
  ext θ s hs; simp [StatisticalExperiment.kernel_apply]

/-- Joint law on $\Theta \times Y$ induced by an initial belief distribution $\mu_0$ and a
statistical experiment $P$, with $\theta \sim \mu_0$ and $y \mid \theta \sim P_\theta$. -/
noncomputable def jointLaw (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y) :
    Measure (Θ × Y) :=
  (μ₀ : Measure Θ) ⊗ₘ P.kernel

theorem jointLaw_def (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y) :
    jointLaw μ₀ P = (μ₀ : Measure Θ) ⊗ₘ P.kernel := by rfl

/-- The hierarchical joint law `jointLaw μ₀ P` is a probability measure. -/
instance instIsProbabilityMeasureJointLaw (μ₀ : ProbabilityMeasure Θ)
    (P : StatisticalExperiment Θ Y) : IsProbabilityMeasure (jointLaw μ₀ P) := by
  rw [jointLaw_def]; infer_instance

theorem jointLaw_apply (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y)
    {s : Set (Θ × Y)} (hs : MeasurableSet s) :
    jointLaw μ₀ P s = ∫⁻ θ, (P θ : Measure Y) (Prod.mk θ ⁻¹' s) ∂(μ₀ : Measure Θ) := by
  rw [jointLaw_def, Measure.compProd_apply hs]; simp only [StatisticalExperiment.kernel_apply]

@[simp]
theorem fst_jointLaw (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y) :
    (jointLaw μ₀ P).fst = (μ₀ : Measure Θ) := by
  rw [jointLaw_def, Measure.fst_compProd]

theorem hasLaw_fst_jointLaw (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y) :
    HasLaw Prod.fst (μ₀ : Measure Θ) (jointLaw μ₀ P) :=
  ⟨measurable_fst.aemeasurable, fst_jointLaw μ₀ P⟩

theorem lintegral_jointLaw (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y)
    {f : Θ × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂jointLaw μ₀ P = ∫⁻ θ, ∫⁻ y, f (θ, y) ∂(P θ : Measure Y) ∂(μ₀ : Measure Θ) := by
  rw [jointLaw_def, Measure.lintegral_compProd hf]; simp only [StatisticalExperiment.kernel_apply]

theorem integral_jointLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y)
    {f : Θ × Y → E} (hf : Integrable f (jointLaw μ₀ P)) :
    ∫ z, f z ∂jointLaw μ₀ P = ∫ θ, ∫ y, f (θ, y) ∂(P θ : Measure Y) ∂(μ₀ : Measure Θ) := by
  rw [jointLaw_def] at hf ⊢
  rw [Measure.integral_compProd hf]; simp only [StatisticalExperiment.kernel_apply]

theorem ae_jointLaw_iff (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y)
    {p : Θ × Y → Prop} (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂jointLaw μ₀ P, p z) ↔ ∀ᵐ θ ∂(μ₀ : Measure Θ), ∀ᵐ y ∂(P θ : Measure Y), p (θ, y) := by
  rw [jointLaw_def, Measure.ae_compProd_iff hp]; simp only [StatisticalExperiment.kernel_apply]

/-- Marginal data distribution $Q = \int P_\theta \, \mathrm{d}\mu_0(\theta) \in \mathcal{P}(Y)$
induced by $\mu_0$ and $P$. -/
noncomputable def marginalDataLaw (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y) :
    ProbabilityMeasure Y :=
  ⟨P.kernel ∘ₘ (μ₀ : Measure Θ), inferInstance⟩

theorem marginalDataLaw_def (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y) :
    (marginalDataLaw μ₀ P : Measure Y) = P.kernel ∘ₘ (μ₀ : Measure Θ) := by rfl

@[simp]
theorem snd_jointLaw (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y) :
    (jointLaw μ₀ P).snd = (marginalDataLaw μ₀ P : Measure Y) := by
  rw [jointLaw_def, marginalDataLaw_def, Measure.snd_compProd]

theorem hasLaw_snd_jointLaw (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y) :
    HasLaw Prod.snd (marginalDataLaw μ₀ P : Measure Y) (jointLaw μ₀ P) :=
  ⟨measurable_snd.aemeasurable, snd_jointLaw μ₀ P⟩

theorem marginalDataLaw_apply (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y)
    {s : Set Y} (hs : MeasurableSet s) :
    (marginalDataLaw μ₀ P : Measure Y) s = ∫⁻ θ, (P θ : Measure Y) s ∂(μ₀ : Measure Θ) := by
  rw [marginalDataLaw_def, Measure.bind_apply hs P.kernel.aemeasurable]
  simp only [StatisticalExperiment.kernel_apply]

theorem lintegral_marginalDataLaw (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(marginalDataLaw μ₀ P : Measure Y) =
      ∫⁻ θ, ∫⁻ y, f y ∂(P θ : Measure Y) ∂(μ₀ : Measure Θ) := by
  rw [marginalDataLaw_def, Measure.lintegral_bind P.kernel.aemeasurable hf.aemeasurable]
  simp only [StatisticalExperiment.kernel_apply]

theorem integral_marginalDataLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y)
    {f : Y → E} (hf : Integrable f (marginalDataLaw μ₀ P : Measure Y)) :
    ∫ y, f y ∂(marginalDataLaw μ₀ P : Measure Y) =
      ∫ θ, ∫ y, f y ∂(P θ : Measure Y) ∂(μ₀ : Measure Θ) := by
  rw [← snd_jointLaw μ₀ P, Measure.snd] at hf ⊢
  rw [integral_map measurable_snd.aemeasurable hf.1]
  have hf_prod : Integrable (fun z : Θ × Y ↦ f z.2) (jointLaw μ₀ P) := by
    rwa [integrable_map_measure hf.1 measurable_snd.aemeasurable] at hf
  exact integral_jointLaw μ₀ P hf_prod

theorem ae_marginalDataLaw_iff (μ₀ : ProbabilityMeasure Θ) (P : StatisticalExperiment Θ Y)
    {p : Y → Prop} (hp : MeasurableSet {y | p y}) :
    (∀ᵐ y ∂(marginalDataLaw μ₀ P : Measure Y), p y) ↔
      ∀ᵐ θ ∂(μ₀ : Measure Θ), ∀ᵐ y ∂(P θ : Measure Y), p y := by
  rw [marginalDataLaw_def, Measure.ae_comp_iff hp]; simp only [StatisticalExperiment.kernel_apply]

end Setup

/-! ### Regular distributions -/

section RegularDistributions

/-- A probability distribution $\nu \in \mathcal{P}(\Theta)$ is regular with respect to a reference
measure `ref` if it admits a measurable, everywhere strictly positive density $p \colon \Theta \to
(0, \infty)$ such that $\nu = p \cdot \mathrm{ref}$. -/
def IsRegularDist {Θ : Type*} [MeasurableSpace Θ] (ref : Measure Θ)
    (ν : ProbabilityMeasure Θ) : Prop :=
  ∃ p : Θ → ℝ, Measurable p ∧ (∀ θ, 0 < p θ) ∧
    (ν : Measure Θ) = ref.withDensity (fun θ ↦ ENNReal.ofReal (p θ))

theorem isRegularDist_def {Θ : Type*} [MeasurableSpace Θ] (ref : Measure Θ)
    (ν : ProbabilityMeasure Θ) :
    IsRegularDist ref ν ↔ ∃ p : Θ → ℝ, Measurable p ∧ (∀ θ, 0 < p θ) ∧
      (ν : Measure Θ) = ref.withDensity (fun θ ↦ ENNReal.ofReal (p θ)) := by rfl

/-- Set $\mathcal{P}_r(\Theta)$ of probability distributions on $\Theta$ regular with respect to
`ref`. -/
@[expose] def regularDists {Θ : Type*} [MeasurableSpace Θ] (ref : Measure Θ) :
    Set (ProbabilityMeasure Θ) :=
  {ν | IsRegularDist ref ν}

@[simp]
theorem mem_regularDists_iff {Θ : Type*} [MeasurableSpace Θ] {ref : Measure Θ}
    {ν : ProbabilityMeasure Θ} : ν ∈ regularDists ref ↔ IsRegularDist ref ν := by rfl

theorem IsRegularDist.absolutelyContinuous {Θ : Type*} [MeasurableSpace Θ] {ref : Measure Θ}
    {ν : ProbabilityMeasure Θ} (hν : IsRegularDist ref ν) : (ν : Measure Θ) ≪ ref := by
  rcases hν with ⟨p, _, _, hp_eq⟩; rw [hp_eq]; exact withDensity_absolutelyContinuous ref _

theorem IsRegularDist.symm_absolutelyContinuous {Θ : Type*} [MeasurableSpace Θ] {ref : Measure Θ}
    {ν : ProbabilityMeasure Θ} (hν : IsRegularDist ref ν) : ref ≪ (ν : Measure Θ) := by
  rcases hν with ⟨p, hp_meas, hp_pos, hp_eq⟩; rw [hp_eq]
  exact withDensity_absolutelyContinuous' hp_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun θ ↦ (ENNReal.ofReal_pos.mpr (hp_pos θ)).ne')

theorem IsRegularDist.absolutelyContinuous_of_regular {Θ : Type*} [MeasurableSpace Θ]
    {ref : Measure Θ} {μ ν : ProbabilityMeasure Θ}
    (hμ : IsRegularDist ref μ) (hν : IsRegularDist ref ν) :
    (μ : Measure Θ) ≪ (ν : Measure Θ) :=
  hμ.absolutelyContinuous.trans hν.symm_absolutelyContinuous

/-- If $\mathcal{P}_r(\Theta)$ is nonempty (witnessed by $\nu$), then `ref` is $\sigma$-finite. -/
theorem IsRegularDist.sigmaFinite_ref {Θ : Type*} [MeasurableSpace Θ] {ref : Measure Θ}
    {ν : ProbabilityMeasure Θ} (hν : IsRegularDist ref ν) : SigmaFinite ref := by
  rcases hν with ⟨p, hp_meas, hp_pos, hp_eq⟩
  refine ⟨⟨{
    set := fun n : ℕ ↦ {θ : Θ | 1 / ((n : ℝ) + 1) ≤ p θ}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ ?_
    spanning := ?_ }⟩⟩
  · let c : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))
    have hc0 : c ≠ 0 := by simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hmeas : MeasurableSet {θ : Θ | 1 / ((n : ℝ) + 1) ≤ p θ} :=
      measurableSet_le measurable_const hp_meas
    have hmul : c * ref {θ : Θ | 1 / ((n : ℝ) + 1) ≤ p θ} ≤ 1 := by
      calc c * ref {θ : Θ | 1 / ((n : ℝ) + 1) ≤ p θ}
          = ∫⁻ _ in {θ : Θ | 1 / ((n : ℝ) + 1) ≤ p θ}, c ∂ref := by
              rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ θ in {θ : Θ | 1 / ((n : ℝ) + 1) ≤ p θ}, ENNReal.ofReal (p θ) ∂ref :=
              setLIntegral_mono hp_meas.ennreal_ofReal fun _ hθ ↦ ENNReal.ofReal_le_ofReal hθ
        _ = (ν : Measure Θ) {θ : Θ | 1 / ((n : ℝ) + 1) ≤ p θ} := by
              rw [hp_eq, withDensity_apply _ hmeas]
        _ ≤ (ν : Measure Θ) univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc0] at hmul
    exact not_top_lt (hmul.trans_lt ENNReal.one_lt_top)
  · ext θ
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / p θ)
    have hmul := (div_lt_iff₀ (hp_pos θ)).mp (hn.trans (lt_add_one _))
    exact ⟨n, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem IsRegularDist.nullSingletonClass {Θ : Type*} [MeasurableSpace Θ] {ref : Measure Θ}
    [NullSingletonClass ref] {ν : ProbabilityMeasure Θ} (hν : IsRegularDist ref ν) :
    NullSingletonClass (ν : Measure Θ) :=
  ⟨fun x ↦ hν.absolutelyContinuous (measure_singleton x)⟩

/-- When `ref` is $\sigma$-finite, a probability distribution is regular with respect to `ref` if
and only if it is mutually absolutely continuous with `ref`. -/
theorem isRegularDist_iff_mutuallyAbsolutelyContinuous {Θ : Type*} [MeasurableSpace Θ]
    (ref : Measure Θ) [SigmaFinite ref] (ν : ProbabilityMeasure Θ) :
    IsRegularDist ref ν ↔ (ν : Measure Θ) ≪ ref ∧ ref ≪ (ν : Measure Θ) := by
  refine ⟨fun h ↦ ⟨h.absolutelyContinuous, h.symm_absolutelyContinuous⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  classical
  let r : Θ → ℝ≥0∞ := (ν : Measure Θ).rnDeriv ref
  have hr_meas : Measurable r := Measure.measurable_rnDeriv (ν : Measure Θ) ref
  have hr_wd : ref.withDensity r = (ν : Measure Θ) :=
    Measure.withDensity_rnDeriv_eq (ν : Measure Θ) ref h1
  let N0 : Set Θ := {θ | r θ = 0}
  let Ntop : Set Θ := {θ | r θ = ⊤}
  let N : Set Θ := N0 ∪ Ntop
  have hN0_meas : MeasurableSet N0 := hr_meas (measurableSet_singleton 0)
  have hN_meas : MeasurableSet N := hN0_meas.union (hr_meas (measurableSet_singleton ⊤))
  have href_N0 : ref N0 = 0 := h2 <| by
    rw [← hr_wd, withDensity_apply _ hN0_meas]
    exact setLIntegral_eq_zero hN0_meas fun _ hθ ↦ hθ
  have href_Ntop : ref Ntop = 0 := by
    have hlt : ∀ᵐ θ ∂ref, r θ < ⊤ := Measure.rnDeriv_lt_top (ν : Measure Θ) ref
    rw [ae_iff] at hlt
    convert hlt using 2; ext θ; simp [Ntop]
  let p : Θ → ℝ := N.piecewise (fun _ ↦ (1 : ℝ)) (fun θ ↦ (r θ).toReal)
  refine ⟨p, measurable_const.piecewise hN_meas hr_meas.ennreal_toReal,
    fun θ ↦ ?_, ?_⟩
  · by_cases hθ : θ ∈ N
    · simp [p, hθ]
    · rw [show p θ = (r θ).toReal from Set.piecewise_eq_of_notMem _ _ _ hθ]
      simp only [N, N0, Ntop, mem_union, mem_ofPred_eq, not_or] at hθ
      exact ENNReal.toReal_pos hθ.1 hθ.2
  · rw [← hr_wd]
    refine (withDensity_congr_ae ?_).symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (measure_union_null href_N0 href_Ntop)] with θ hθ
    rw [show p θ = (r θ).toReal from Set.piecewise_eq_of_notMem _ _ _ hθ]
    simp only [N0, Ntop, mem_union, mem_ofPred_eq, not_or] at hθ
    exact ENNReal.ofReal_toReal hθ.2

/-- Univariate Gaussian distribution $\mathcal{N}(m, v)$ packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def gaussianRealProb (m : ℝ) (v : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal m v, inferInstance⟩

@[simp]
theorem coe_gaussianRealProb (m : ℝ) (v : ℝ≥0) :
    (gaussianRealProb m v : Measure ℝ) = gaussianReal m v := by rfl

/-- Every non-degenerate univariate Gaussian distribution ($v \neq 0$) is regular with respect to
Lebesgue measure on $\mathbb{R}$. -/
theorem gaussianRealProb_mem_regularDists {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianRealProb m v ∈ regularDists volume := by
  refine ⟨gaussianPDFReal m v, measurable_gaussianPDFReal m v,
    fun x ↦ gaussianPDFReal_pos m v x hv, ?_⟩
  rw [coe_gaussianRealProb, gaussianReal_of_var_ne_zero m hv]; rfl

/-- Standard normal distribution $\mathcal{N}(0, 1)$ on $\mathbb{R}$. -/
noncomputable def stdNormalDist : ProbabilityMeasure ℝ :=
  gaussianRealProb 0 1

theorem stdNormalDist_def : stdNormalDist = gaussianRealProb 0 1 := by rfl

@[simp]
theorem coe_stdNormalDist : (stdNormalDist : Measure ℝ) = gaussianReal 0 1 := by rfl

/-- The standard normal distribution on $\mathbb{R}$ is regular with respect to Lebesgue
measure. -/
theorem stdNormalDist_mem_regularDists : stdNormalDist ∈ regularDists volume :=
  gaussianRealProb_mem_regularDists one_ne_zero

/-- Univariate logistic distribution with location $m$ and scale $s > 0$ packaged as a
`ProbabilityMeasure ℝ`. -/
noncomputable def logisticProb (m s : ℝ) (hs : 0 < s) : ProbabilityMeasure ℝ :=
  ⟨TauCeti.Probability.logisticMeasure m s,
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure hs m⟩

@[simp]
theorem coe_logisticProb (m s : ℝ) (hs : 0 < s) :
    (logisticProb m s hs : Measure ℝ) = TauCeti.Probability.logisticMeasure m s := by rfl

/-- Every logistic distribution with scale $s > 0$ is regular with respect to Lebesgue measure on
$\mathbb{R}$. -/
theorem logisticProb_mem_regularDists (m s : ℝ) (hs : 0 < s) :
    logisticProb m s hs ∈ regularDists volume := by
  refine ⟨TauCeti.Probability.logisticPDFReal m s,
    TauCeti.Probability.measurable_logisticPDFReal m s,
    TauCeti.Probability.logisticPDFReal_pos hs m, ?_⟩
  rw [coe_logisticProb, TauCeti.Probability.logisticMeasure_eq_withDensity m s]
  congr 1
  exact funext (TauCeti.Probability.logisticPDF_eq_ofReal m s)

/-- Product probability measure on `Fin d → ℝ` formed from univariate factors. -/
noncomputable def piProb {d : ℕ} (ν : Fin d → ProbabilityMeasure ℝ) :
    ProbabilityMeasure (Fin d → ℝ) :=
  ⟨Measure.pi fun i ↦ (ν i : Measure ℝ), inferInstance⟩

@[simp]
theorem coe_piProb {d : ℕ} (ν : Fin d → ProbabilityMeasure ℝ) :
    (piProb ν : Measure (Fin d → ℝ)) = Measure.pi fun i ↦ (ν i : Measure ℝ) := by rfl

/-- Pushing a product of regular univariate distributions to `EuclideanSpace ℝ (Fin d)` produces a
Lebesgue-regular distribution on $\mathbb{R}^d$. -/
theorem pi_toLp_mem_regularDists {d : ℕ} (ν : Fin d → ProbabilityMeasure ℝ)
    (hν : ∀ i, ν i ∈ regularDists volume) :
    ProbabilityMeasure.map (piProb ν) (WithLp.toLp 2) ∈
      regularDists (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  choose p hp_meas hp_pos hp_eq using hν
  have _ : ∀ i : Fin d, SigmaFinite (volume.withDensity fun x ↦ ENNReal.ofReal (p i x)) :=
    fun i ↦ by rw [← hp_eq i]; infer_instance
  have hpi : Measure.pi (fun i ↦ (ν i : Measure ℝ)) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i : Fin d, p i (x i))) := by
    simp_rw [hp_eq]
    rw [TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun i ↦ (hp_meas i).ennreal_ofReal)]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hp_pos i (x i)).le).symm
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he_coe : (e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 := rfl
  refine ⟨fun y ↦ ∏ i : Fin d, p i (y i), by fun_prop,
    fun y ↦ Finset.prod_pos fun i _ ↦ hp_pos i (y i), ?_⟩
  ext s hs
  rw [ProbabilityMeasure.toMeasure_map, coe_piProb, ← he_coe, e.measurableEmbedding.map_apply, hpi,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    ← (PiLp.volume_preserving_toLp (Fin d)).map_eq, ← he_coe,
    Measure.restrict_map e.measurable hs, e.measurableEmbedding.lintegral_map]
  rfl

/-- Standard multivariate Gaussian distribution $\mathcal{N}(0, I_d)$ on $\mathbb{R}^d$. -/
noncomputable def stdGaussianProb (d : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩

@[simp]
theorem coe_stdGaussianProb (d : ℕ) :
    (stdGaussianProb d : Measure (EuclideanSpace ℝ (Fin d))) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by rfl

/-- The standard multivariate Gaussian distribution on $\mathbb{R}^d$ is regular with respect to
Lebesgue measure for every $d \in \mathbb{N}$ (including $d = 0$). -/
theorem stdGaussianProb_mem_regularDists (d : ℕ) :
    stdGaussianProb d ∈ regularDists volume := by
  have h := pi_toLp_mem_regularDists (fun _ : Fin d ↦ stdNormalDist)
    (fun _ ↦ stdNormalDist_mem_regularDists)
  have heq : stdGaussianProb d =
      ProbabilityMeasure.map (piProb fun _ : Fin d ↦ stdNormalDist) (WithLp.toLp 2) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_stdGaussianProb, ProbabilityMeasure.toMeasure_map, coe_piProb]
    simp_rw [coe_stdNormalDist]
    exact map_pi_eq_stdGaussian.symm
  rwa [heq]

/-- Multivariate Gaussian distribution $\mathcal{N}(m, S)$ on $\mathbb{R}^d$ packaged as a
`ProbabilityMeasure`. -/
noncomputable def multivariateGaussianProb {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨multivariateGaussian m S, inferInstance⟩

@[simp]
theorem coe_multivariateGaussianProb {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    (multivariateGaussianProb m S : Measure (EuclideanSpace ℝ (Fin d))) =
      multivariateGaussian m S := by rfl

/-- Every multivariate Gaussian distribution $\mathcal{N}(m, S)$ with positive definite covariance
matrix $S$ is regular with respect to Lebesgue measure on $\mathbb{R}^d$. -/
theorem multivariateGaussianProb_mem_regularDists {d : ℕ} {m : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    multivariateGaussianProb m S ∈ regularDists volume := by
  rw [mem_regularDists_iff, isRegularDist_iff_mutuallyAbsolutelyContinuous]
  have hunit_sqrt : IsUnit (CFC.sqrt S) :=
    (CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).mpr hS.isUnit
  let hunit_L : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) :=
    hunit_sqrt.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
  let eL : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofUnit hunit_L.unit
  let T : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    eL.toHomeomorph.toMeasurableEquiv.trans (Homeomorph.addLeft m).toMeasurableEquiv
  have hmap_eq : multivariateGaussian m S = (stdGaussian (EuclideanSpace ℝ (Fin d))).map T := by
    rw [multivariateGaussian]; congr 1
  have hstd := stdGaussianProb_mem_regularDists d
  let D : ℝ := LinearMap.det (eL.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hpos : ENNReal.ofReal |D| ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr (LinearEquiv.isUnit_det' eL.symm.toLinearEquiv).ne_zero
  have hform : ∀ s : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet s →
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).map T) s =
        ENNReal.ofReal |D| * volume s := fun s hs ↦ by
    rw [Measure.map_apply T.measurable hs]
    change volume (eL ⁻¹' ((m + ·) ⁻¹' s)) = _
    rw [Measure.addHaar_preimage_continuousLinearEquiv volume eL,
      (measurePreserving_add_left volume m).measure_preimage hs.nullMeasurableSet]
  have hvol_T : (volume : Measure (EuclideanSpace ℝ (Fin d))).map T ≪ volume ∧
      volume ≪ (volume : Measure (EuclideanSpace ℝ (Fin d))).map T :=
    ⟨Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by rw [hform s hs, h0, mul_zero],
      Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
        rw [hform s hs, mul_eq_zero] at h0; exact h0.resolve_left hpos⟩
  rw [coe_multivariateGaussianProb, hmap_eq]
  refine ⟨Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_,
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  · rw [Measure.map_apply T.measurable hs]
    exact hstd.absolutelyContinuous (by
      have := hvol_T.1 h0; rwa [Measure.map_apply T.measurable hs] at this)
  · apply hvol_T.2
    rw [Measure.map_apply T.measurable hs]
    exact hstd.symm_absolutelyContinuous (by rwa [Measure.map_apply T.measurable hs] at h0)

end RegularDistributions

end Statistics
