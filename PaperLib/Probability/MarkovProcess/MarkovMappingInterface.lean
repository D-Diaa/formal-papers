module

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Martingale.Basic

/-!
# Markov Mapping Interface, Operator Graphs, and Multivalued Martingale Problems

This module provides the abstract operator-theoretic and probabilistic interface for Markov
mapping theorems and generator-projection martingale problems:

* `ProbabilityTheory.OperatorGraph`: an operator $A$ with explicit test-function domain
  $\mathcal{D}(A) \subseteq \mathbb{R}^S$, together with multiplicative closure
  (`OperatorGraph.IsMultClosed`), measure-separating domains (`OperatorGraph.IsSeparating`),
  weight domination (`OperatorGraph.IsDominatedBy`), and rescaling (`OperatorGraph.rescaled`).
* `ProbabilityTheory.IsSectionKernel`: a Markov transition kernel $\alpha : S_0 \rightsquigarrow S$
  forming a stochastic section of a measurable projection $\gamma : S \to S_0$, characterized both
  by bounded measurable test integrals and by the pushforward identity
  $\gamma_* \alpha(y, \cdot) = \delta_y$.
* `ProbabilityTheory.averagedFunction`, `ProbabilityTheory.averagedGenerator`, and
  `ProbabilityTheory.projectedGeneratorRelation`: the projected multivalued generator relation
  $C = \{(\alpha f, \alpha(A f)) : f \in \mathcal{D}(A)\}$ on the quotient state space $S_0$.
* `ProbabilityTheory.IsRelationMartingaleProblemSolution`: solutions to a martingale problem posed
  for a general multivalued generator relation $C \subseteq \mathbb{R}^E \times \mathbb{R}^E$,
  reducing to `ProbabilityTheory.IsMartingaleProblemSolution` when $C$ is the graph of an operator.
* `ProbabilityTheory.IsCadlagMartingaleProblemSolution` and
  `ProbabilityTheory.HasUniqueLawMartingaleProblem`: càdlàg martingale problem solutions with
  prescribed initial distribution and finite-dimensional law uniqueness, together with positive
  and negative separating witnesses.

## Main declarations

* `ProbabilityTheory.OperatorGraph`, `ProbabilityTheory.OperatorGraph.IsMultClosed`,
  `ProbabilityTheory.OperatorGraph.IsSeparating`, `ProbabilityTheory.OperatorGraph.IsDominatedBy`,
  `ProbabilityTheory.OperatorGraph.rescaled`,
  `ProbabilityTheory.OperatorGraph.IsDominatedBy.abs_rescaled_op_le`.
* `ProbabilityTheory.IsSectionKernel`, `ProbabilityTheory.IsSectionKernel.map_eq_dirac`,
  `ProbabilityTheory.isSectionKernel_iff_map_eq_dirac`,
  `ProbabilityTheory.isSectionKernel_id_kernelId`,
  `ProbabilityTheory.not_isSectionKernel_const_of_nontrivial`.
* `ProbabilityTheory.averagedFunction`, `ProbabilityTheory.averagedGenerator`,
  `ProbabilityTheory.projectedGeneratorRelation`, `ProbabilityTheory.operatorGraphRelation`,
  `ProbabilityTheory.IsRelationMartingaleProblemSolution`,
  `ProbabilityTheory.isRelationMartingaleProblemSolution_graph_iff`.
* `ProbabilityTheory.IsCadlagMartingaleProblemSolution`,
  `ProbabilityTheory.HasUniqueLawMartingaleProblem`,
  `ProbabilityTheory.isCadlagMartingaleProblemSolution_const`,
  `ProbabilityTheory.not_isCadlagMartingaleProblemSolution_indicator_Ioi`,
  `ProbabilityTheory.hasUniqueLawMartingaleProblem_zero_sq`,
  `ProbabilityTheory.not_hasUniqueLawMartingaleProblem_empty`.

## Axioms

All results in this module rely strictly on standard Lean axioms.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology

/-! ### Operator graphs, separation, and weight domination -/

section OperatorGraphs

/-- An operator graph $(A, \mathcal{D}(A))$ on real-valued observables over a state space $S$,
consisting of a domain $\mathcal{D}(A) \subseteq \mathbb{R}^S$ and an operator
$A : (S \to \mathbb{R}) \to S \to \mathbb{R}$. -/
@[ext]
structure OperatorGraph (S : Type*) where
  /-- Domain of test observables. -/
  domain : Set (S → ℝ)
  /-- Action of the operator on observables. -/
  op : (S → ℝ) → S → ℝ

namespace OperatorGraph

/-- The domain of an operator graph is multiplicatively closed (an algebra under pointwise
multiplication). -/
def IsMultClosed {S : Type*} (G : OperatorGraph S) : Prop :=
  ∀ f ∈ G.domain, ∀ g ∈ G.domain, (fun x ↦ f x * g x) ∈ G.domain

/-- Definitional formula for `ProbabilityTheory.OperatorGraph.IsMultClosed`. -/
lemma isMultClosed_def {S : Type*} :
    (IsMultClosed : OperatorGraph S → Prop) =
      fun G ↦ ∀ f ∈ G.domain, ∀ g ∈ G.domain, (fun x ↦ f x * g x) ∈ G.domain := by
  funext G
  rw [IsMultClosed]

/-- Characterization of `ProbabilityTheory.OperatorGraph.IsMultClosed`. -/
@[simp, grind =]
lemma isMultClosed_iff {S : Type*} {G : OperatorGraph S} :
    G.IsMultClosed ↔ ∀ f ∈ G.domain, ∀ g ∈ G.domain, (fun x ↦ f x * g x) ∈ G.domain := Iff.rfl

/-- The domain of an operator graph separates probability measures on $S$: any two probability
measures having identical integrals on all $f \in \mathcal{D}(A)$ coincide. -/
def IsSeparating {S : Type*} [MeasurableSpace S] (G : OperatorGraph S) : Prop :=
  ∀ μ ν : Measure S, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    (∀ f ∈ G.domain, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν

/-- Definitional formula for `ProbabilityTheory.OperatorGraph.IsSeparating`. -/
lemma isSeparating_def {S : Type*} [MeasurableSpace S] :
    (IsSeparating : OperatorGraph S → Prop) =
      fun G ↦ ∀ μ ν : Measure S, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        (∀ f ∈ G.domain, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν := by
  funext G
  rw [IsSeparating]

/-- Characterization of `ProbabilityTheory.OperatorGraph.IsSeparating`. -/
@[simp, grind =]
lemma isSeparating_iff {S : Type*} [MeasurableSpace S] {G : OperatorGraph S} :
    G.IsSeparating ↔
      ∀ μ ν : Measure S, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        (∀ f ∈ G.domain, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν := Iff.rfl

/-- An operator graph is dominated by a weight function $\psi : S \to [1, \infty)$ if
$\psi(x) \ge 1$ everywhere and for each $f \in \mathcal{D}(A)$ there exists $c \ge 0$ such that
$|A f(x)| \le c\,\psi(x)$ for all $x \in S$. -/
def IsDominatedBy {S : Type*} (G : OperatorGraph S) (ψ : S → ℝ) : Prop :=
  (∀ x, 1 ≤ ψ x) ∧ ∀ f ∈ G.domain, ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |G.op f x| ≤ c * ψ x

/-- Definitional formula for `ProbabilityTheory.OperatorGraph.IsDominatedBy`. -/
lemma isDominatedBy_def {S : Type*} :
    (IsDominatedBy : OperatorGraph S → (S → ℝ) → Prop) =
      fun G ψ ↦ (∀ x, 1 ≤ ψ x) ∧
        ∀ f ∈ G.domain, ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |G.op f x| ≤ c * ψ x := by
  funext G ψ
  rw [IsDominatedBy]

/-- Characterization of `ProbabilityTheory.OperatorGraph.IsDominatedBy`. -/
@[simp, grind =]
lemma isDominatedBy_iff {S : Type*} {G : OperatorGraph S} {ψ : S → ℝ} :
    G.IsDominatedBy ψ ↔
      (∀ x, 1 ≤ ψ x) ∧ ∀ f ∈ G.domain, ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |G.op f x| ≤ c * ψ x := Iff.rfl

/-- Rescales the operator of an operator graph by dividing pointwise by a weight function $\psi$:
$(A_0 f)(x) = (A f)(x) / \psi(x)$, preserving the domain $\mathcal{D}(A)$. -/
noncomputable def rescaled {S : Type*} (G : OperatorGraph S) (ψ : S → ℝ) : OperatorGraph S :=
  ⟨G.domain, fun f x ↦ G.op f x / ψ x⟩

/-- Definitional formula for `ProbabilityTheory.OperatorGraph.rescaled`. -/
lemma rescaled_def {S : Type*} :
    (rescaled : OperatorGraph S → (S → ℝ) → OperatorGraph S) =
      fun G ψ ↦ ⟨G.domain, fun f x ↦ G.op f x / ψ x⟩ := by
  funext G ψ
  rw [rescaled]

/-- Rescaling preserves the domain of an operator graph. -/
@[simp, grind =]
lemma rescaled_domain {S : Type*} (G : OperatorGraph S) (ψ : S → ℝ) :
    (G.rescaled ψ).domain = G.domain := by
  rw [rescaled]

/-- Pointwise evaluation of the rescaled operator. -/
@[simp, grind =]
lemma rescaled_op {S : Type*} (G : OperatorGraph S) (ψ : S → ℝ) (f : S → ℝ) (x : S) :
    (G.rescaled ψ).op f x = G.op f x / ψ x := by
  rw [rescaled]

/-- Rescaling preserves multiplicative closure of the domain. -/
lemma isMultClosed_rescaled {S : Type*} (G : OperatorGraph S) (ψ : S → ℝ) :
    (G.rescaled ψ).IsMultClosed ↔ G.IsMultClosed := by
  simp [isMultClosed_iff, rescaled_domain]

/-- Rescaling preserves the measure-separating property of the domain. -/
lemma isSeparating_rescaled {S : Type*} [MeasurableSpace S] (G : OperatorGraph S) (ψ : S → ℝ) :
    (G.rescaled ψ).IsSeparating ↔ G.IsSeparating := by
  simp [isSeparating_iff, rescaled_domain]

/-- If an operator graph $G$ is dominated by $\psi \ge 1$, then its $\psi$-rescaled operator
maps every $f \in \mathcal{D}(A)$ to a uniformly bounded function. -/
theorem IsDominatedBy.abs_rescaled_op_le {S : Type*} {G : OperatorGraph S} {ψ : S → ℝ}
    (hG : G.IsDominatedBy ψ) {f : S → ℝ} (hf : f ∈ G.domain) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |(G.rescaled ψ).op f x| ≤ c := by
  obtain ⟨c, hc, hbound⟩ := hG.2 f hf
  refine ⟨c, hc, fun x ↦ ?_⟩
  have hψpos : 0 < ψ x := lt_of_lt_of_le zero_lt_one (hG.1 x)
  rw [rescaled_op, abs_div, abs_of_pos hψpos, div_le_iff₀ hψpos]
  exact hbound x

/-- If $G$ is dominated by $\psi$, then `G.rescaled ψ` is dominated by the constant weight $1$. -/
theorem IsDominatedBy.rescaled_isDominatedBy_one {S : Type*} {G : OperatorGraph S} {ψ : S → ℝ}
    (hG : G.IsDominatedBy ψ) :
    (G.rescaled ψ).IsDominatedBy (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ le_rfl, fun f hf ↦ ?_⟩
  obtain ⟨c, hc, hbound⟩ := hG.abs_rescaled_op_le hf
  exact ⟨c, hc, fun x ↦ by simpa using hbound x⟩

/-- The zero operator graph on the full observable space $S \to \mathbb{R}$. -/
def zero (S : Type*) : OperatorGraph S :=
  ⟨Set.univ, fun _ _ ↦ 0⟩

/-- Definitional formula for `ProbabilityTheory.OperatorGraph.zero`. -/
lemma zero_def (S : Type*) : zero S = ⟨Set.univ, fun _ _ ↦ 0⟩ := by
  rw [zero]

/-- The domain of `OperatorGraph.zero` is `Set.univ`. -/
@[simp, grind =]
lemma zero_domain (S : Type*) : (zero S).domain = Set.univ := by
  rw [zero]

/-- The operator of `OperatorGraph.zero` vanishes identically. -/
@[simp, grind =]
lemma zero_op (S : Type*) (f : S → ℝ) (x : S) : (zero S).op f x = 0 := by
  rw [zero]

/-- The full-domain zero operator graph is multiplicatively closed. -/
theorem isMultClosed_zero (S : Type*) : (zero S).IsMultClosed := by
  intro _ _ _ _
  rw [zero_domain]
  trivial

/-- The full-domain zero operator graph is dominated by the constant weight $1$. -/
theorem isDominatedBy_zero_one (S : Type*) : (zero S).IsDominatedBy (fun _ ↦ 1) :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ ⟨0, le_rfl, fun _ ↦ by simp [zero_op]⟩⟩

/-- The full-domain zero operator graph separates probability measures on any measurable space. -/
theorem isSeparating_zero (S : Type*) [MeasurableSpace S] : (zero S).IsSeparating := by
  intro μ ν _ _ h
  ext A hA
  have hind := h (A.indicator 1) (by rw [zero_domain]; trivial)
  simp only [integral_indicator_one hA, Measure.real_def] at hind
  have hμ : μ A ≠ ⊤ := measure_ne_top μ A
  have hν : ν A ≠ ⊤ := measure_ne_top ν A
  exact (ENNReal.toReal_eq_toReal_iff' hμ hν).mp hind

/-- On any nontrivial space with measurable singletons, the domain of constant functions fails to
separate probability measures. -/
theorem not_isSeparating_const_of_nontrivial {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nontrivial S] :
    ¬ ({ domain := {f : S → ℝ | ∃ c : ℝ, f = fun _ ↦ c}, op := fun _ _ ↦ 0 } :
        OperatorGraph S).IsSeparating := by
  intro hsep
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  have heq : (Measure.dirac x : Measure S) = Measure.dirac y := by
    refine hsep (Measure.dirac x) (Measure.dirac y) inferInstance inferInstance ?_
    rintro f ⟨c, rfl⟩
    simp
  have hmass := congrArg (fun μ : Measure S ↦ μ {x}) heq
  rw [Measure.dirac_apply' x (measurableSet_singleton x),
    Measure.dirac_apply' y (measurableSet_singleton x)] at hmass
  have hnot : y ∉ ({x} : Set S) := hxy.symm
  simp [hnot] at hmass

end OperatorGraph

end OperatorGraphs

/-! ### Stochastic section kernels -/

section SectionKernels

/-- A Markov transition kernel $\alpha : S_0 \rightsquigarrow S$ is a stochastic section of a
measurable projection $\gamma : S \to S_0$ if for every $y \in S_0$ and every bounded measurable
function $h : S_0 \to \mathbb{R}$, $\int_S h(\gamma(x))\,\alpha(y, \mathrm{d}x) = h(y)$. -/
def IsSectionKernel {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (γ : S → S₀) (α : Kernel S₀ S) : Prop :=
  IsMarkovKernel α ∧ Measurable γ ∧
    ∀ y : S₀, ∀ h : S₀ → ℝ, Measurable h → (∃ C, ∀ z, |h z| ≤ C) →
      ∫ x, h (γ x) ∂(α y) = h y

/-- Definitional formula for `ProbabilityTheory.IsSectionKernel`. -/
lemma isSectionKernel_def {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀] :
    (IsSectionKernel : (S → S₀) → Kernel S₀ S → Prop) =
      fun γ α ↦ IsMarkovKernel α ∧ Measurable γ ∧
        ∀ y : S₀, ∀ h : S₀ → ℝ, Measurable h → (∃ C, ∀ z, |h z| ≤ C) →
          ∫ x, h (γ x) ∂(α y) = h y := by
  funext γ α
  rw [IsSectionKernel]

/-- Characterization of `ProbabilityTheory.IsSectionKernel`. -/
@[simp, grind =]
lemma isSectionKernel_iff {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    {γ : S → S₀} {α : Kernel S₀ S} :
    IsSectionKernel γ α ↔
      IsMarkovKernel α ∧ Measurable γ ∧
        ∀ y : S₀, ∀ h : S₀ → ℝ, Measurable h → (∃ C, ∀ z, |h z| ≤ C) →
          ∫ x, h (γ x) ∂(α y) = h y := Iff.rfl

/-- A section kernel is a Markov kernel. -/
theorem IsSectionKernel.isMarkovKernel {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    {γ : S → S₀} {α : Kernel S₀ S} (h : IsSectionKernel γ α) : IsMarkovKernel α :=
  h.1

/-- The projection map associated with a section kernel is measurable. -/
theorem IsSectionKernel.measurable {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    {γ : S → S₀} {α : Kernel S₀ S} (h : IsSectionKernel γ α) : Measurable γ :=
  h.2.1

/-- The integral identity $\int_S h(\gamma(x))\,\alpha(y, \mathrm{d}x) = h(y)$ for bounded
measurable $h : S_0 \to \mathbb{R}$. -/
theorem IsSectionKernel.integral_comp_eq {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    {γ : S → S₀} {α : Kernel S₀ S} (h : IsSectionKernel γ α) (y : S₀)
    {f : S₀ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ z, |f z| ≤ C) :
    ∫ x, f (γ x) ∂(α y) = f y :=
  h.2.2 y f hf_meas hf_bdd

/-- Pushing forward a section kernel $\alpha(y, \cdot)$ along the projection $\gamma$ recovers
the Dirac measure $\delta_y$. -/
theorem IsSectionKernel.map_eq_dirac {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    {γ : S → S₀} {α : Kernel S₀ S} (h : IsSectionKernel γ α) (y : S₀) :
    (α y).map γ = Measure.dirac y := by
  have : IsMarkovKernel α := h.1
  have : IsProbabilityMeasure ((α y).map γ) :=
    ⟨by rw [Measure.map_apply h.2.1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  ext A hA
  have hind_meas : Measurable (A.indicator (1 : S₀ → ℝ)) :=
    measurable_const.indicator hA
  have hind_bdd : ∃ C, ∀ z, |A.indicator (1 : S₀ → ℝ) z| ≤ C := by
    refine ⟨1, fun z ↦ ?_⟩
    by_cases hz : z ∈ A <;> simp [hz]
  have hint := h.integral_comp_eq y hind_meas hind_bdd
  have hmap : ∫ z, A.indicator (1 : S₀ → ℝ) z ∂((α y).map γ) =
      ∫ x, A.indicator (1 : S₀ → ℝ) (γ x) ∂(α y) :=
    integral_map h.2.1.aemeasurable hind_meas.aestronglyMeasurable
  have hreal : ((α y).map γ).real A = (Measure.dirac y).real A := by
    rw [← integral_indicator_one hA, hmap, hint]
    symm
    rw [Measure.real_def, Measure.dirac_apply' y hA]
    by_cases hy : y ∈ A <;> simp [hy]
  have h1 : (α y).map γ A ≠ ⊤ := measure_ne_top _ A
  have h2 : (Measure.dirac y : Measure S₀) A ≠ ⊤ := measure_ne_top _ A
  exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp hreal

/-- A Markov kernel $\alpha$ is a section kernel for a measurable map $\gamma$ if and only if
$\gamma_* \alpha(y, \cdot) = \delta_y$ for every $y \in S_0$. -/
theorem isSectionKernel_iff_map_eq_dirac {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    {γ : S → S₀} {α : Kernel S₀ S} :
    IsSectionKernel γ α ↔
      IsMarkovKernel α ∧ Measurable γ ∧ ∀ y : S₀, (α y).map γ = Measure.dirac y := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.map_eq_dirac⟩, ?_⟩
  rintro ⟨hM, hγ, hmap⟩
  refine ⟨hM, hγ, fun y f hf_meas _ ↦ ?_⟩
  have h1 : ∫ x, f (γ x) ∂(α y) = ∫ z, f z ∂((α y).map γ) :=
    (integral_map hγ.aemeasurable hf_meas.aestronglyMeasurable).symm
  rw [h1, hmap y, integral_dirac' _ y hf_meas.stronglyMeasurable]

/-- The identity kernel `Kernel.id` is a section kernel for `id`. -/
theorem isSectionKernel_id_kernelId {S : Type*} [MeasurableSpace S] :
    IsSectionKernel (id : S → S) Kernel.id := by
  rw [isSectionKernel_iff_map_eq_dirac]
  refine ⟨inferInstance, measurable_id, fun y ↦ ?_⟩
  simp [Kernel.id_apply]

/-- No Markov kernel can be a section kernel of a constant map into a nontrivial measurable space
with measurable singletons. -/
theorem not_isSectionKernel_const_of_nontrivial {S S₀ : Type*}
    [MeasurableSpace S] [MeasurableSpace S₀] [MeasurableSingletonClass S₀]
    [Nontrivial S₀] (c : S₀) (α : Kernel S₀ S) :
    ¬ IsSectionKernel (fun _ : S ↦ c) α := by
  intro h
  have : IsMarkovKernel α := h.1
  obtain ⟨y, hy⟩ := exists_ne c
  have hmap := h.map_eq_dirac y
  have hmass := congrArg (fun μ : Measure S₀ ↦ μ {c}) hmap
  rw [Measure.map_apply measurable_const (measurableSet_singleton c),
    Measure.dirac_apply' y (measurableSet_singleton c)] at hmass
  have hpre : ((fun _ : S ↦ c) ⁻¹' ({c} : Set S₀)) = Set.univ := by ext; simp
  rw [hpre, measure_univ] at hmass
  simp [hy] at hmass

end SectionKernels

/-! ### Averaged observables, projected generator relations, and martingale problems -/

section ProjectedMartingaleProblems

/-- Averages an observable $f : S \to \mathbb{R}$ against a transition kernel
$\alpha : S_0 \rightsquigarrow S$: $(\alpha f)(y) = \int_S f(z)\,\alpha(y, \mathrm{d}z)$. -/
noncomputable def averagedFunction {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) (f : S → ℝ) (y : S₀) : ℝ :=
  ∫ z, f z ∂(α y)

/-- Definitional formula for `ProbabilityTheory.averagedFunction`. -/
lemma averagedFunction_def {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) (f : S → ℝ) :
    averagedFunction α f = fun y ↦ ∫ z, f z ∂(α y) := by
  funext y
  rw [averagedFunction]

/-- Pointwise evaluation of `ProbabilityTheory.averagedFunction`. -/
@[simp, grind =]
lemma averagedFunction_apply {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) (f : S → ℝ) (y : S₀) :
    averagedFunction α f y = ∫ z, f z ∂(α y) := by
  rw [averagedFunction]

/-- Averaging the zero function gives zero. -/
lemma averagedFunction_zero {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) (y : S₀) :
    averagedFunction α (0 : S → ℝ) y = 0 := by
  simp [averagedFunction_apply]

/-- A Markov kernel fixes constant functions under averaging. -/
lemma averagedFunction_const {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) [IsMarkovKernel α] (c : ℝ) (y : S₀) :
    averagedFunction α (fun _ ↦ c) y = c := by
  simp [averagedFunction_apply]

/-- Averaging commutes with scalar multiplication. -/
theorem averagedFunction_const_mul {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) (c : ℝ) (f : S → ℝ) (y : S₀) :
    averagedFunction α (fun z ↦ c * f z) y = c * averagedFunction α f y := by
  rw [averagedFunction_apply, averagedFunction_apply, integral_const_mul]

/-- Averaging is additive on integrable observables. -/
theorem averagedFunction_add {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) {f g : S → ℝ} {y : S₀}
    (hf : Integrable f (α y)) (hg : Integrable g (α y)) :
    averagedFunction α (fun z ↦ f z + g z) y =
      averagedFunction α f y + averagedFunction α g y := by
  rw [averagedFunction_apply, averagedFunction_apply, averagedFunction_apply, integral_add hf hg]

/-- A section kernel $\alpha$ for $\gamma$ satisfies $\alpha(h \circ \gamma) = h$ for every
bounded measurable $h : S_0 \to \mathbb{R}$. -/
theorem IsSectionKernel.averagedFunction_comp {S S₀ : Type*}
    [MeasurableSpace S] [MeasurableSpace S₀] {γ : S → S₀} {α : Kernel S₀ S}
    (h : IsSectionKernel γ α) {f : S₀ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C, ∀ z, |f z| ≤ C) (y : S₀) :
    averagedFunction α (f ∘ γ) y = f y :=
  h.integral_comp_eq y hf_meas hf_bdd

/-- Averages the generator action $A f$ against a kernel $\alpha$:
$(\alpha(A f))(y) = \int_S (A f)(z)\,\alpha(y, \mathrm{d}z)$. -/
noncomputable def averagedGenerator {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) (A : (S → ℝ) → S → ℝ) (f : S → ℝ) (y : S₀) : ℝ :=
  ∫ z, A f z ∂(α y)

/-- Definitional formula for `ProbabilityTheory.averagedGenerator`. -/
lemma averagedGenerator_def {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) (A : (S → ℝ) → S → ℝ) (f : S → ℝ) :
    averagedGenerator α A f = fun y ↦ ∫ z, A f z ∂(α y) := by
  funext y
  rw [averagedGenerator]

/-- Pointwise evaluation of `ProbabilityTheory.averagedGenerator`. -/
@[simp, grind =]
lemma averagedGenerator_apply {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) (A : (S → ℝ) → S → ℝ) (f : S → ℝ) (y : S₀) :
    averagedGenerator α A f y = ∫ z, A f z ∂(α y) := by
  rw [averagedGenerator]

/-- `averagedGenerator α A f` agrees with `averagedFunction α (A f)`. -/
theorem averagedGenerator_eq_averagedFunction {S S₀ : Type*}
    [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) (A : (S → ℝ) → S → ℝ) (f : S → ℝ) :
    averagedGenerator α A f = averagedFunction α (A f) := by
  funext y
  rw [averagedGenerator_apply, averagedFunction_apply]

/-- The projected multivalued generator relation
$C = \{(\alpha f, \alpha(A f)) : f \in \mathcal{D}(A)\}$ on the quotient state space $S_0$. -/
def projectedGeneratorRelation {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    (α : Kernel S₀ S) (G : OperatorGraph S) : Set ((S₀ → ℝ) × (S₀ → ℝ)) :=
  {p | ∃ f ∈ G.domain, p = (averagedFunction α f, averagedGenerator α G.op f)}

/-- Definitional formula for `ProbabilityTheory.projectedGeneratorRelation`. -/
lemma projectedGeneratorRelation_def {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀] :
    (projectedGeneratorRelation :
      Kernel S₀ S → OperatorGraph S → Set ((S₀ → ℝ) × (S₀ → ℝ))) =
      fun α G ↦ {p | ∃ f ∈ G.domain, p = (averagedFunction α f, averagedGenerator α G.op f)} := by
  funext α G
  rw [projectedGeneratorRelation]

/-- Membership characterization for `ProbabilityTheory.projectedGeneratorRelation`. -/
@[simp, grind =]
lemma mem_projectedGeneratorRelation_iff {S S₀ : Type*} [MeasurableSpace S] [MeasurableSpace S₀]
    {α : Kernel S₀ S} {G : OperatorGraph S} {p : (S₀ → ℝ) × (S₀ → ℝ)} :
    p ∈ projectedGeneratorRelation α G ↔
      ∃ f ∈ G.domain, p = (averagedFunction α f, averagedGenerator α G.op f) := Iff.rfl

/-- The graph relation $\{(f, L f) : f \in \mathcal{D}\}$ associated with a single-valued operator
$L$ on domain $\mathcal{D}$. -/
def operatorGraphRelation {E : Type*} (L : (E → ℝ) → E → ℝ) (𝒟 : Set (E → ℝ)) :
    Set ((E → ℝ) × (E → ℝ)) :=
  {p | ∃ f ∈ 𝒟, p = (f, L f)}

/-- Definitional formula for `ProbabilityTheory.operatorGraphRelation`. -/
lemma operatorGraphRelation_def {E : Type*} :
    (operatorGraphRelation : ((E → ℝ) → E → ℝ) → Set (E → ℝ) → Set ((E → ℝ) × (E → ℝ))) =
      fun L 𝒟 ↦ {p | ∃ f ∈ 𝒟, p = (f, L f)} := by
  funext L 𝒟
  rw [operatorGraphRelation]

/-- Membership characterization for `ProbabilityTheory.operatorGraphRelation`. -/
@[simp, grind =]
lemma mem_operatorGraphRelation_iff {E : Type*} {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)}
    {p : (E → ℝ) × (E → ℝ)} :
    p ∈ operatorGraphRelation L 𝒟 ↔ ∃ f ∈ 𝒟, p = (f, L f) := Iff.rfl

/-- A process $X : \mathbb{R}_{\ge 0} \to \Omega \to E$ solves the martingale problem for a
multivalued generator relation $C \subseteq \mathbb{R}^E \times \mathbb{R}^E$ relative to a
filtration $\mathcal{F}$ under $P$ if for every $(f, g) \in C$, $s \mapsto g(X_s(\omega))$ is
almost surely interval-integrable on $[0, t]$ and
$t \mapsto f(X_t) - f(X_0) - \int_0^t g(X_s)\,\mathrm{d}s$ is an $\mathcal{F}$-martingale. -/
def IsRelationMartingaleProblemSolution {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    (C : Set ((E → ℝ) × (E → ℝ))) (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop :=
  ∀ ⦃f g : E → ℝ⦄, (f, g) ∈ C →
    (∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      IntervalIntegrable (fun s : ℝ ↦ g (X s.toNNReal ω)) volume 0 (t : ℝ)) ∧
    Martingale (fun t ω ↦
      f (X t ω) - f (X 0 ω) - ∫ s in (0 : ℝ)..(t : ℝ), g (X s.toNNReal ω)) ℱ P

/-- Definitional formula for `ProbabilityTheory.IsRelationMartingaleProblemSolution`. -/
lemma isRelationMartingaleProblemSolution_def {E Ω : Type*} {mΩ : MeasurableSpace Ω} :
    (IsRelationMartingaleProblemSolution :
      Set ((E → ℝ) × (E → ℝ)) → Filtration ℝ≥0 mΩ → (ℝ≥0 → Ω → E) → Measure Ω → Prop) =
      fun (C : Set ((E → ℝ) × (E → ℝ))) (ℱ : Filtration ℝ≥0 mΩ)
          (X : ℝ≥0 → Ω → E) (P : Measure Ω) ↦
        ∀ ⦃f g : E → ℝ⦄, (f, g) ∈ C →
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P,
            IntervalIntegrable (fun s : ℝ ↦ g (X s.toNNReal ω)) volume 0 (t : ℝ)) ∧
          Martingale (fun t ω ↦
            f (X t ω) - f (X 0 ω) - ∫ s in (0 : ℝ)..(t : ℝ), g (X s.toNNReal ω)) ℱ P := by
  funext C ℱ X P
  rw [IsRelationMartingaleProblemSolution]

/-- Characterization of `ProbabilityTheory.IsRelationMartingaleProblemSolution`. -/
@[simp, grind =]
lemma isRelationMartingaleProblemSolution_iff {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    {C : Set ((E → ℝ) × (E → ℝ))} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {P : Measure Ω} :
    IsRelationMartingaleProblemSolution C ℱ X P ↔
      ∀ ⦃f g : E → ℝ⦄, (f, g) ∈ C →
        (∀ t : ℝ≥0, ∀ᵐ ω ∂P,
          IntervalIntegrable (fun s : ℝ ↦ g (X s.toNNReal ω)) volume 0 (t : ℝ)) ∧
        Martingale (fun t ω ↦
          f (X t ω) - f (X 0 ω) - ∫ s in (0 : ℝ)..(t : ℝ), g (X s.toNNReal ω)) ℱ P := Iff.rfl

/-- For the graph relation $C = \{(f, L f) : f \in \mathcal{D}\}$ of a single-valued operator $L$,
solving the multivalued martingale problem is equivalent to solving the Stroock–Varadhan
martingale problem `IsMartingaleProblemSolution L 𝒟 ℱ X P`. -/
theorem isRelationMartingaleProblemSolution_graph_iff {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {P : Measure Ω} :
    IsRelationMartingaleProblemSolution (operatorGraphRelation L 𝒟) ℱ X P ↔
      IsMartingaleProblemSolution L 𝒟 ℱ X P := by
  constructor
  · intro h f hf
    have hmem : (f, L f) ∈ operatorGraphRelation L 𝒟 := ⟨f, hf, rfl⟩
    simpa [dynkinProcess_def] using h hmem
  · intro h f g hfg
    rcases hfg with ⟨f', hf', hpair⟩
    have hf_eq : f = f' := (Prod.mk.inj hpair).1
    have hg_eq : g = L f' := (Prod.mk.inj hpair).2
    subst hf_eq
    subst hg_eq
    simpa [dynkinProcess_def] using h hf'

/-- Antitonicity of multivalued martingale problem solutions in the generator relation $C$. -/
theorem IsRelationMartingaleProblemSolution.mono {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    {C₁ C₂ : Set ((E → ℝ) × (E → ℝ))} (hsub : C₁ ⊆ C₂) {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {P : Measure Ω}
    (h : IsRelationMartingaleProblemSolution C₂ ℱ X P) :
    IsRelationMartingaleProblemSolution C₁ ℱ X P :=
  fun _ _ hfg ↦ h (hsub hfg)

/-- Every process solves the multivalued martingale problem for the empty relation. -/
theorem isRelationMartingaleProblemSolution_empty {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → E) (P : Measure Ω) :
    IsRelationMartingaleProblemSolution (∅ : Set ((E → ℝ) × (E → ℝ))) ℱ X P :=
  fun _ _ hfg ↦ False.elim hfg

end ProjectedMartingaleProblems

/-! ### Càdlàg martingale problem solutions and law uniqueness -/

section CadlagAndLawUniqueness

/-- A càdlàg solution to the $(L, \mathcal{D}, \mu_0)$-martingale problem on a filtered probability
space $(\Omega, \mathcal{F}, P)$ is a process $X$ with càdlàg sample paths solving
`IsMartingaleProblemSolution L 𝒟 ℱ X P` with almost everywhere measurable $X_0$ and initial
distribution $P \circ X_0^{-1} = \mu_0$. -/
def IsCadlagMartingaleProblemSolution {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} (L : (E → ℝ) → E → ℝ) (𝒟 : Set (E → ℝ)) (μ₀ : Measure E)
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    IsMartingaleProblemSolution L 𝒟 ℱ X P ∧
    (∀ ω, IsCadlag (fun t ↦ X t ω)) ∧
    AEMeasurable (X 0) P ∧
    P.map (X 0) = μ₀

/-- Definitional formula for `ProbabilityTheory.IsCadlagMartingaleProblemSolution`. -/
lemma isCadlagMartingaleProblemSolution_def {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} :
    (IsCadlagMartingaleProblemSolution :
      ((E → ℝ) → E → ℝ) → Set (E → ℝ) → Measure E →
        Filtration ℝ≥0 mΩ → (ℝ≥0 → Ω → E) → Measure Ω → Prop) =
      fun L 𝒟 μ₀ ℱ X P ↦
        IsProbabilityMeasure P ∧
          IsMartingaleProblemSolution L 𝒟 ℱ X P ∧
          (∀ ω, IsCadlag (fun t ↦ X t ω)) ∧
          AEMeasurable (X 0) P ∧
          P.map (X 0) = μ₀ := by
  funext L 𝒟 μ₀ ℱ X P
  rw [IsCadlagMartingaleProblemSolution]

/-- Characterization of `ProbabilityTheory.IsCadlagMartingaleProblemSolution`. -/
@[simp, grind =]
lemma isCadlagMartingaleProblemSolution_iff {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)} {μ₀ : Measure E}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {P : Measure Ω} :
    IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ X P ↔
      IsProbabilityMeasure P ∧
        IsMartingaleProblemSolution L 𝒟 ℱ X P ∧
        (∀ ω, IsCadlag (fun t ↦ X t ω)) ∧
        AEMeasurable (X 0) P ∧
        P.map (X 0) = μ₀ := Iff.rfl

/-- Bundles the sample path $t \mapsto X_t(\omega)$ of a càdlàg martingale problem solution as an
element of `ProbabilityTheory.SkorokhodSpace E`. -/
def IsCadlagMartingaleProblemSolution.toSkorokhodPath {E Ω : Type*}
    [TopologicalSpace E] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)} {μ₀ : Measure E}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {P : Measure Ω}
    (hX : IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ X P) (ω : Ω) : SkorokhodSpace E :=
  ⟨fun t ↦ X t ω, hX.2.2.1 ω⟩

/-- Definitional formula for
`ProbabilityTheory.IsCadlagMartingaleProblemSolution.toSkorokhodPath`. -/
lemma IsCadlagMartingaleProblemSolution.toSkorokhodPath_def {E Ω : Type*}
    [TopologicalSpace E] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)} {μ₀ : Measure E}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {P : Measure Ω}
    (hX : IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ X P) :
    hX.toSkorokhodPath =
      fun ω ↦ ⟨fun t ↦ X t ω, (isCadlagMartingaleProblemSolution_iff.mp hX).2.2.1 ω⟩ := by
  funext ω
  rw [toSkorokhodPath]

/-- Pointwise evaluation of `IsCadlagMartingaleProblemSolution.toSkorokhodPath`. -/
@[simp, grind =]
lemma IsCadlagMartingaleProblemSolution.toSkorokhodPath_apply {E Ω : Type*}
    [TopologicalSpace E] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)} {μ₀ : Measure E}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {P : Measure Ω}
    (hX : IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ X P) (ω : Ω) (t : ℝ≥0) :
    hX.toSkorokhodPath ω t = X t ω := by
  rw [toSkorokhodPath]
  rfl

/-- A constant process $X_t(\omega) = x_0$ is a càdlàg martingale problem solution for the zero
generator on any domain $\mathcal{D}$ with initial law $\delta_{x_0}$. -/
theorem isCadlagMartingaleProblemSolution_const {E Ω : Type*}
    [TopologicalSpace E] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (𝒟 : Set (E → ℝ)) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] (x₀ : E) :
    IsCadlagMartingaleProblemSolution (fun _ _ ↦ 0) 𝒟 (Measure.dirac x₀) ℱ
      (fun _ _ ↦ x₀) P := by
  refine ⟨inferInstance, ?_, fun _ ↦ continuous_const.isCadlag, aemeasurable_const, ?_⟩
  · intro f _
    refine ⟨fun t ↦ Eventually.of_forall fun _ ↦ intervalIntegrable_const, ?_⟩
    have hzero : dynkinProcess (fun _ _ ↦ 0) (fun (_ : ℝ≥0) (_ : Ω) ↦ x₀) f = 0 := by
      ext t ω
      simp [dynkinProcess_apply]
    rw [hzero]
    exact martingale_zero ℝ ℱ P
  · rw [Measure.map_const, measure_univ, one_smul]

/-- A deterministic jump process $X_t(\omega) = \mathbf{1}_{(1, \infty)}(t)$ fails to be a càdlàg
martingale problem solution because its path is not right-continuous at $t = 1$. -/
theorem not_isCadlagMartingaleProblemSolution_indicator_Ioi {Ω : Type*} [Nonempty Ω]
    {mΩ : MeasurableSpace Ω} (L : (ℝ → ℝ) → ℝ → ℝ) (𝒟 : Set (ℝ → ℝ)) (μ₀ : Measure ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ¬ IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ
      (fun (t : ℝ≥0) (_ : Ω) ↦ if (1 : ℝ≥0) < t then (1 : ℝ) else 0) P := by
  intro h
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  exact not_isCadlag_indicator_Ioi_one (h.2.2.1 ω₀)

/-- Uniqueness of finite-dimensional distributions for càdlàg solutions of the
$(L, \mathcal{D}, \mu_0)$-martingale problem across probability spaces in universe `u`. -/
def HasUniqueLawMartingaleProblem.{u, v} {E : Type v} [TopologicalSpace E] [MeasurableSpace E]
    (L : (E → ℝ) → E → ℝ) (𝒟 : Set (E → ℝ)) (μ₀ : Measure E) : Prop :=
  ∀ {Ω₁ Ω₂ : Type u} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {X₁ : ℝ≥0 → Ω₁ → E} {X₂ : ℝ≥0 → Ω₂ → E} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂},
    IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ₁ X₁ P₁ →
    IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ₂ X₂ P₂ →
    ∀ (n : ℕ) (t : Fin n → ℝ≥0),
      P₁.map (fun ω i ↦ X₁ (t i) ω) = P₂.map (fun ω i ↦ X₂ (t i) ω)

/-- Definitional formula for `ProbabilityTheory.HasUniqueLawMartingaleProblem`. -/
lemma hasUniqueLawMartingaleProblem_def.{u, v} {E : Type v} [TopologicalSpace E]
    [MeasurableSpace E] :
    (HasUniqueLawMartingaleProblem.{u, v} :
      ((E → ℝ) → E → ℝ) → Set (E → ℝ) → Measure E → Prop) =
      fun L 𝒟 μ₀ ↦
        ∀ {Ω₁ Ω₂ : Type u} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
          {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
          {X₁ : ℝ≥0 → Ω₁ → E} {X₂ : ℝ≥0 → Ω₂ → E} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂},
          IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ₁ X₁ P₁ →
          IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ₂ X₂ P₂ →
          ∀ (n : ℕ) (t : Fin n → ℝ≥0),
            P₁.map (fun ω i ↦ X₁ (t i) ω) = P₂.map (fun ω i ↦ X₂ (t i) ω) := by
  funext L 𝒟 μ₀
  rw [HasUniqueLawMartingaleProblem]

/-- Characterization of `ProbabilityTheory.HasUniqueLawMartingaleProblem`. -/
@[simp, grind =]
lemma hasUniqueLawMartingaleProblem_iff.{u, v} {E : Type v} [TopologicalSpace E]
    [MeasurableSpace E] {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)} {μ₀ : Measure E} :
    HasUniqueLawMartingaleProblem.{u, v} L 𝒟 μ₀ ↔
      ∀ {Ω₁ Ω₂ : Type u} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
        {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
        {X₁ : ℝ≥0 → Ω₁ → E} {X₂ : ℝ≥0 → Ω₂ → E} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂},
        IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ₁ X₁ P₁ →
        IsCadlagMartingaleProblemSolution L 𝒟 μ₀ ℱ₂ X₂ P₂ →
        ∀ (n : ℕ) (t : Fin n → ℝ≥0),
          P₁.map (fun ω i ↦ X₁ (t i) ω) = P₂.map (fun ω i ↦ X₂ (t i) ω) := Iff.rfl

private lemma ae_eq_zero_of_zero_sq_solution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsCadlagMartingaleProblemSolution (fun _ _ ↦ 0) {fun x : ℝ ↦ x ^ 2}
      (Measure.dirac (0 : ℝ)) ℱ X P) (t : ℝ≥0) :
    (fun ω ↦ X t ω) =ᵐ[P] 0 := by
  have : IsProbabilityMeasure P := hX.1
  have hX0_aem : AEMeasurable (X 0) P := hX.2.2.2.1
  have hX0_zero : (fun ω ↦ X 0 ω) =ᵐ[P] 0 := by
    have hmeas_compl : P {ω | X 0 ω ≠ 0} = 0 := by
      have hset : {ω | X 0 ω ≠ 0} = X 0 ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
      rw [hset, ← Measure.map_apply_of_aemeasurable hX0_aem (measurableSet_singleton 0).compl,
        hX.2.2.2.2, Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0).compl]
      simp
    exact ae_iff.mpr hmeas_compl
  have hmart := (hX.2.1 (Set.mem_singleton (fun x : ℝ ↦ x ^ 2))).2
  have hdyn_eq : ∀ s ω,
      dynkinProcess (fun _ _ ↦ 0) X (fun x : ℝ ↦ x ^ 2) s ω = (X s ω) ^ 2 - (X 0 ω) ^ 2 := by
    intro s ω
    simp [dynkinProcess_apply]
  have hint_eq : ∫ ω, ((X t ω) ^ 2 - (X 0 ω) ^ 2) ∂P = 0 := by
    have h0 := hmart.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
    simp only [Measure.restrict_univ, hdyn_eq, sub_self, integral_zero] at h0
    exact h0.symm
  have hsq_ae : (fun ω ↦ (X t ω) ^ 2 - (X 0 ω) ^ 2) =ᵐ[P] (fun ω ↦ (X t ω) ^ 2) := by
    filter_upwards [hX0_zero] with ω hω
    simp [hω]
  have hint_sq_int : Integrable (fun ω ↦ (X t ω) ^ 2) P := by
    have hfun : dynkinProcess (fun _ _ ↦ 0) X (fun x : ℝ ↦ x ^ 2) t =
        fun ω ↦ (X t ω) ^ 2 - (X 0 ω) ^ 2 := funext (hdyn_eq t)
    have hint_dyn : Integrable (fun ω ↦ (X t ω) ^ 2 - (X 0 ω) ^ 2) P := by
      rw [← hfun]
      exact hmart.integrable t
    exact hint_dyn.congr hsq_ae
  have hint_sq_zero : ∫ ω, (X t ω) ^ 2 ∂P = 0 := by
    rw [← integral_congr_ae hsq_ae, hint_eq]
  have hsq_zero : (fun ω ↦ (X t ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (X t ω)) hint_sq_int).mp hint_sq_zero
  filter_upwards [hsq_zero] with ω hω
  exact sq_eq_zero_iff.mp hω

/-- Positive non-degenerate witness: on $\mathbb{R}$ with zero generator, domain
$\{x \mapsto x^2\}$, and initial law $\delta_0$, every càdlàg martingale problem solution is
almost surely identically zero at every finite set of times, so finite-dimensional law uniqueness
holds. -/
theorem hasUniqueLawMartingaleProblem_zero_sq.{u} :
    HasUniqueLawMartingaleProblem.{u, 0} (fun _ _ ↦ 0) {fun x : ℝ ↦ x ^ 2}
      (Measure.dirac (0 : ℝ)) := by
  intro Ω₁ Ω₂ mΩ₁ mΩ₂ ℱ₁ ℱ₂ X₁ X₂ P₁ P₂ hX₁ hX₂ n t
  have : IsProbabilityMeasure P₁ := hX₁.1
  have : IsProbabilityMeasure P₂ := hX₂.1
  have hae₁ : (fun ω i ↦ X₁ (t i) ω) =ᵐ[P₁] (fun _ _ ↦ (0 : ℝ)) := by
    have hall : ∀ᵐ ω ∂P₁, ∀ i : Fin n, X₁ (t i) ω = 0 :=
      ae_all_iff.mpr fun i ↦ ae_eq_zero_of_zero_sq_solution hX₁ (t i)
    filter_upwards [hall] with ω hω
    ext i
    exact hω i
  have hae₂ : (fun ω i ↦ X₂ (t i) ω) =ᵐ[P₂] (fun _ _ ↦ (0 : ℝ)) := by
    have hall : ∀ᵐ ω ∂P₂, ∀ i : Fin n, X₂ (t i) ω = 0 :=
      ae_all_iff.mpr fun i ↦ ae_eq_zero_of_zero_sq_solution hX₂ (t i)
    filter_upwards [hall] with ω hω
    ext i
    exact hω i
  rw [Measure.map_congr hae₁, Measure.map_congr hae₂, Measure.map_const, Measure.map_const,
    measure_univ, measure_univ, one_smul]

/-- Negative witness: with empty test-function domain $\mathcal{D} = \emptyset$, the martingale
problem on $\mathbb{R}$ with initial law $\delta_0$ fails to have unique finite-dimensional laws. -/
theorem not_hasUniqueLawMartingaleProblem_empty.{u} :
    ¬ HasUniqueLawMartingaleProblem.{u, 0} (fun _ _ ↦ 0) (∅ : Set (ℝ → ℝ))
      (Measure.dirac (0 : ℝ)) := by
  intro huniq
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ULift.{u} Unit)) :=
    ⟨fun _ ↦ inferInstance, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let P : Measure (ULift.{u} Unit) := Measure.dirac (ULift.up ())
  have h1 : IsCadlagMartingaleProblemSolution (fun _ _ ↦ 0) (∅ : Set (ℝ → ℝ))
      (Measure.dirac (0 : ℝ)) ℱ (fun _ _ ↦ (0 : ℝ)) P :=
    isCadlagMartingaleProblemSolution_const ∅ ℱ P 0
  have h2 : IsCadlagMartingaleProblemSolution (fun _ _ ↦ 0) (∅ : Set (ℝ → ℝ))
      (Measure.dirac (0 : ℝ)) ℱ (fun t _ ↦ (t : ℝ)) P := by
    refine ⟨inferInstance, fun _ hf ↦ False.elim hf,
      fun _ ↦ NNReal.continuous_coe.isCadlag, aemeasurable_const, ?_⟩
    simp only [NNReal.coe_zero, Measure.map_const, measure_univ, one_smul]
  have heq := huniq h1 h2 1 (fun _ ↦ (1 : ℝ≥0))
  have hmass := congrArg (fun μ : Measure (Fin 1 → ℝ) ↦ μ {fun _ ↦ (0 : ℝ)}) heq
  rw [Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)] at hmass
  have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ fun _ : Fin 1 ↦ (0 : ℝ) := by
    intro hfun
    have h0 := congrFun hfun 0
    norm_num at h0
  simp [hne] at hmass

end CadlagAndLawUniqueness

end ProbabilityTheory
