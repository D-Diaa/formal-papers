module

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.Probability.ConvexOrder.MultidimStrassen
public import PaperLib.Probability.Decision.BlackwellComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Blackwell–Sherman–Stein Equivalence on Standard Borel Spaces

This module establishes the Blackwell–Sherman–Stein equivalence theorem between Blackwell Markov
garbling sufficiency and convex stochastic order of posterior-belief laws for Markov experiments
into standard Borel observation spaces over a finite discrete parameter space:

1. **Standard-belief simplex and posterior laws**: defines the joint experiment measure
   `ProbabilityTheory.jointExpMeasure`, the regular posterior belief map
   `ProbabilityTheory.posteriorVec` taking values in `Convex.probSimplex Θ`, and the
   posterior belief distribution `ProbabilityTheory.posteriorLaw`.
2. **Bayes disintegration identities**: establishes Lebesgue and Bochner disintegration formulas
   relating integrals against `posteriorVec p P` under the marginal observation law `P ∘ₘ p` to
   prior-weighted integrals under `P θ`, yielding `∫ v, v ∂(posteriorLaw p P)` equal to the prior
   vector.
3. **Data-processing conditional expectation identity**: proves that when `Q = M ∘ₖ P`, the
   posterior vector of `P` under the coupling `(P ∘ₘ p) ⊗ₘ M` has conditional expectation given
   the garbled observation (and given the garbled posterior vector) almost everywhere equal to the
   posterior vector of `Q`, establishing `ConvexOrder (posteriorLaw p Q) (posteriorLaw p P)`.
4. **Converse via multidimensional Strassen couplings**: for a full-support prior `p` and standard
   Borel target space `Y`, lifts a multidimensional Strassen martingale coupling between
   `posteriorLaw p Q` and `posteriorLaw p P` to an explicit Markov garbling kernel `M : Kernel X Y`
   with `Q = M ∘ₖ P`, giving `IsBlackwellSufficient P Q ↔ ConvexOrder (posteriorLaw p Q)
   (posteriorLaw p P)` and `IsBlackwellEquivalent P Q ↔ posteriorLaw p P = posteriorLaw p Q`.
5. **Strict separation witnesses**: explicit witnesses on `(Θ = Bool, X = ℝ, Y = ℝ)` comparing an
   informative `0`/`1`-Dirac experiment with an uninformative constant experiment.

## Main declarations

* `ProbabilityTheory.jointExpMeasure`: swapped joint experiment measure `(p ⊗ₘ P).map Prod.swap`.
* `ProbabilityTheory.posteriorVec`: conditional posterior belief vector in `EuclideanSpace ℝ Θ`.
* `ProbabilityTheory.posteriorLaw`: pushforward law of `posteriorVec p P` under `P ∘ₘ p`.
* `ProbabilityTheory.integral_posteriorVec_mul_eq`, `ProbabilityTheory.setIntegral_posteriorVec_eq`,
  `ProbabilityTheory.integral_id_posteriorLaw`: Bayes integration identities and prior mean.
* `ProbabilityTheory.condExp_posteriorVec_comp_snd_eq`,
  `ProbabilityTheory.condExp_posteriorVec_comp_posteriorVec_snd_eq`,
  `ProbabilityTheory.convexOrder_posteriorLaw_of_isBlackwellSufficient`: conditional expectation
  identity and data processing under Blackwell sufficiency.
* `ProbabilityTheory.isBlackwellSufficient_of_convexOrder_posteriorLaw`,
  `ProbabilityTheory.isBlackwellSufficient_iff_convexOrder_posteriorLaw`,
  `ProbabilityTheory.IsBlackwellEquivalent.posteriorLaw_eq`,
  `ProbabilityTheory.isBlackwellEquivalent_iff_posteriorLaw_eq`: Blackwell–Sherman–Stein
  equivalence and posterior-law characterization on standard Borel spaces.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Probability simplex measurability, joint experiment measure, and posterior law -/

section ProbSimplex

/-- `Convex.probSimplex Θ` is Borel measurable in `EuclideanSpace ℝ Θ`. -/
theorem measurableSet_probSimplex {Θ : Type*} [Fintype Θ] [Countable Θ] :
    MeasurableSet (Convex.probSimplex Θ) :=
  (Convex.isClosed_probSimplex Θ).measurableSet

/-- Every vector in `Convex.probSimplex Θ` has Euclidean norm at most `1`. -/
theorem norm_le_one_of_mem_probSimplex {Θ : Type*} [Fintype Θ] {v : EuclideanSpace ℝ Θ}
    (hv : v ∈ Convex.probSimplex Θ) : ‖v‖ ≤ 1 := by
  rw [Convex.mem_probSimplex_iff] at hv
  have hsq : ∑ θ : Θ, v θ ^ 2 ≤ 1 := by
    have hterm : ∀ θ : Θ, v θ ^ 2 ≤ v θ := fun θ ↦ by
      have h0 : 0 ≤ v θ := hv.1 θ
      have h1 : v θ ≤ 1 := hv.2 ▸ Finset.single_le_sum (fun θ' _ ↦ hv.1 θ') (Finset.mem_univ θ)
      nlinarith
    exact (Finset.sum_le_sum fun θ _ ↦ hterm θ).trans_eq hv.2
  rw [EuclideanSpace.norm_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using Real.sqrt_le_one.mpr hsq

end ProbSimplex

section JointExpMeasure

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- The joint distribution on `X × Θ` obtained by swapping the prior-experiment product
`p ⊗ₘ P`. -/
def jointExpMeasure (p : Measure Θ) (P : Kernel Θ X) : Measure (X × Θ) :=
  (p ⊗ₘ P).map Prod.swap

/-- Definitional unfolding of `ProbabilityTheory.jointExpMeasure`. -/
lemma jointExpMeasure_def (p : Measure Θ) (P : Kernel Θ X) :
    jointExpMeasure p P = (p ⊗ₘ P).map Prod.swap := by rfl

/-- `jointExpMeasure p P` is a probability measure whenever `p` is a probability measure and `P` is
a Markov kernel. -/
theorem isProbabilityMeasure_jointExpMeasure (p : Measure Θ) [IsProbabilityMeasure p]
    (P : Kernel Θ X) [IsMarkovKernel P] :
    IsProbabilityMeasure (jointExpMeasure p P) := by
  rw [jointExpMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

/-- The first marginal of `jointExpMeasure p P` is `P ∘ₘ p`. -/
@[simp]
theorem fst_jointExpMeasure (p : Measure Θ) [SFinite p] (P : Kernel Θ X) [IsMarkovKernel P] :
    (jointExpMeasure p P).fst = P ∘ₘ p := by
  rw [jointExpMeasure_def, Measure.fst_map_swap, Measure.snd_compProd]

/-- The second marginal of `jointExpMeasure p P` is `p`. -/
@[simp]
theorem snd_jointExpMeasure (p : Measure Θ) [SFinite p] (P : Kernel Θ X) [IsMarkovKernel P] :
    (jointExpMeasure p P).snd = p := by
  rw [jointExpMeasure_def, Measure.snd_map_swap, Measure.fst_compProd]

/-- `jointExpMeasure p P` is a transport coupling between `P ∘ₘ p` and `p`. -/
theorem isCoupling_jointExpMeasure (p : Measure Θ) [SFinite p] (P : Kernel Θ X)
    [IsMarkovKernel P] :
    TauCeti.IsCoupling (jointExpMeasure p P) (P ∘ₘ p) p :=
  ⟨fst_jointExpMeasure p P, snd_jointExpMeasure p P⟩

end JointExpMeasure

section PosteriorDefs

variable {Θ X : Type*} [Fintype Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
  [MeasurableSpace X]

/-- The regular posterior belief vector in `EuclideanSpace ℝ Θ` induced by a prior `p` and a
Markov experiment `P : Kernel Θ X`, defined from the regular conditional kernel of
`jointExpMeasure p P`. -/
def posteriorVec (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p] [IsMarkovKernel P]
    (x : X) : EuclideanSpace ℝ Θ :=
  let _ : Nonempty Θ := nonempty_of_isProbabilityMeasure p
  let _ : IsProbabilityMeasure (jointExpMeasure p P) :=
    isProbabilityMeasure_jointExpMeasure p P
  WithLp.toLp 2 (fun θ ↦ ((jointExpMeasure p P).condKernel x).real {θ})

/-- Definitional unfolding of `ProbabilityTheory.posteriorVec`. -/
lemma posteriorVec_def (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] (x : X) :
    posteriorVec p P x =
      let _ : Nonempty Θ := nonempty_of_isProbabilityMeasure p
      let _ : IsProbabilityMeasure (jointExpMeasure p P) :=
        isProbabilityMeasure_jointExpMeasure p P
      WithLp.toLp 2 (fun θ ↦ ((jointExpMeasure p P).condKernel x).real {θ}) := by rfl

/-- Coordinate evaluation of `ProbabilityTheory.posteriorVec`. -/
@[simp, grind =]
lemma posteriorVec_apply (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] (x : X) (θ : Θ) :
    posteriorVec p P x θ =
      let _ : Nonempty Θ := nonempty_of_isProbabilityMeasure p
      let _ : IsProbabilityMeasure (jointExpMeasure p P) :=
        isProbabilityMeasure_jointExpMeasure p P
      ((jointExpMeasure p P).condKernel x).real {θ} := by rfl

/-- The posterior belief map `posteriorVec p P : X → EuclideanSpace ℝ Θ` is measurable. -/
theorem measurable_posteriorVec (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] :
    Measurable (posteriorVec p P) := by
  let _ : Nonempty Θ := nonempty_of_isProbabilityMeasure p
  let _ : IsProbabilityMeasure (jointExpMeasure p P) :=
    isProbabilityMeasure_jointExpMeasure p P
  have hcoord : Measurable (fun x θ ↦ ((jointExpMeasure p P).condKernel x).real {θ}) := by
    refine Measurable.of_eval fun θ ↦ ?_
    exact ((jointExpMeasure p P).condKernel.measurable_coe
      (measurableSet_singleton θ)).ennreal_toReal
  exact (WithLp.measurable_toLp 2 (Θ → ℝ)).comp hcoord

/-- Every coordinate of `posteriorVec p P x` is nonnegative. -/
theorem posteriorVec_nonneg (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] (x : X) (θ : Θ) :
    0 ≤ posteriorVec p P x θ := by
  rw [posteriorVec_apply]
  exact measureReal_nonneg

/-- The coordinates of `posteriorVec p P x` sum to `1`. -/
theorem sum_posteriorVec (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] (x : X) :
    ∑ θ : Θ, posteriorVec p P x θ = 1 := by
  let _ : Nonempty Θ := nonempty_of_isProbabilityMeasure p
  let _ : IsProbabilityMeasure (jointExpMeasure p P) :=
    isProbabilityMeasure_jointExpMeasure p P
  simp_rw [posteriorVec_apply, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Every coordinate of `posteriorVec p P x` is at most `1`. -/
theorem posteriorVec_le_one (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] (x : X) (θ : Θ) :
    posteriorVec p P x θ ≤ 1 := by
  rw [← sum_posteriorVec p P x]
  exact Finset.single_le_sum (fun θ' _ ↦ posteriorVec_nonneg p P x θ') (Finset.mem_univ θ)

/-- Every value `posteriorVec p P x` belongs to `Convex.probSimplex Θ`. -/
theorem posteriorVec_mem_probSimplex (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] (x : X) :
    posteriorVec p P x ∈ Convex.probSimplex Θ :=
  Convex.mem_probSimplex_iff.mpr ⟨posteriorVec_nonneg p P x, sum_posteriorVec p P x⟩

/-- Every value `posteriorVec p P x` has Euclidean norm at most `1`. -/
theorem norm_posteriorVec_le_one (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] (x : X) :
    ‖posteriorVec p P x‖ ≤ 1 :=
  norm_le_one_of_mem_probSimplex (posteriorVec_mem_probSimplex p P x)

/-- `posteriorVec p P` is Bochner integrable against any finite measure on `X`. -/
theorem integrable_posteriorVec (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (posteriorVec p P) μ :=
  Integrable.of_bound (measurable_posteriorVec p P).aestronglyMeasurable 1
    (ae_of_all μ (norm_posteriorVec_le_one p P))

/-- The **posterior law** (standard measure) of experiment `P : Kernel Θ X` under prior `p`: the
pushforward of the marginal observation measure `P ∘ₘ p` along `posteriorVec p P`. -/
def posteriorLaw (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p] [IsMarkovKernel P] :
    Measure (EuclideanSpace ℝ Θ) :=
  (P ∘ₘ p).map (posteriorVec p P)

/-- Definitional unfolding of `ProbabilityTheory.posteriorLaw`. -/
lemma posteriorLaw_def (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] :
    posteriorLaw p P = (P ∘ₘ p).map (posteriorVec p P) := by rfl

/-- Equivalent expression for `posteriorLaw p P` as the pushforward of `(p ⊗ₘ P).snd`. -/
theorem posteriorLaw_eq_map_snd (p : Measure Θ) (P : Kernel Θ X) [IsProbabilityMeasure p]
    [IsMarkovKernel P] :
    posteriorLaw p P = ((p ⊗ₘ P).snd).map (posteriorVec p P) := by
  rw [posteriorLaw_def, Measure.snd_compProd]

/-- `posteriorLaw p P` is a probability measure on `EuclideanSpace ℝ Θ`. -/
theorem isProbabilityMeasure_posteriorLaw (p : Measure Θ) (P : Kernel Θ X)
    [IsProbabilityMeasure p] [IsMarkovKernel P] :
    IsProbabilityMeasure (posteriorLaw p P) := by
  rw [posteriorLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_posteriorVec p P).aemeasurable).mpr inferInstance

/-- `posteriorLaw p P` is concentrated almost everywhere on `Convex.probSimplex Θ`. -/
theorem ae_mem_probSimplex_posteriorLaw (p : Measure Θ) (P : Kernel Θ X)
    [IsProbabilityMeasure p] [IsMarkovKernel P] :
    ∀ᵐ v ∂(posteriorLaw p P), v ∈ Convex.probSimplex Θ := by
  rw [posteriorLaw_def]
  exact (ae_map_iff (measurable_posteriorVec p P).aemeasurable measurableSet_probSimplex).mpr
    (ae_of_all (P ∘ₘ p) (posteriorVec_mem_probSimplex p P))

/-- `posteriorLaw p P` is concentrated almost everywhere on the closed unit ball around `0`. -/
theorem ae_norm_le_one_posteriorLaw (p : Measure Θ) (P : Kernel Θ X)
    [IsProbabilityMeasure p] [IsMarkovKernel P] :
    ∀ᵐ v ∂(posteriorLaw p P), ‖v‖ ≤ 1 :=
  (ae_mem_probSimplex_posteriorLaw p P).mono fun _ hv ↦ norm_le_one_of_mem_probSimplex hv

/-- The identity map is Bochner integrable under `posteriorLaw p P`. -/
theorem integrable_id_posteriorLaw (p : Measure Θ) (P : Kernel Θ X)
    [IsProbabilityMeasure p] [IsMarkovKernel P] :
    Integrable (id : EuclideanSpace ℝ Θ → EuclideanSpace ℝ Θ) (posteriorLaw p P) := by
  have : IsProbabilityMeasure (posteriorLaw p P) := isProbabilityMeasure_posteriorLaw p P
  exact Integrable.of_bound continuous_id.aestronglyMeasurable 1
    (ae_norm_le_one_posteriorLaw p P)

/-- `posteriorLaw p P` has a finite first moment (`HasFiniteFirstMoment`). -/
theorem hasFiniteFirstMoment_posteriorLaw (p : Measure Θ) (P : Kernel Θ X)
    [IsProbabilityMeasure p] [IsMarkovKernel P] :
    HasFiniteFirstMoment (posteriorLaw p P) :=
  hasFiniteFirstMoment_iff.mpr
    ⟨isProbabilityMeasure_posteriorLaw p P, integrable_id_posteriorLaw p P⟩

end PosteriorDefs

/-! ### Bayes disintegration identities and prior mean -/

section BayesIdentities

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- Lebesgue Bayes disintegration identity for `jointExpMeasure p P`: for any measurable function
`g : X → ℝ≥0∞` and `θ : Θ`, integrating `g x * condKernel x {θ}` against `P ∘ₘ p` gives
`p {θ} * ∫⁻ x, g x ∂(P θ)`. -/
theorem lintegral_mul_condKernel_jointExpMeasure [StandardBorelSpace Θ] (p : Measure Θ)
    [IsProbabilityMeasure p] (P : Kernel Θ X) [IsMarkovKernel P] {g : X → ℝ≥0∞}
    (hg : Measurable g) (θ : Θ) :
    let _ : Nonempty Θ := nonempty_of_isProbabilityMeasure p
    let _ : IsProbabilityMeasure (jointExpMeasure p P) :=
      isProbabilityMeasure_jointExpMeasure p P
    ∫⁻ x, g x * (jointExpMeasure p P).condKernel x {θ} ∂(P ∘ₘ p) =
      p {θ} * ∫⁻ x, g x ∂(P θ) := by
  let _ : Nonempty Θ := nonempty_of_isProbabilityMeasure p
  let _ : IsProbabilityMeasure (jointExpMeasure p P) :=
    isProbabilityMeasure_jointExpMeasure p P
  let F : X × Θ → ℝ≥0∞ := fun w ↦ g w.1 * ({θ} : Set Θ).indicator (fun _ ↦ 1) w.2
  have hF : Measurable F :=
    (hg.comp measurable_fst).mul
      (((measurable_const : Measurable fun _ : Θ ↦ (1 : ℝ≥0∞)).indicator
        (measurableSet_singleton θ)).comp measurable_snd)
  have hdis := Measure.lintegral_condKernel (ρ := jointExpMeasure p P) hF
  rw [fst_jointExpMeasure] at hdis
  have h_lhs : ∫⁻ x, (∫⁻ θ', F (x, θ') ∂((jointExpMeasure p P).condKernel x)) ∂(P ∘ₘ p) =
      ∫⁻ x, g x * (jointExpMeasure p P).condKernel x {θ} ∂(P ∘ₘ p) := by
    refine lintegral_congr fun x ↦ ?_
    simp only [F]
    rw [lintegral_const_mul _ ((measurable_const.indicator (measurableSet_singleton θ))),
      lintegral_indicator (measurableSet_singleton θ), setLIntegral_const, one_mul]
  have h_rhs : ∫⁻ w, F w ∂(jointExpMeasure p P) = p {θ} * ∫⁻ x, g x ∂(P θ) := by
    rw [jointExpMeasure_def, lintegral_map hF measurable_swap]
    have hF' : Measurable (fun z : Θ × X ↦ F z.swap) := hF.comp measurable_swap
    rw [Measure.lintegral_compProd hF']
    have hinner : (fun θ' : Θ ↦ ∫⁻ x, F (θ', x).swap ∂(P θ')) =
        ({θ} : Set Θ).indicator (fun θ' ↦ ∫⁻ x, g x ∂(P θ')) := by
      ext θ'
      by_cases hθ : θ' = θ
      · subst hθ
        simp [F]
      · simp [F, hθ]
    rw [hinner, lintegral_indicator (measurableSet_singleton θ), lintegral_singleton, mul_comm]
  exact h_lhs.symm.trans (hdis.trans h_rhs)

section

variable [Fintype Θ] [DiscreteMeasurableSpace Θ]

/-- Bochner Bayes disintegration identity for `posteriorVec p P`: for any `Integrable f (P ∘ₘ p)`
and `θ : Θ`, `∫ x, posteriorVec p P x θ * f x ∂(P ∘ₘ p) = p.real {θ} * ∫ x, f x ∂(P θ)`. -/
theorem integral_posteriorVec_mul_eq (p : Measure Θ) [IsProbabilityMeasure p]
    (P : Kernel Θ X) [IsMarkovKernel P] {f : X → ℝ} (hf : Integrable f (P ∘ₘ p)) (θ : Θ) :
    ∫ x, posteriorVec p P x θ * f x ∂(P ∘ₘ p) = p.real {θ} * ∫ x, f x ∂(P θ) := by
  let _ : Nonempty Θ := nonempty_of_isProbabilityMeasure p
  let _ : IsProbabilityMeasure (jointExpMeasure p P) :=
    isProbabilityMeasure_jointExpMeasure p P
  let F : X × Θ → ℝ := fun w ↦ ({θ} : Set Θ).indicator (fun _ ↦ f w.1) w.2
  have hf_fst : Integrable (fun w : X × Θ ↦ f w.1) (jointExpMeasure p P) :=
    (isCoupling_jointExpMeasure p P).integrable_comp_fst hf
  have hF_int : Integrable F (jointExpMeasure p P) := by
    have hF_eq : F = (Prod.snd ⁻¹' ({θ} : Set Θ)).indicator (fun w : X × Θ ↦ f w.1) := by
      ext w
      by_cases hw : w.2 = θ <;> simp [F, hw]
    rw [hF_eq]
    exact hf_fst.indicator ((measurableSet_singleton θ).preimage measurable_snd)
  have hdis := Measure.integral_condKernel (ρ := jointExpMeasure p P) hF_int
  rw [fst_jointExpMeasure] at hdis
  have h_lhs : ∫ x, (∫ θ', F (x, θ') ∂((jointExpMeasure p P).condKernel x)) ∂(P ∘ₘ p) =
      ∫ x, posteriorVec p P x θ * f x ∂(P ∘ₘ p) := by
    refine integral_congr_ae (ae_of_all (P ∘ₘ p) fun x ↦ ?_)
    dsimp only [F]
    rw [integral_indicator (measurableSet_singleton θ), Measure.restrict_singleton,
      integral_smul_measure, integral_dirac, smul_eq_mul, ← Measure.real_def,
      posteriorVec_apply]
  have h_rhs : ∫ w, F w ∂(jointExpMeasure p P) = p.real {θ} * ∫ x, f x ∂(P θ) := by
    have hF_aesm : AEStronglyMeasurable F (jointExpMeasure p P) := hF_int.aestronglyMeasurable
    rw [jointExpMeasure_def, integral_map measurable_swap.aemeasurable hF_aesm]
    have hf_prod : Integrable (fun z : Θ × X ↦ f z.2) (p ⊗ₘ P) := by
      have hmp : MeasurePreserving Prod.snd (p ⊗ₘ P) (P ∘ₘ p) :=
        ⟨measurable_snd, Measure.snd_compProd p P⟩
      exact hmp.integrable_comp_of_integrable hf
    have hF_prod : (fun z : Θ × X ↦ F z.swap) =
        (({θ} : Set Θ) ×ˢ (Set.univ : Set X)).indicator (fun z : Θ × X ↦ f z.2) := by
      ext z
      by_cases hz : z.1 = θ <;> simp [F, hz]
    rw [hF_prod, integral_indicator ((measurableSet_singleton θ).prod MeasurableSet.univ),
      Measure.setIntegral_compProd (measurableSet_singleton θ) MeasurableSet.univ
        hf_prod.integrableOn]
    simp only [Measure.restrict_univ]
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
      Measure.real_def]
  exact h_lhs.symm.trans (hdis.trans h_rhs)

/-- Set-integral Bayes identity for `posteriorVec p P`: for every measurable set `A : Set X` and
`θ : Θ`, `∫ x in A, posteriorVec p P x θ ∂(P ∘ₘ p) = p.real {θ} * (P θ).real A`. -/
theorem setIntegral_posteriorVec_eq (p : Measure Θ) [IsProbabilityMeasure p]
    (P : Kernel Θ X) [IsMarkovKernel P] {A : Set X} (hA : MeasurableSet A) (θ : Θ) :
    ∫ x in A, posteriorVec p P x θ ∂(P ∘ₘ p) = p.real {θ} * (P θ).real A := by
  let f : X → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f (P ∘ₘ p) := (integrable_const (1 : ℝ)).indicator hA
  have h1 := integral_posteriorVec_mul_eq p P hf θ
  have hl : (fun x ↦ posteriorVec p P x θ * f x) =
      A.indicator (fun x ↦ posteriorVec p P x θ) := by
    ext x
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hr : ∫ x, f x ∂(P θ) = (P θ).real A := by
    simp [f, integral_indicator hA, Measure.real_def]
  rw [hl, integral_indicator hA, hr] at h1
  exact h1

/-- The Bochner expectation of `posteriorVec p P` under `P ∘ₘ p` equals the prior probability
vector `WithLp.toLp 2 (fun θ ↦ p.real {θ})`. -/
theorem integral_posteriorVec_eq_prior (p : Measure Θ) [IsProbabilityMeasure p]
    (P : Kernel Θ X) [IsMarkovKernel P] :
    ∫ x, posteriorVec p P x ∂(P ∘ₘ p) = WithLp.toLp 2 (fun θ ↦ p.real {θ}) := by
  ext θ
  have hint : Integrable (posteriorVec p P) (P ∘ₘ p) := integrable_posteriorVec p P (P ∘ₘ p)
  have hproj := (EuclideanSpace.proj θ).integral_comp_comm hint
  change ((EuclideanSpace.proj θ) (∫ x, posteriorVec p P x ∂(P ∘ₘ p))) = p.real {θ}
  rw [← hproj]
  have h1 := integral_posteriorVec_mul_eq p P (integrable_const (1 : ℝ)) θ
  simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul,
    EuclideanSpace.coe_proj] using h1

/-- The barycenter `∫ v, v ∂(posteriorLaw p P)` of the posterior law equals the prior vector
`WithLp.toLp 2 (fun θ ↦ p.real {θ})`. -/
theorem integral_id_posteriorLaw (p : Measure Θ) [IsProbabilityMeasure p]
    (P : Kernel Θ X) [IsMarkovKernel P] :
    ∫ v, v ∂(posteriorLaw p P) = WithLp.toLp 2 (fun θ ↦ p.real {θ}) := by
  rw [posteriorLaw_def, integral_map (f := fun v : EuclideanSpace ℝ Θ ↦ v)
    (measurable_posteriorVec p P).aemeasurable continuous_id.aestronglyMeasurable]
  exact integral_posteriorVec_eq_prior p P

end

end BayesIdentities

/-! ### Conditional expectation identity and Blackwell data processing -/

section DataProcessing

variable {Θ X Y : Type*} [Fintype Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- **Conditional expectation identity for garbled experiments**: if `Q = M ∘ₖ P` for a Markov
kernel `M : Kernel X Y`, then under `γ = (P ∘ₘ p) ⊗ₘ M`, the conditional expectation of
`xy ↦ posteriorVec p P xy.1` given the garbled observation `Prod.snd` equals
`xy ↦ posteriorVec p Q xy.2` almost everywhere. -/
theorem condExp_posteriorVec_comp_snd_eq (p : Measure Θ) [IsProbabilityMeasure p]
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q]
    (M : Kernel X Y) [IsMarkovKernel M] (hQ : Q = M ∘ₖ P) :
    ((P ∘ₘ p) ⊗ₘ M)[fun xy : X × Y ↦ posteriorVec p P xy.1 |
      MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›] =ᵐ[(P ∘ₘ p) ⊗ₘ M]
      fun xy : X × Y ↦ posteriorVec p Q xy.2 := by
  let γ : Measure (X × Y) := (P ∘ₘ p) ⊗ₘ M
  have hγ_fst : γ.fst = P ∘ₘ p := Measure.fst_compProd (P ∘ₘ p) M
  have hγ_snd : γ.snd = Q ∘ₘ p := by
    rw [Measure.snd_compProd, hQ, ← Measure.comp_assoc]
  have hP_int : Integrable (fun xy : X × Y ↦ posteriorVec p P xy.1) γ := by
    have hmp : MeasurePreserving Prod.fst γ (P ∘ₘ p) := ⟨measurable_fst, hγ_fst⟩
    exact hmp.integrable_comp_of_integrable (integrable_posteriorVec p P (P ∘ₘ p))
  have hQ_meas_snd : Measurable[MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›]
      (fun xy : X × Y ↦ posteriorVec p Q xy.2) :=
    (measurable_posteriorVec p Q).comp (comap_measurable Prod.snd)
  have hQ_aesm : AEStronglyMeasurable[MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›]
      (fun xy : X × Y ↦ posteriorVec p Q xy.2) γ :=
    hQ_meas_snd.aestronglyMeasurable
  have hQ_int : Integrable (fun xy : X × Y ↦ posteriorVec p Q xy.2) γ := by
    have hmp : MeasurePreserving Prod.snd γ (Q ∘ₘ p) := ⟨measurable_snd, hγ_snd⟩
    exact hmp.integrable_comp_of_integrable (integrable_posteriorVec p Q (Q ∘ₘ p))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_snd.comap_le hP_int
    (fun _ _ _ ↦ hQ_int.integrableOn) (fun u hu _ ↦ ?_) hQ_aesm
  rcases hu with ⟨B, hB, rfl⟩
  have hpre : (Prod.snd : X × Y → Y) ⁻¹' B = (Set.univ : Set X) ×ˢ B := (Set.univ_prod).symm
  have hpre_meas : MeasurableSet ((Prod.snd : X × Y → Y) ⁻¹' B) := hB.preimage measurable_snd
  ext θ
  have hL : ((EuclideanSpace.proj θ) (∫ xy in Prod.snd ⁻¹' B, posteriorVec p Q xy.2 ∂γ)) =
      ∫ xy in Prod.snd ⁻¹' B, posteriorVec p Q xy.2 θ ∂γ := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) θ).integral_comp_comm
        (hQ_int.integrableOn (s := (Prod.snd : X × Y → Y) ⁻¹' B))).symm
  have hR : ((EuclideanSpace.proj θ) (∫ xy in Prod.snd ⁻¹' B, posteriorVec p P xy.1 ∂γ)) =
      ∫ xy in Prod.snd ⁻¹' B, posteriorVec p P xy.1 θ ∂γ := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) θ).integral_comp_comm
        (hP_int.integrableOn (s := (Prod.snd : X × Y → Y) ⁻¹' B))).symm
  change ((EuclideanSpace.proj θ) (∫ xy in Prod.snd ⁻¹' B, posteriorVec p Q xy.2 ∂γ)) =
    ((EuclideanSpace.proj θ) (∫ xy in Prod.snd ⁻¹' B, posteriorVec p P xy.1 ∂γ))
  rw [hL, hR]
  have hL_eval : ∫ xy in Prod.snd ⁻¹' B, posteriorVec p Q xy.2 θ ∂γ =
      p.real {θ} * (Q θ).real B := by
    have hmeas_c : AEStronglyMeasurable (fun y ↦ posteriorVec p Q y θ) (γ.map Prod.snd) := by
      rw [← Measure.snd, hγ_snd]
      exact ((EuclideanSpace.proj θ).continuous.measurable.comp
        (measurable_posteriorVec p Q)).aestronglyMeasurable
    rw [← setIntegral_map hB hmeas_c measurable_snd.aemeasurable, ← Measure.snd, hγ_snd]
    exact setIntegral_posteriorVec_eq p Q hB θ
  have hR_eval : ∫ xy in Prod.snd ⁻¹' B, posteriorVec p P xy.1 θ ∂γ =
      p.real {θ} * (Q θ).real B := by
    have hPθ_int : IntegrableOn (fun xy : X × Y ↦ posteriorVec p P xy.1 θ)
        ((Set.univ : Set X) ×ˢ B) γ := by
      simpa only [EuclideanSpace.coe_proj] using
        ((EuclideanSpace.proj (𝕜 := ℝ) θ).integrable_comp hP_int).integrableOn
    rw [hpre, Measure.setIntegral_compProd MeasurableSet.univ hB hPθ_int, Measure.restrict_univ]
    have hinner : (fun x : X ↦ ∫ _ in B, posteriorVec p P x θ ∂(M x)) =
        fun x : X ↦ posteriorVec p P x θ * (M x).real B := by
      ext x
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    rw [hinner]
    have hM_meas : Measurable (fun x : X ↦ (M x).real B) :=
      (M.measurable_coe hB).ennreal_toReal
    have hM_int : Integrable (fun x : X ↦ (M x).real B) (P ∘ₘ p) :=
      Integrable.of_bound hM_meas.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    rw [integral_posteriorVec_mul_eq p P hM_int θ, hQ]
    congr 1
    have hM_int_θ : Integrable (fun x : X ↦ (M x).real B) (P θ) :=
      Integrable.of_bound hM_meas.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    have hof : ENNReal.ofReal (∫ x, (M x).real B ∂(P θ)) = ((M ∘ₖ P) θ) B := by
      rw [ofReal_integral_eq_lintegral_ofReal hM_int_θ (ae_of_all _ fun _ ↦ measureReal_nonneg),
        Kernel.comp_apply' _ _ _ hB]
      refine lintegral_congr fun x ↦ ?_
      exact ofReal_measureReal
    rw [Measure.real_def, ← hof, ENNReal.toReal_ofReal
      (integral_nonneg fun _ ↦ measureReal_nonneg)]
  exact hL_eval.trans hR_eval.symm

/-- Conditional expectation identity conditioned on the garbled posterior vector `posteriorVec p Q
∘ Prod.snd`: under `γ = (P ∘ₘ p) ⊗ₘ M`, `γ[posteriorVec p P ∘ Prod.fst | σ(posteriorVec p Q ∘
Prod.snd)] =ᵐ[γ] posteriorVec p Q ∘ Prod.snd`. -/
theorem condExp_posteriorVec_comp_posteriorVec_snd_eq (p : Measure Θ) [IsProbabilityMeasure p]
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q]
    (M : Kernel X Y) [IsMarkovKernel M] (hQ : Q = M ∘ₖ P) :
    ((P ∘ₘ p) ⊗ₘ M)[fun xy : X × Y ↦ posteriorVec p P xy.1 |
      MeasurableSpace.comap (fun xy : X × Y ↦ posteriorVec p Q xy.2)
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ Θ))] =ᵐ[(P ∘ₘ p) ⊗ₘ M]
      fun xy : X × Y ↦ posteriorVec p Q xy.2 := by
  let γ : Measure (X × Y) := (P ∘ₘ p) ⊗ₘ M
  have hγ_snd : γ.snd = Q ∘ₘ p := by
    rw [Measure.snd_compProd, hQ, ← Measure.comp_assoc]
  have hQ_int : Integrable (fun xy : X × Y ↦ posteriorVec p Q xy.2) γ := by
    have hmp : MeasurePreserving Prod.snd γ (Q ∘ₘ p) := ⟨measurable_snd, hγ_snd⟩
    exact hmp.integrable_comp_of_integrable (integrable_posteriorVec p Q (Q ∘ₘ p))
  let mY : MeasurableSpace (X × Y) :=
    MeasurableSpace.comap (Prod.snd : X × Y → Y) ‹MeasurableSpace Y›
  let mQ : MeasurableSpace (X × Y) :=
    MeasurableSpace.comap (fun xy : X × Y ↦ posteriorVec p Q xy.2)
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ Θ))
  have hmQY : mQ ≤ mY := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    exact ⟨posteriorVec p Q ⁻¹' t, (measurable_posteriorVec p Q) ht, rfl⟩
  have hQ_meas : Measurable[mQ] (fun xy : X × Y ↦ posteriorVec p Q xy.2) :=
    comap_measurable _
  have hQ_sm : StronglyMeasurable[mQ] (fun xy : X × Y ↦ posteriorVec p Q xy.2) :=
    hQ_meas.stronglyMeasurable
  have h1 : γ[fun xy : X × Y ↦ posteriorVec p P xy.1 | mQ] =ᵐ[γ]
      γ[γ[fun xy : X × Y ↦ posteriorVec p P xy.1 | mY] | mQ] :=
    (condExp_condExp_of_le hmQY measurable_snd.comap_le).symm
  have h2 : γ[γ[fun xy : X × Y ↦ posteriorVec p P xy.1 | mY] | mQ] =ᵐ[γ]
      γ[fun xy : X × Y ↦ posteriorVec p Q xy.2 | mQ] :=
    condExp_congr_ae (condExp_posteriorVec_comp_snd_eq p P Q M hQ)
  have h3 : γ[fun xy : X × Y ↦ posteriorVec p Q xy.2 | mQ] =ᵐ[γ]
      fun xy : X × Y ↦ posteriorVec p Q xy.2 :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (hmQY.trans measurable_snd.comap_le)
      hQ_sm hQ_int)
  exact h1.trans (h2.trans h3)

/-- Random-variable one-step martingale coupling between `posteriorVec p Q ∘ Prod.snd` and
`posteriorVec p P ∘ Prod.fst` under `(P ∘ₘ p) ⊗ₘ M` when `Q = M ∘ₖ P`. -/
theorem isMartingaleCoupling_posteriorVec_comp (p : Measure Θ) [IsProbabilityMeasure p]
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q]
    (M : Kernel X Y) [IsMarkovKernel M] (hQ : Q = M ∘ₖ P) :
    IsMartingaleCoupling (fun xy : X × Y ↦ posteriorVec p Q xy.2)
      (fun xy : X × Y ↦ posteriorVec p P xy.1) ((P ∘ₘ p) ⊗ₘ M) := by
  let γ : Measure (X × Y) := (P ∘ₘ p) ⊗ₘ M
  have hγ_fst : γ.fst = P ∘ₘ p := Measure.fst_compProd (P ∘ₘ p) M
  have hγ_snd : γ.snd = Q ∘ₘ p := by
    rw [Measure.snd_compProd, hQ, ← Measure.comp_assoc]
  have hP_int : Integrable (fun xy : X × Y ↦ posteriorVec p P xy.1) γ :=
    (⟨measurable_fst, hγ_fst⟩ : MeasurePreserving Prod.fst γ (P ∘ₘ p)).integrable_comp_of_integrable
      (integrable_posteriorVec p P (P ∘ₘ p))
  have hQ_int : Integrable (fun xy : X × Y ↦ posteriorVec p Q xy.2) γ :=
    (⟨measurable_snd, hγ_snd⟩ : MeasurePreserving Prod.snd γ (Q ∘ₘ p)).integrable_comp_of_integrable
      (integrable_posteriorVec p Q (Q ∘ₘ p))
  exact isMartingaleCoupling_iff.mpr ⟨inferInstance,
    (measurable_posteriorVec p Q).comp measurable_snd,
    hQ_int, hP_int, condExp_posteriorVec_comp_posteriorVec_snd_eq p P Q M hQ⟩

/-- **Blackwell data processing in convex order**: if experiment `P : Kernel Θ X` is Blackwell
sufficient for `Q : Kernel Θ Y`, then `ConvexOrder (posteriorLaw p Q) (posteriorLaw p P)` holds
for every probability prior `p` on `Θ`. -/
theorem convexOrder_posteriorLaw_of_isBlackwellSufficient (p : Measure Θ) [IsProbabilityMeasure p]
    {P : Kernel Θ X} [IsMarkovKernel P] {Q : Kernel Θ Y} [IsMarkovKernel Q]
    (hPQ : IsBlackwellSufficient P Q) :
    ConvexOrder (posteriorLaw p Q) (posteriorLaw p P) := by
  rw [isBlackwellSufficient_iff] at hPQ
  rcases hPQ with ⟨M, hM, hQ⟩
  let γ : Measure (X × Y) := (P ∘ₘ p) ⊗ₘ M
  have hmc := isMartingaleCoupling_posteriorVec_comp p P Q M hQ
  have hcx := hmc.convexOrder
  have hγ_fst : γ.fst = P ∘ₘ p := Measure.fst_compProd (P ∘ₘ p) M
  have hγ_snd : γ.snd = Q ∘ₘ p := by
    rw [Measure.snd_compProd, hQ, ← Measure.comp_assoc]
  have hmapQ : γ.map (fun xy : X × Y ↦ posteriorVec p Q xy.2) = posteriorLaw p Q := by
    rw [show (fun xy : X × Y ↦ posteriorVec p Q xy.2) = posteriorVec p Q ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_posteriorVec p Q) measurable_snd]
    change γ.snd.map (posteriorVec p Q) = posteriorLaw p Q
    rw [hγ_snd, posteriorLaw_def]
  have hmapP : γ.map (fun xy : X × Y ↦ posteriorVec p P xy.1) = posteriorLaw p P := by
    rw [show (fun xy : X × Y ↦ posteriorVec p P xy.1) = posteriorVec p P ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_posteriorVec p P) measurable_fst]
    change γ.fst.map (posteriorVec p P) = posteriorLaw p P
    rw [hγ_fst, posteriorLaw_def]
  rwa [hmapQ, hmapP] at hcx

/-- Dot-notation alias for `ProbabilityTheory.convexOrder_posteriorLaw_of_isBlackwellSufficient`. -/
theorem IsBlackwellSufficient.convexOrder_posteriorLaw {P : Kernel Θ X} [IsMarkovKernel P]
    {Q : Kernel Θ Y} [IsMarkovKernel Q] (hPQ : IsBlackwellSufficient P Q)
    (p : Measure Θ) [IsProbabilityMeasure p] :
    ConvexOrder (posteriorLaw p Q) (posteriorLaw p P) :=
  convexOrder_posteriorLaw_of_isBlackwellSufficient p hPQ

end DataProcessing

/-! ### Blackwell–Sherman–Stein equivalence on standard Borel spaces -/

section BlackwellShermanSteinStandardBorel

variable {Θ X Y : Type*} [Fintype Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
  [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]

/-- **Blackwell–Sherman–Stein theorem (standard Borel converse)**: let `p` be a full-support
probability prior on finite discrete `Θ` (`∀ θ, 0 < p.real {θ}`), let `P : Kernel Θ X` be a
Markov experiment into any measurable space `X`, and let `Q : Kernel Θ Y` be a Markov experiment
into a standard Borel space `Y`. If `ConvexOrder (posteriorLaw p Q) (posteriorLaw p P)`, then
`IsBlackwellSufficient P Q`. -/
theorem isBlackwellSufficient_of_convexOrder_posteriorLaw (p : Measure Θ) [IsProbabilityMeasure p]
    (hp_pos : ∀ θ : Θ, 0 < p.real {θ})
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q]
    (hcx : ConvexOrder (posteriorLaw p Q) (posteriorLaw p P)) :
    IsBlackwellSufficient P Q := by
  let _ : Nonempty Θ := nonempty_of_isProbabilityMeasure p
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  let _ : Nonempty Y := nonempty_of_isProbabilityMeasure (Q θ₀)
  let _ : IsProbabilityMeasure (posteriorLaw p P) := isProbabilityMeasure_posteriorLaw p P
  let _ : IsProbabilityMeasure (posteriorLaw p Q) := isProbabilityMeasure_posteriorLaw p Q
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder hcx
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  let _ : IsProbabilityMeasure (π.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr
      hπ.isCoupling.isProbabilityMeasure
  let R : Kernel (EuclideanSpace ℝ Θ) (EuclideanSpace ℝ Θ) := (π.map Prod.swap).condKernel
  let ρQ : Measure (EuclideanSpace ℝ Θ × Y) := (Q ∘ₘ p).map (fun y ↦ (posteriorVec p Q y, y))
  have hρQ_meas : Measurable (fun y : Y ↦ (posteriorVec p Q y, y)) :=
    (measurable_posteriorVec p Q).prodMk measurable_id
  have hρQ_prob : IsProbabilityMeasure ρQ :=
    (Measure.isProbabilityMeasure_map_iff hρQ_meas.aemeasurable).mpr inferInstance
  have hρQ_fst : ρQ.fst = posteriorLaw p Q := by
    rw [Measure.fst, Measure.map_map measurable_fst hρQ_meas]
    rfl
  let KQ : Kernel (EuclideanSpace ℝ Θ) Y := ρQ.condKernel
  let M' : Kernel (EuclideanSpace ℝ Θ) Y := KQ ∘ₖ R
  let M : Kernel X Y := M'.comap (posteriorVec p P) (measurable_posteriorVec p P)
  rw [isBlackwellSufficient_iff]
  refine ⟨M, inferInstance, ?_⟩
  ext θ : 1
  refine Measure.ext fun B hB ↦ ?_
  have hB_eq_real : (Q θ) B = ((M ∘ₖ P) θ) B ↔ (Q θ).real B = ((M ∘ₖ P) θ).real B := by
    rw [← ofReal_measureReal (μ := Q θ), ← ofReal_measureReal (μ := (M ∘ₖ P) θ),
      ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg measureReal_nonneg]
  rw [hB_eq_real]
  symm
  refine mul_left_cancel₀ (hp_pos θ).ne' ?_
  let φ : EuclideanSpace ℝ Θ → ℝ := fun l ↦ (KQ l).real B
  have hφ_meas : Measurable φ := (KQ.measurable_coe hB).ennreal_toReal
  have hφ_bound : ∀ l, ‖φ l‖ ≤ 1 := fun l ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  let ψ : EuclideanSpace ℝ Θ → ℝ := fun k ↦ (M' k).real B
  have hψ_meas : Measurable ψ := (M'.measurable_coe hB).ennreal_toReal
  have hψ_eq : ∀ k, ψ k = ∫ l, φ l ∂(R k) := fun k ↦ by
    have hφ_int : Integrable φ (R k) :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ hφ_bound)
    have hof : ENNReal.ofReal (∫ l, φ l ∂(R k)) = (M' k) B := by
      rw [ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ fun _ ↦ measureReal_nonneg),
        Kernel.comp_apply' KQ R k hB]
      refine lintegral_congr fun l ↦ ?_
      exact ofReal_measureReal
    rw [show ψ k = (M' k).real B from rfl, Measure.real_def, ← hof,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hM_real : ∀ x, (M x).real B = ψ (posteriorVec p P x) := fun x ↦ by
    simp only [M, ψ, Kernel.comap_apply, Measure.real_def]
  have hM_meas : Measurable (fun x : X ↦ (M x).real B) := (M.measurable_coe hB).ennreal_toReal
  have hM_int_θ : Integrable (fun x : X ↦ (M x).real B) (P θ) :=
    Integrable.of_bound hM_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hM_int_pP : Integrable (fun x : X ↦ (M x).real B) (P ∘ₘ p) :=
    Integrable.of_bound hM_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hstep1 : p.real {θ} * ((M ∘ₖ P) θ).real B =
      ∫ x, posteriorVec p P x θ * ψ (posteriorVec p P x) ∂(P ∘ₘ p) := by
    have hof : ENNReal.ofReal (∫ x, (M x).real B ∂(P θ)) = ((M ∘ₖ P) θ) B := by
      rw [ofReal_integral_eq_lintegral_ofReal hM_int_θ (ae_of_all _ fun _ ↦ measureReal_nonneg),
        Kernel.comp_apply' M P θ hB]
      refine lintegral_congr fun x ↦ ?_
      exact ofReal_measureReal
    have hcomp_eq : ((M ∘ₖ P) θ).real B = ∫ x, (M x).real B ∂(P θ) := by
      rw [Measure.real_def, ← hof, ENNReal.toReal_ofReal
        (integral_nonneg fun _ ↦ measureReal_nonneg)]
    rw [hcomp_eq, ← integral_posteriorVec_mul_eq p P hM_int_pP θ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hM_real x]
  have hstep2 : ∫ x, posteriorVec p P x θ * ψ (posteriorVec p P x) ∂(P ∘ₘ p) =
      ∫ k, k θ * ψ k ∂(posteriorLaw p P) := by
    have hmeas_g : Measurable (fun k : EuclideanSpace ℝ Θ ↦ k θ * ψ k) :=
      (EuclideanSpace.proj θ).continuous.measurable.mul hψ_meas
    rw [posteriorLaw_def,
      ← integral_map (measurable_posteriorVec p P).aemeasurable hmeas_g.aestronglyMeasurable]
  have hswap_fst : (π.map Prod.swap).fst = posteriorLaw p P := by
    rw [Measure.fst_map_swap, hπ.snd_eq]
  have hkl_int : Integrable (fun kl : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ kl.1 θ * φ kl.2)
      (π.map Prod.swap) := by
    have hmp : MeasurePreserving Prod.fst (π.map Prod.swap) (posteriorLaw p P) :=
      ⟨measurable_fst, hswap_fst⟩
    have h1 : Integrable (fun kl : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ kl.1 θ)
        (π.map Prod.swap) := by
      simpa only [EuclideanSpace.coe_proj, Function.comp_apply, id_eq] using
        (EuclideanSpace.proj (𝕜 := ℝ) θ).integrable_comp
          (hmp.integrable_comp_of_integrable (integrable_id_posteriorLaw p P))
    exact (h1.bdd_mul (hφ_meas.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun kl ↦ hφ_bound kl.2)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hstep3 : ∫ k, k θ * ψ k ∂(posteriorLaw p P) =
      ∫ kl : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ, kl.1 θ * φ kl.2 ∂(π.map Prod.swap) := by
    have hdis := Measure.integral_condKernel (ρ := π.map Prod.swap) hkl_int
    rw [hswap_fst] at hdis
    rw [← hdis]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only
    rw [integral_const_mul, hψ_eq k]
  have hlk_meas : AEStronglyMeasurable
      (fun kl : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ kl.1 θ * φ kl.2)
      (π.map Prod.swap) :=
    hkl_int.aestronglyMeasurable
  have hstep4 : ∫ kl : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ, kl.1 θ * φ kl.2 ∂(π.map Prod.swap) =
      ∫ lk : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ, lk.2 θ * φ lk.1 ∂π := by
    rw [integral_map measurable_swap.aemeasurable hlk_meas]
    rfl
  have hlk_int : Integrable (fun lk : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ lk.2 θ * φ lk.1)
      π := by
    have hmp : MeasurePreserving Prod.snd π (posteriorLaw p P) :=
      ⟨measurable_snd, hπ.snd_eq⟩
    have h1 : Integrable (fun lk : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ lk.2 θ) π := by
      simpa only [EuclideanSpace.coe_proj, Function.comp_apply, id_eq] using
        (EuclideanSpace.proj (𝕜 := ℝ) θ).integrable_comp
          (hmp.integrable_comp_of_integrable (integrable_id_posteriorLaw p P))
    exact (h1.bdd_mul (hφ_meas.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun lk ↦ hφ_bound lk.1)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hstep5 : ∫ lk : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ, lk.2 θ * φ lk.1 ∂π =
      ∫ l, l θ * φ l ∂(posteriorLaw p Q) := by
    have hdis := Measure.integral_condKernel (ρ := π) hlk_int
    rw [hπ.fst_eq] at hdis
    rw [← hdis]
    have hae_int : ∀ᵐ l ∂(posteriorLaw p Q),
        Integrable (fun k : EuclideanSpace ℝ Θ ↦ k) (π.condKernel l) := by
      have hcond := hπ.integrable_snd.condKernel_ae
      rwa [hπ.fst_eq] at hcond
    refine integral_congr_ae ?_
    filter_upwards [hae_int, hπ.ae_integral_condKernel_eq] with l hl_int hl_mean
    rw [integral_mul_const]
    have hcomm := (EuclideanSpace.proj θ).integral_comp_comm hl_int
    change ((∫ k, (EuclideanSpace.proj θ) k ∂(π.condKernel l)) * φ l) = l θ * φ l
    rw [hcomm, hl_mean]
    rfl
  let fB : EuclideanSpace ℝ Θ × Y → ℝ :=
    fun ly ↦ ly.1 θ * B.indicator (fun _ ↦ (1 : ℝ)) ly.2
  have hfB_int : Integrable fB ρQ := by
    have hmp : MeasurePreserving Prod.fst ρQ (posteriorLaw p Q) := ⟨measurable_fst, hρQ_fst⟩
    have h1 : Integrable (fun ly : EuclideanSpace ℝ Θ × Y ↦ ly.1 θ) ρQ := by
      simpa only [EuclideanSpace.coe_proj, Function.comp_apply, id_eq] using
        (EuclideanSpace.proj (𝕜 := ℝ) θ).integrable_comp
          (hmp.integrable_comp_of_integrable (integrable_id_posteriorLaw p Q))
    have hind_meas : Measurable (fun ly : EuclideanSpace ℝ Θ × Y ↦
        B.indicator (fun _ ↦ (1 : ℝ)) ly.2) :=
      ((measurable_const : Measurable fun _ : Y ↦ (1 : ℝ)).indicator hB).comp measurable_snd
    refine (h1.bdd_mul (c := (1 : ℝ)) hind_meas.aestronglyMeasurable
      (ae_of_all _ fun ly ↦ ?_)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    by_cases hy : ly.2 ∈ B <;> simp [hy]
  have hstep6 : ∫ l, l θ * φ l ∂(posteriorLaw p Q) = ∫ ly, fB ly ∂ρQ := by
    have hdis := Measure.integral_condKernel (ρ := ρQ) hfB_int
    rw [hρQ_fst] at hdis
    rw [← hdis]
    refine integral_congr_ae (ae_of_all _ fun l ↦ ?_)
    dsimp only [fB]
    rw [integral_const_mul, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
    rfl
  have hstep7 : ∫ ly, fB ly ∂ρQ = p.real {θ} * (Q θ).real B := by
    rw [show ρQ = (Q ∘ₘ p).map (fun y ↦ (posteriorVec p Q y, y)) from rfl,
      integral_map hρQ_meas.aemeasurable hfB_int.aestronglyMeasurable]
    have heq : (fun y : Y ↦ fB (posteriorVec p Q y, y)) =
        B.indicator (fun y ↦ posteriorVec p Q y θ) := by
      ext y
      by_cases hy : y ∈ B <;> simp [fB, hy]
    rw [heq, integral_indicator hB]
    exact setIntegral_posteriorVec_eq p Q hB θ
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans (hstep5.trans
    (hstep6.trans hstep7)))))

/-- **Blackwell–Sherman–Stein equivalence (standard Borel spaces)**: under a full-support prior
`p` (`∀ θ, 0 < p.real {θ}`) on finite discrete `Θ`, for any Markov experiment `P : Kernel Θ X` and
any Markov experiment `Q : Kernel Θ Y` into a standard Borel space `Y`, `P` is Blackwell sufficient
for `Q` if and only if `ConvexOrder (posteriorLaw p Q) (posteriorLaw p P)`. -/
theorem isBlackwellSufficient_iff_convexOrder_posteriorLaw (p : Measure Θ)
    [IsProbabilityMeasure p] (hp_pos : ∀ θ : Θ, 0 < p.real {θ})
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q] :
    IsBlackwellSufficient P Q ↔ ConvexOrder (posteriorLaw p Q) (posteriorLaw p P) :=
  ⟨convexOrder_posteriorLaw_of_isBlackwellSufficient p,
    isBlackwellSufficient_of_convexOrder_posteriorLaw p hp_pos P Q⟩

end BlackwellShermanSteinStandardBorel

section BlackwellEquivalenceStandardBorel

/-- **Blackwell equivalence invariance of posterior laws**: Blackwell equivalent Markov
experiments `P : Kernel Θ X` and `Q : Kernel Θ Y` induce identical posterior laws under every
probability prior `p` on finite discrete `Θ`. -/
theorem IsBlackwellEquivalent.posteriorLaw_eq {Θ X Y : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [DiscreteMeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Kernel Θ X} [IsMarkovKernel P] {Q : Kernel Θ Y} [IsMarkovKernel Q]
    (hPQ : IsBlackwellEquivalent P Q) (p : Measure Θ) [IsProbabilityMeasure p] :
    posteriorLaw p P = posteriorLaw p Q := by
  rw [isBlackwellEquivalent_iff] at hPQ
  have hcx₁ : ConvexOrder (posteriorLaw p Q) (posteriorLaw p P) :=
    convexOrder_posteriorLaw_of_isBlackwellSufficient p hPQ.1
  have hcx₂ : ConvexOrder (posteriorLaw p P) (posteriorLaw p Q) :=
    convexOrder_posteriorLaw_of_isBlackwellSufficient p hPQ.2
  let _ : IsProbabilityMeasure (posteriorLaw p P) := isProbabilityMeasure_posteriorLaw p P
  let _ : IsProbabilityMeasure (posteriorLaw p Q) := isProbabilityMeasure_posteriorLaw p Q
  have hmemP : MemLp (id : EuclideanSpace ℝ Θ → EuclideanSpace ℝ Θ) 2 (posteriorLaw p P) :=
    MemLp.of_bound continuous_id.aestronglyMeasurable 1 (ae_norm_le_one_posteriorLaw p P)
  have hmemQ : MemLp (id : EuclideanSpace ℝ Θ → EuclideanSpace ℝ Θ) 2 (posteriorLaw p Q) :=
    MemLp.of_bound continuous_id.aestronglyMeasurable 1 (ae_norm_le_one_posteriorLaw p Q)
  have hvar : measureVariance (posteriorLaw p P) = measureVariance (posteriorLaw p Q) :=
    le_antisymm (measureVariance_le_of_convexOrder hcx₂ hmemP hmemQ)
      (measureVariance_le_of_convexOrder hcx₁ hmemQ hmemP)
  have hmean : measureMean (posteriorLaw p P) = measureMean (posteriorLaw p Q) := by
    rw [measureMean_def, measureMean_def]
    exact hcx₂.integral_id_eq
  have hsq : ∫ u, ‖u‖ ^ 2 ∂(posteriorLaw p P) = ∫ v, ‖v‖ ^ 2 ∂(posteriorLaw p Q) := by
    have h1 := measureVariance_eq_integral_norm_sq_sub (posteriorLaw p P) hmemP
    have h2 := measureVariance_eq_integral_norm_sq_sub (posteriorLaw p Q) hmemQ
    rw [hmean] at h1
    linarith
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder hcx₂
  let _ : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  have hmp₁ : MeasurePreserving Prod.fst π (posteriorLaw p P) := ⟨measurable_fst, hπ.fst_eq⟩
  have hmp₂ : MeasurePreserving Prod.snd π (posteriorLaw p Q) := ⟨measurable_snd, hπ.snd_eq⟩
  have hae₁ : ∀ᵐ w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ∂π, ‖w.1‖ ≤ 1 :=
    hmp₁.quasiMeasurePreserving.ae (ae_norm_le_one_posteriorLaw p P)
  have hae₂ : ∀ᵐ w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ∂π, ‖w.2‖ ≤ 1 :=
    hmp₂.quasiMeasurePreserving.ae (ae_norm_le_one_posteriorLaw p Q)
  have hint_inner : Integrable
      (fun w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ inner ℝ w.2 w.1) π := by
    refine Integrable.of_bound (by fun_prop : Continuous fun
        w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ inner ℝ w.2 w.1).aestronglyMeasurable 1 ?_
    filter_upwards [hae₁, hae₂] with w hw1 hw2
    rw [Real.norm_eq_abs]
    calc |inner ℝ w.2 w.1| ≤ ‖w.2‖ * ‖w.1‖ := abs_real_inner_le_norm w.2 w.1
      _ ≤ 1 * 1 := mul_le_mul hw2 hw1 (norm_nonneg w.1) zero_le_one
      _ = 1 := one_mul 1
  have hint_fst_sq : Integrable
      (fun w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ ‖w.1‖ ^ 2) π := by
    refine Integrable.of_bound (by fun_prop : Continuous fun
        w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ ‖w.1‖ ^ 2).aestronglyMeasurable 1 ?_
    filter_upwards [hae₁] with w hw1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc ‖w.1‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg w.1) hw1 2
      _ = 1 := one_pow 2
  have hint_snd_sq : Integrable
      (fun w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ ‖w.2‖ ^ 2) π := by
    refine Integrable.of_bound (by fun_prop : Continuous fun
        w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ ‖w.2‖ ^ 2).aestronglyMeasurable 1 ?_
    filter_upwards [hae₂] with w hw2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc ‖w.2‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg w.2) hw2 2
      _ = 1 := one_pow 2
  have hint_diff_sq : Integrable
      (fun w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ ‖w.2 - w.1‖ ^ 2) π := by
    have heq : (fun w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ ‖w.2 - w.1‖ ^ 2) =
        fun w ↦ (‖w.2‖ ^ 2 - 2 * inner ℝ w.2 w.1) + ‖w.1‖ ^ 2 := by
      ext w
      exact norm_sub_sq_real w.2 w.1
    rw [heq]
    exact (hint_snd_sq.sub (hint_inner.const_mul 2)).add hint_fst_sq
  have hI_inner : ∫ w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ, inner ℝ w.2 w.1 ∂π =
      ∫ u : EuclideanSpace ℝ Θ, ‖u‖ ^ 2 ∂(posteriorLaw p P) := by
    have hdis := Measure.integral_condKernel (ρ := π) hint_inner
    rw [hπ.fst_eq] at hdis
    rw [← hdis]
    have hae_int : ∀ᵐ u ∂(posteriorLaw p P),
        Integrable (fun v : EuclideanSpace ℝ Θ ↦ v) (π.condKernel u) := by
      have hcond := hπ.integrable_snd.condKernel_ae
      rwa [hπ.fst_eq] at hcond
    refine integral_congr_ae ?_
    filter_upwards [hae_int, hπ.ae_integral_condKernel_eq] with u hu_int hu_mean
    have hcomm := (innerSL ℝ u).integral_comp_comm hu_int
    have hswap : (fun v : EuclideanSpace ℝ Θ ↦ inner ℝ v u) = fun v ↦ (innerSL ℝ u) v :=
      funext fun v ↦ real_inner_comm u v
    rw [hswap, hcomm, hu_mean]
    exact real_inner_self_eq_norm_sq u
  have hI_fst : ∫ w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ, ‖w.1‖ ^ 2 ∂π =
      ∫ u : EuclideanSpace ℝ Θ, ‖u‖ ^ 2 ∂(posteriorLaw p P) := by
    rw [← hπ.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable
      (by fun_prop : Continuous fun u : EuclideanSpace ℝ Θ ↦ ‖u‖ ^ 2).aestronglyMeasurable]
  have hI_snd : ∫ w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ, ‖w.2‖ ^ 2 ∂π =
      ∫ v : EuclideanSpace ℝ Θ, ‖v‖ ^ 2 ∂(posteriorLaw p Q) := by
    rw [← hπ.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ Θ ↦ ‖v‖ ^ 2).aestronglyMeasurable]
  have hzero : ∫ w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ, ‖w.2 - w.1‖ ^ 2 ∂π = 0 := by
    have heq : (fun w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ ‖w.2 - w.1‖ ^ 2) =
        fun w ↦ (‖w.2‖ ^ 2 - 2 * inner ℝ w.2 w.1) + ‖w.1‖ ^ 2 := by
      ext w
      exact norm_sub_sq_real w.2 w.1
    rw [heq,
      integral_add (f := fun w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦
          ‖w.2‖ ^ 2 - 2 * inner ℝ w.2 w.1)
        (g := fun w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ ‖w.1‖ ^ 2)
        (hint_snd_sq.sub (hint_inner.const_mul 2)) hint_fst_sq,
      integral_sub (f := fun w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ ‖w.2‖ ^ 2)
        (g := fun w : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ ↦ 2 * inner ℝ w.2 w.1)
        hint_snd_sq (hint_inner.const_mul 2),
      integral_const_mul, hI_snd, hI_inner, hI_fst, hsq]
    ring
  have hae_eq : (Prod.snd : EuclideanSpace ℝ Θ × EuclideanSpace ℝ Θ → EuclideanSpace ℝ Θ) =ᵐ[π]
      Prod.fst := by
    have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_diff_sq).mp hzero
    filter_upwards [hae_sq] with w hw
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw))
  rw [← hπ.snd_eq, ← hπ.fst_eq, Measure.snd, Measure.fst]
  exact Measure.map_congr hae_eq.symm

/-- **Blackwell equivalence via equality of posterior laws**: under a full-support prior `p`
(`∀ θ, 0 < p.real {θ}`) on finite discrete `Θ`, two Markov experiments `P : Kernel Θ X` and
`Q : Kernel Θ Y` into standard Borel spaces `X` and `Y` are Blackwell equivalent if and only if
`posteriorLaw p P = posteriorLaw p Q`. -/
theorem isBlackwellEquivalent_iff_posteriorLaw_eq {Θ X Y : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [DiscreteMeasurableSpace Θ] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (p : Measure Θ) [IsProbabilityMeasure p] (hp_pos : ∀ θ : Θ, 0 < p.real {θ})
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q] :
    IsBlackwellEquivalent P Q ↔ posteriorLaw p P = posteriorLaw p Q := by
  refine ⟨fun h ↦ h.posteriorLaw_eq p, fun h ↦ ?_⟩
  rw [isBlackwellEquivalent_iff]
  have hcx₁ : ConvexOrder (posteriorLaw p Q) (posteriorLaw p P) := by
    rw [← h]
    exact ConvexOrder.refl (hasFiniteFirstMoment_posteriorLaw p P)
  have hcx₂ : ConvexOrder (posteriorLaw p P) (posteriorLaw p Q) := by
    rw [h]
    exact ConvexOrder.refl (hasFiniteFirstMoment_posteriorLaw p Q)
  exact ⟨isBlackwellSufficient_of_convexOrder_posteriorLaw p hp_pos P Q hcx₁,
    isBlackwellSufficient_of_convexOrder_posteriorLaw p hp_pos Q P hcx₂⟩

end BlackwellEquivalenceStandardBorel

/-! ### Strict separation witnesses on `(Θ = Bool, X = ℝ, Y = ℝ)` -/

section Witnesses

/-- The uniform probability prior on `Bool` assigning mass `1 / 2` to each state. -/
def uniformBoolPrior : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

/-- Definitional unfolding of `ProbabilityTheory.uniformBoolPrior`. -/
lemma uniformBoolPrior_def :
    uniformBoolPrior = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) := by rfl

/-- `uniformBoolPrior` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_uniformBoolPrior : IsProbabilityMeasure uniformBoolPrior := by
  refine ⟨?_⟩
  rw [uniformBoolPrior_def, smul_apply, smul_eq_mul, add_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Every singleton `{θ}` in `Bool` has strictly positive real mass `1 / 2` under
`uniformBoolPrior`. -/
theorem uniformBoolPrior_real_pos (θ : Bool) : 0 < uniformBoolPrior.real {θ} := by
  rw [uniformBoolPrior_def, Measure.real_def, smul_apply, smul_eq_mul, add_apply]
  cases θ <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- Informative Markov experiment `Bool → ℝ` sending `false ↦ δ₀` and `true ↦ δ₁`. -/
def boolIndicatorExp : Kernel Bool ℝ :=
  Kernel.deterministic (fun θ : Bool ↦ if θ then (1 : ℝ) else 0) Measurable.of_discrete

/-- Definitional unfolding of `ProbabilityTheory.boolIndicatorExp`. -/
lemma boolIndicatorExp_def :
    boolIndicatorExp =
      Kernel.deterministic (fun θ : Bool ↦ if θ then (1 : ℝ) else 0) Measurable.of_discrete := by
  rfl

/-- `boolIndicatorExp` is a Markov kernel. -/
theorem isMarkovKernel_boolIndicatorExp : IsMarkovKernel boolIndicatorExp := by
  rw [boolIndicatorExp_def]
  infer_instance

/-- Uninformative constant Markov experiment `Bool → ℝ` sending both states to `δ₀`. -/
def boolUninformativeExp : Kernel Bool ℝ :=
  Kernel.const Bool (Measure.dirac (0 : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.boolUninformativeExp`. -/
lemma boolUninformativeExp_def :
    boolUninformativeExp = Kernel.const Bool (Measure.dirac (0 : ℝ)) := by rfl

/-- `boolUninformativeExp` is a Markov kernel. -/
theorem isMarkovKernel_boolUninformativeExp : IsMarkovKernel boolUninformativeExp := by
  rw [boolUninformativeExp_def]
  infer_instance

/-- `boolIndicatorExp` is Blackwell sufficient for `boolUninformativeExp`. -/
theorem isBlackwellSufficient_boolIndicatorExp_boolUninformativeExp :
    IsBlackwellSufficient boolIndicatorExp boolUninformativeExp := by
  let _ : IsMarkovKernel boolIndicatorExp := isMarkovKernel_boolIndicatorExp
  rw [boolUninformativeExp_def]
  exact isBlackwellSufficient_const_right boolIndicatorExp (Measure.dirac (0 : ℝ))

/-- `boolUninformativeExp` is not Blackwell sufficient for `boolIndicatorExp`. -/
theorem not_isBlackwellSufficient_boolUninformativeExp_boolIndicatorExp :
    ¬ IsBlackwellSufficient boolUninformativeExp boolIndicatorExp := by
  rw [isBlackwellSufficient_iff]
  rintro ⟨M, hM, heq⟩
  have hf := congr_arg (fun K : Kernel Bool ℝ ↦ (K false) {1}) heq
  have ht := congr_arg (fun K : Kernel Bool ℝ ↦ (K true) {1}) heq
  simp only [boolUninformativeExp_def, Kernel.comp_const, Kernel.const_apply] at hf ht
  have hdir : (boolIndicatorExp false) ({1} : Set ℝ) =
      (boolIndicatorExp true) ({1} : Set ℝ) := hf.trans ht.symm
  simp only [boolIndicatorExp_def, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))] at hdir
  simp at hdir

/-- Non-vacuity and strict separation witness on `(Θ = Bool, X = ℝ, Y = ℝ)`: under
`uniformBoolPrior`, `boolIndicatorExp` is strictly more Blackwell informative than
`boolUninformativeExp`, their posterior laws satisfy `ConvexOrder` in one direction only, and
they are distinct and not Blackwell equivalent. -/
theorem exists_strict_blackwell_standardBorel_witness :
    ∃ (p : Measure Bool) (_ : IsProbabilityMeasure p)
      (P Q : Kernel Bool ℝ) (_ : IsMarkovKernel P) (_ : IsMarkovKernel Q),
      (∀ θ : Bool, 0 < p.real {θ}) ∧
        IsBlackwellSufficient P Q ∧ ¬ IsBlackwellSufficient Q P ∧
        ¬ IsBlackwellEquivalent P Q ∧
        ConvexOrder (posteriorLaw p Q) (posteriorLaw p P) ∧
        ¬ ConvexOrder (posteriorLaw p P) (posteriorLaw p Q) ∧
        posteriorLaw p P ≠ posteriorLaw p Q := by
  let _ : IsProbabilityMeasure uniformBoolPrior := isProbabilityMeasure_uniformBoolPrior
  let _ : IsMarkovKernel boolIndicatorExp := isMarkovKernel_boolIndicatorExp
  let _ : IsMarkovKernel boolUninformativeExp := isMarkovKernel_boolUninformativeExp
  have hPQ : IsBlackwellSufficient boolIndicatorExp boolUninformativeExp :=
    isBlackwellSufficient_boolIndicatorExp_boolUninformativeExp
  have hnQP : ¬ IsBlackwellSufficient boolUninformativeExp boolIndicatorExp :=
    not_isBlackwellSufficient_boolUninformativeExp_boolIndicatorExp
  have hnEq : ¬ IsBlackwellEquivalent boolIndicatorExp boolUninformativeExp := fun h ↦ by
    rw [isBlackwellEquivalent_iff] at h
    exact hnQP h.2
  have hcx : ConvexOrder (posteriorLaw uniformBoolPrior boolUninformativeExp)
      (posteriorLaw uniformBoolPrior boolIndicatorExp) :=
    convexOrder_posteriorLaw_of_isBlackwellSufficient uniformBoolPrior hPQ
  have hn_cx : ¬ ConvexOrder (posteriorLaw uniformBoolPrior boolIndicatorExp)
      (posteriorLaw uniformBoolPrior boolUninformativeExp) := fun h ↦
    hnQP (isBlackwellSufficient_of_convexOrder_posteriorLaw uniformBoolPrior
      uniformBoolPrior_real_pos boolUninformativeExp boolIndicatorExp h)
  have hne : posteriorLaw uniformBoolPrior boolIndicatorExp ≠
      posteriorLaw uniformBoolPrior boolUninformativeExp := fun h ↦ by
    apply hn_cx
    rw [h]
    exact ConvexOrder.refl (hasFiniteFirstMoment_posteriorLaw uniformBoolPrior boolUninformativeExp)
  exact ⟨uniformBoolPrior, inferInstance, boolIndicatorExp, boolUninformativeExp, inferInstance,
    inferInstance, uniformBoolPrior_real_pos, hPQ, hnQP, hnEq, hcx, hn_cx, hne⟩

end Witnesses

end ProbabilityTheory
