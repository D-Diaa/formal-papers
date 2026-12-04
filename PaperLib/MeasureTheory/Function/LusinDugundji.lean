module

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import TauCeti.MeasureTheory.Function.Lusin
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Lusin–Dugundji Continuous Approximation

Combines Lusin's theorem for measurable maps on finite Borel measures over metrizable spaces with
Dugundji's extension theorem for convex subsets of locally convex real topological vector spaces,
yielding global continuous approximations agreeing outside sets of arbitrarily small measure. In
particular, embedding `MeasureTheory.ProbabilityMeasure Y` into the locally convex space
`(Y →ᵇ ℝ) → ℝ` of real functionals on bounded continuous functions provides weakly continuous
approximations to arbitrary measurable Markov kernels.

## Main declarations

* `MeasureTheory.exists_continuousMap_convex_measure_sdiff_lt` — global continuous approximation of
  a measurable map into a nonempty convex subset of a locally convex real topological vector space,
  agreeing outside an open set of measure `< ε`.
* `MeasureTheory.probabilityMeasureWeakEmbedding` — canonical evaluation map embedding
  `MeasureTheory.ProbabilityMeasure Y` into `(Y →ᵇ ℝ) → ℝ`.
* `MeasureTheory.convex_range_probabilityMeasureWeakEmbedding` — convexity of the range of
  `probabilityMeasureWeakEmbedding`.
* `MeasureTheory.isEmbedding_probabilityMeasureWeakEmbedding` — proof that
  `probabilityMeasureWeakEmbedding` is a topological embedding.
* `MeasureTheory.exists_continuous_probabilityMeasure_measure_sdiff_lt` — global weakly continuous
  approximation of a measurable `ProbabilityMeasure Y`-valued map, agreeing outside an open set
  of measure `< ε`.

## References

* R. M. Dudley, *Real Analysis and Probability*, Cambridge University Press, 2002, Theorem 7.5.2
  (Lusin's theorem);
* J. Dugundji, *An extension of Tietze's theorem*, Pacific J. Math. 1 (1951), 353–367,
  Theorem 4.1 (Dugundji's extension theorem).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ENNReal NNReal

universe u v w

namespace MeasureTheory

section ConvexTarget

variable {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
  {E : Type w} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lusin–Dugundji approximation into convex sets.** Any measurable map `f : X → E` taking
values in a nonempty convex set `C ⊆ E` on a metrizable Borel space `X` with a finite measure `μ`
admits, for every `ε > 0`, a closed set `F ⊆ X` with `μ (Fᶜ) < ε` and a global continuous map
`g : C(X, E)` taking values in `C` and agreeing with `f` on `F`. -/
theorem exists_continuousMap_convex_measure_sdiff_lt (μ : Measure X) [IsFiniteMeasure μ]
    {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    {f : X → E} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ C)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (F : Set X) (g : C(X, E)),
      IsClosed F ∧ μ (Fᶜ) < ε ∧ (∀ x, g x ∈ C) ∧ ∀ x ∈ F, g x = f x := by
  have : μ.WeaklyRegular :=
    (Measure.InnerRegularWRT.of_pseudoMetrizableSpace μ).weaklyRegular_of_finite
  obtain ⟨F, -, hF_closed, hF_mu, hF_cont⟩ :=
    hf_meas.exists_isClosed_measure_sdiff_lt_continuousOn MeasurableSet.univ (measure_ne_top μ univ)
      hε
  replace hF_mu : μ Fᶜ < ε := by rw [Set.compl_eq_univ_sdiff]; exact hF_mu
  let f₀ : C(F, C) :=
    ⟨fun x ↦ ⟨f x.1, hf_mem x.1⟩, hF_cont.domRestrict.subtype_mk _⟩
  obtain ⟨G, hG_res, -⟩ :=
    TopologicalSpace.dugundji_extension_of_convex hF_closed hC_ne hC_conv f₀
  refine ⟨F, ⟨fun x ↦ (G x).1, continuous_subtype_val.comp G.continuous⟩, hF_closed, hF_mu,
    fun x ↦ (G x).2, fun x hx ↦ ?_⟩
  have h1 := DFunLike.congr_fun hG_res ⟨x, hx⟩
  exact congrArg Subtype.val h1

end ConvexTarget

section ProbabilityMeasureDef

variable {Y : Type v} [TopologicalSpace Y] [MeasurableSpace Y]

/-- The canonical evaluation map embedding `ProbabilityMeasure Y` into `(Y →ᵇ ℝ) → ℝ` via
integration of bounded continuous functions. -/
def probabilityMeasureWeakEmbedding (ν : ProbabilityMeasure Y) (f : Y →ᵇ ℝ) : ℝ :=
  ∫ y, f y ∂ν

@[simp]
theorem probabilityMeasureWeakEmbedding_apply (ν : ProbabilityMeasure Y) (f : Y →ᵇ ℝ) :
    probabilityMeasureWeakEmbedding ν f = ∫ y, f y ∂ν := by
  rfl

end ProbabilityMeasureDef

section ProbabilityMeasureConvex

variable {Y : Type v} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- The range of `probabilityMeasureWeakEmbedding` is a convex subset of `(Y →ᵇ ℝ) → ℝ`. -/
theorem convex_range_probabilityMeasureWeakEmbedding :
    Convex ℝ (Set.range (probabilityMeasureWeakEmbedding (Y := Y))) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  let ρm : Measure Y := ENNReal.ofReal a • (μ : Measure Y) + ENNReal.ofReal b • (ν : Measure Y)
  have hρ_prob : IsProbabilityMeasure ρm := by
    refine ⟨?_⟩
    simp only [ρm, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  let ρ : ProbabilityMeasure Y := ⟨ρm, hρ_prob⟩
  refine ⟨ρ, ?_⟩
  ext f
  rw [probabilityMeasureWeakEmbedding_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hf_int_μ : Integrable f (μ : Measure Y) := f.integrable (μ : Measure Y)
  have hf_int_ν : Integrable f (ν : Measure Y) := f.integrable (ν : Measure Y)
  change ∫ y, f y ∂ρm = a * ∫ y, f y ∂μ + b * ∫ y, f y ∂ν
  rw [integral_add_measure (hf_int_μ.smul_measure ENNReal.ofReal_ne_top)
      (hf_int_ν.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure]
  simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

end ProbabilityMeasureConvex

section ProbabilityMeasureEmbedding

variable {Y : Type v} [TopologicalSpace Y] [PseudoMetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

private def bcnnToReal (g : Y →ᵇ ℝ≥0) : Y →ᵇ ℝ :=
  ⟨⟨fun y ↦ (g y : ℝ), NNReal.continuous_coe.comp g.continuous⟩,
    ⟨g.map_bounded'.choose, fun x y ↦ by
      have hb := g.map_bounded'.choose_spec x y
      rwa [Real.dist_eq, ← NNReal.dist_eq]⟩⟩

/-- The evaluation map `probabilityMeasureWeakEmbedding` is a topological embedding of
`ProbabilityMeasure Y` into `(Y →ᵇ ℝ) → ℝ`. -/
theorem isEmbedding_probabilityMeasureWeakEmbedding :
    Topology.IsEmbedding (probabilityMeasureWeakEmbedding (Y := Y)) := by
  have h_cont : Continuous (probabilityMeasureWeakEmbedding (Y := Y)) :=
    continuous_pi fun f ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have h_inj : Function.Injective (probabilityMeasureWeakEmbedding (Y := Y)) := by
    intro μ ν h
    have ht : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have hf : (∫ y, f y ∂μ) = (∫ y, f y ∂ν) := congrFun h f
      rw [hf]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds ht
  let Φ : ProbabilityMeasure Y → (Y →ᵇ ℝ≥0) → ℝ≥0 := fun ν ↦ (ν.toWeakDualBCNN : (Y →ᵇ ℝ≥0) → ℝ≥0)
  have hΦ : Topology.IsInducing Φ :=
    (Topology.IsInducing.mk
      (f := fun φ : WeakDual ℝ≥0 (Y →ᵇ ℝ≥0) ↦ (φ : (Y →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp <|
      (Topology.IsInducing.mk (f := FiniteMeasure.toWeakDualBCNN (Ω := Y)) rfl).comp
        (ProbabilityMeasure.toFiniteMeasure_isEmbedding Y).isInducing
  let Ψ : ((Y →ᵇ ℝ) → ℝ) → (Y →ᵇ ℝ≥0) → ℝ≥0 := fun L g ↦ Real.toNNReal (L (bcnnToReal g))
  have hΨ_cont : Continuous Ψ :=
    continuous_pi fun g ↦ continuous_real_toNNReal.comp (continuous_apply (bcnnToReal g))
  have h_comp : Ψ ∘ probabilityMeasureWeakEmbedding = Φ := by
    ext ν g
    simp only [Function.comp_apply, Ψ, Φ, probabilityMeasureWeakEmbedding_apply,
      ProbabilityMeasure.toWeakDualBCNN_apply]
    have hg_meas : AEMeasurable (fun y ↦ (g y : ℝ≥0∞)) (ν : Measure Y) :=
      g.continuous.measurable.coe_nnreal_ennreal.aemeasurable
    have h_eq : ∫ y, (bcnnToReal g) y ∂ν = (∫⁻ y, (g y : ℝ≥0∞) ∂ν).toReal := by
      have hb : (fun y ↦ (bcnnToReal g) y) = fun y ↦ (g y : ℝ≥0∞).toReal := rfl
      rw [hb, integral_toReal hg_meas (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
    rw [h_eq]
    exact congrArg NNReal.toReal Real.toNNReal_coe
  exact ⟨Topology.IsInducing.of_comp h_cont hΨ_cont (h_comp ▸ hΦ), h_inj⟩

end ProbabilityMeasureEmbedding

section ProbabilityMeasureTarget

variable {Y : Type v} [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- **Lusin–Dugundji approximation for probability-measure-valued kernels.** For a metrizable
Borel space `X` with a finite measure `μ` and a nonempty separable pseudometrizable Borel space
`Y`, any measurable map `p : X → ProbabilityMeasure Y` agrees, for every `ε > 0`, on a closed
set `D ⊆ X` with `μ (Dᶜ) < ε` with a weakly continuous map `pC : C(X, ProbabilityMeasure Y)`. -/
theorem exists_continuous_probabilityMeasure_measure_sdiff_lt [Nonempty Y]
    {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (p : X → ProbabilityMeasure Y) (hp_meas : Measurable p)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (D : Set X) (pC : C(X, ProbabilityMeasure Y)),
      IsClosed D ∧ μ (Dᶜ) < ε ∧ ∀ x ∈ D, pC x = p x := by
  have : μ.WeaklyRegular :=
    (Measure.InnerRegularWRT.of_pseudoMetrizableSpace μ).weaklyRegular_of_finite
  have : SecondCountableTopology (ProbabilityMeasure Y) := by
    let : PseudoMetricSpace (ProbabilityMeasure Y) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure Y)
    exact UniformSpace.secondCountable_of_separable (ProbabilityMeasure Y)
  obtain ⟨D, -, hD_closed, hD_mu, hD_cont⟩ :=
    hp_meas.exists_isClosed_measure_sdiff_lt_continuousOn MeasurableSet.univ (measure_ne_top μ univ)
      hε
  replace hD_mu : μ Dᶜ < ε := by rw [Set.compl_eq_univ_sdiff]; exact hD_mu
  let emb := isEmbedding_probabilityMeasureWeakEmbedding (Y := Y)
  let hHomeo : ProbabilityMeasure Y ≃ₜ Set.range (probabilityMeasureWeakEmbedding (Y := Y)) :=
    emb.toHomeomorph
  have hC_ne : (Set.range (probabilityMeasureWeakEmbedding (Y := Y))).Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    let δ₀ : ProbabilityMeasure Y := ⟨Measure.dirac y₀, Measure.dirac.isProbabilityMeasure⟩
    exact ⟨probabilityMeasureWeakEmbedding δ₀, mem_range_self _⟩
  let f₀ : C(D, Set.range (probabilityMeasureWeakEmbedding (Y := Y))) :=
    ⟨fun x ↦ hHomeo (p x.1), hHomeo.continuous.comp hD_cont.domRestrict⟩
  obtain ⟨G, hG_res, -⟩ := TopologicalSpace.dugundji_extension_of_convex hD_closed hC_ne
    (convex_range_probabilityMeasureWeakEmbedding (Y := Y)) f₀
  let pC : C(X, ProbabilityMeasure Y) :=
    ⟨fun x ↦ hHomeo.symm (G x), hHomeo.symm.continuous.comp G.continuous⟩
  refine ⟨D, pC, hD_closed, hD_mu, fun x hx ↦ ?_⟩
  have h1 := DFunLike.congr_fun hG_res ⟨x, hx⟩
  have h2 : pC x = hHomeo.symm (f₀ ⟨x, hx⟩) := congrArg hHomeo.symm h1
  simpa [pC, f₀] using h2

end ProbabilityMeasureTarget

end MeasureTheory
