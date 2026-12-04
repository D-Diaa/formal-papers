module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Cdf.QuantileConvergence
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Positive Regression Dependence on a Subset (PRDS)

This module formalizes Positive Regression Dependence on a Subset (`ProbabilityTheory.IsPRDSOn`
and `ProbabilityTheory.IsPRDS`) in the sense of Benjamini and Yekutieli (2001) and Sarkar (2002),
together with kernel disintegration criteria, structural closure laws, two-component
stochastically ordered mixtures, positively correlated one-sided Gaussian `p`-values, and
sharpness witnesses.

## Main declarations

* `ProbabilityTheory.IsPRDSOn`, `ProbabilityTheory.IsPRDS`,
  `ProbabilityTheory.isPRDSOn_iff_exists_monotone_real`: PRDS via `ProbabilityTheory.condDistrib`
  and its `.real` characterization.
* `ProbabilityTheory.exists_monotone_condDistrib_of_condKernel`,
  `ProbabilityTheory.isPRDSOn_of_condKernel`: explicit Markov-kernel disintegration criteria on a
  full-measure support set.
* `ProbabilityTheory.IsPRDSOn.mono`, `ProbabilityTheory.IsPRDSOn.comp_equiv`,
  `ProbabilityTheory.IsPRDSOn.comp_strictMono`, `ProbabilityTheory.iIndepFun.isPRDS`,
  `ProbabilityTheory.IsPRDSOn.sumElim_indep`, `ProbabilityTheory.IsPRDS.snoc_indep`: subset
  monotonicity, strictly monotone invariance, mutual independence, and independent extensions.
* `ProbabilityTheory.twoComponentMixture`, `ProbabilityTheory.isPRDS_twoComponentMixture`,
  `ProbabilityTheory.isPRDS_twoComponentMixture_of_maps`: stochastically ordered latent mixtures.
* `ProbabilityTheory.hasLaw_gaussianQ_uniformMeasure`,
  `ProbabilityTheory.isPRDS_gaussianQ_commonFactor`,
  `ProbabilityTheory.isPRDS_gaussianQ_equicorr`: uniform marginals and PRDS for one-sided
  positively correlated Gaussian `p`-values.
* `ProbabilityTheory.isPRDS_id_pi_uniform_fin_two`,
  `ProbabilityTheory.isPRDS_gaussianQ_equicorr_half_fin_two`,
  `ProbabilityTheory.not_isPRDS_countermonotonic_uniform_fin_two`,
  `ProbabilityTheory.not_isPRDS_gaussianQ_signOpposite`: base-case and sharpness examples.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Canonical PRDS Definition and Basic Equivalences -/

section Definitions

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]

/-- A real-valued random family `X : Ω → ι → ℝ` is **positively regression dependent on a subset**
`I₀ : Set ι` under a finite measure `μ` (`IsPRDSOn X I₀ μ`) if for every `i ∈ I₀` and every
measurable upper set `D : Set (ι → ℝ)`, the conditional probability
`u ↦ condDistrib X (fun ω ↦ X ω i) μ u D` admits a `μ.map (fun ω ↦ X ω i)`-almost-everywhere
nondecreasing version `g : ℝ → ℝ≥0∞`. -/
def IsPRDSOn (X : Ω → ι → ℝ) (I₀ : Set ι) (μ : Measure Ω) [IsFiniteMeasure μ] : Prop :=
  ∀ i ∈ I₀, ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
    ∃ g : ℝ → ℝ≥0∞, Monotone g ∧
      (fun u ↦ condDistrib X (fun ω ↦ X ω i) μ u D) =ᵐ[μ.map (fun ω ↦ X ω i)] g

/-- Characterization of `ProbabilityTheory.IsPRDSOn` via `condDistrib`. -/
theorem isPRDSOn_iff (X : Ω → ι → ℝ) (I₀ : Set ι) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsPRDSOn X I₀ μ ↔
      ∀ i ∈ I₀, ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
        ∃ g : ℝ → ℝ≥0∞, Monotone g ∧
          (fun u ↦ condDistrib X (fun ω ↦ X ω i) μ u D) =ᵐ[μ.map (fun ω ↦ X ω i)] g := Iff.rfl

/-- A real-valued random family `X : Ω → ι → ℝ` is **positively regression dependent** (`IsPRDS`)
under a finite measure `μ` if `IsPRDSOn X Set.univ μ` holds. -/
def IsPRDS (X : Ω → ι → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] : Prop := IsPRDSOn X Set.univ μ

/-- Characterization of `ProbabilityTheory.IsPRDS` as `IsPRDSOn` on `Set.univ`. -/
theorem isPRDS_iff (X : Ω → ι → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsPRDS X μ ↔ IsPRDSOn X Set.univ μ := Iff.rfl

/-- Restricting `IsPRDS` on `Set.univ` to any subset `I₀ : Set ι`. -/
theorem IsPRDS.isPRDSOn {X : Ω → ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h : IsPRDS X μ) (I₀ : Set ι) : IsPRDSOn X I₀ μ :=
  fun i _ D hD_up hD_meas ↦ h i (Set.mem_univ i) D hD_up hD_meas

/-- `IsPRDSOn X Set.univ μ` coincides with `IsPRDS X μ`. -/
theorem isPRDSOn_univ (X : Ω → ι → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsPRDSOn X Set.univ μ ↔ IsPRDS X μ := Iff.rfl

/-- Real-valued conditional probability characterization of `ProbabilityTheory.IsPRDSOn`: the
`ℝ≥0∞`-valued condition is equivalent to the existence of a nondecreasing `g : ℝ → ℝ` matching
`u ↦ (condDistrib X (fun ω ↦ X ω i) μ u).real D` almost everywhere. -/
theorem isPRDSOn_iff_exists_monotone_real (X : Ω → ι → ℝ) (I₀ : Set ι) (μ : Measure Ω)
    [IsFiniteMeasure μ] :
    IsPRDSOn X I₀ μ ↔
      ∀ i ∈ I₀, ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
        ∃ g : ℝ → ℝ, Monotone g ∧
          (fun u ↦ (condDistrib X (fun ω ↦ X ω i) μ u).real D) =ᵐ[μ.map (fun ω ↦ X ω i)] g := by
  refine ⟨fun h i hi D hD_up hD_meas ↦ ?_, fun h i hi D hD_up hD_meas ↦ ?_⟩
  · obtain ⟨g, hg_mono, h_ae⟩ := h i hi D hD_up hD_meas
    refine ⟨fun u ↦ (min (g u) 1).toReal, fun _ _ huv ↦ ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ 1))
      (le_min ((min_le_left _ 1).trans (hg_mono huv)) (min_le_right _ 1)), ?_⟩
    filter_upwards [h_ae] with u hu
    rw [measureReal_def, ← hu, min_eq_left (prob_le_one : condDistrib X _ μ u D ≤ 1)]
  · obtain ⟨g, hg_mono, h_ae⟩ := h i hi D hD_up hD_meas
    refine ⟨fun u ↦ ENNReal.ofReal (g u),
      fun _ _ huv ↦ ENNReal.ofReal_le_ofReal (hg_mono huv), ?_⟩
    filter_upwards [h_ae] with u hu
    rw [← hu, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ D)]

/-- Real-valued conditional probability characterization of `ProbabilityTheory.IsPRDS`. -/
theorem isPRDS_iff_exists_monotone_real (X : Ω → ι → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsPRDS X μ ↔
      ∀ i : ι, ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
        ∃ g : ℝ → ℝ, Monotone g ∧
          (fun u ↦ (condDistrib X (fun ω ↦ X ω i) μ u).real D) =ᵐ[μ.map (fun ω ↦ X ω i)] g := by
  simpa [isPRDS_iff] using isPRDSOn_iff_exists_monotone_real X Set.univ μ

/-- Almost-everywhere equality of random vectors preserves `ProbabilityTheory.IsPRDSOn`. -/
theorem IsPRDSOn.congr_ae {X X' : Ω → ι → ℝ} {I₀ : Set ι} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : IsPRDSOn X I₀ μ) (h : X =ᵐ[μ] X') : IsPRDSOn X' I₀ μ := fun i hi D hD_up hD_meas ↦ by
  obtain ⟨g, hg_mono, h_ae⟩ := hX i hi D hD_up hD_meas
  have hi_ae : (fun ω ↦ X ω i) =ᵐ[μ] fun ω ↦ X' ω i := h.mono fun _ hω ↦ congrFun hω i
  exact ⟨g, hg_mono, by rw [← condDistrib_congr h hi_ae, ← Measure.map_congr hi_ae]; exact h_ae⟩

/-- Equivalence of `ProbabilityTheory.IsPRDSOn` under almost-everywhere equality. -/
theorem isPRDSOn_congr_ae {X X' : Ω → ι → ℝ} {I₀ : Set ι} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h : X =ᵐ[μ] X') : IsPRDSOn X I₀ μ ↔ IsPRDSOn X' I₀ μ :=
  ⟨fun hX ↦ hX.congr_ae h, fun hX' ↦ hX'.congr_ae h.symm⟩

/-- Almost-everywhere equality of random vectors preserves `ProbabilityTheory.IsPRDS`. -/
theorem IsPRDS.congr_ae {X X' : Ω → ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : IsPRDS X μ) (h : X =ᵐ[μ] X') : IsPRDS X' μ := IsPRDSOn.congr_ae hX h

/-- Equivalence of `ProbabilityTheory.IsPRDS` under almost-everywhere equality. -/
theorem isPRDS_congr_ae {X X' : Ω → ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h : X =ᵐ[μ] X') : IsPRDS X μ ↔ IsPRDS X' μ := isPRDSOn_congr_ae h

/-- `ProbabilityTheory.IsPRDSOn` for an `AEMeasurable` vector `X` under `μ` is equivalent to
`IsPRDSOn id` under its pushforward law `μ.map X`. -/
theorem isPRDSOn_map_iff {X : Ω → ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : AEMeasurable X μ) (I₀ : Set ι) :
    IsPRDSOn X I₀ μ ↔ IsPRDSOn (id : (ι → ℝ) → ι → ℝ) I₀ (μ.map X) := by
  have hcomp (i : ι) :
      condDistrib (id : (ι → ℝ) → ι → ℝ) (fun x : ι → ℝ ↦ x i) (μ.map X) =ᵐ[μ.map fun ω ↦ X ω i]
        condDistrib X (fun ω ↦ X ω i) μ := by
    simpa [Function.comp_def] using condDistrib_map (X := fun x : ι → ℝ ↦ x i)
      (Y := (id : (ι → ℝ) → ι → ℝ)) (measurable_pi_apply i).aemeasurable
      measurable_id.aemeasurable hX
  have hmap (i : ι) : (μ.map X).map (fun x : ι → ℝ ↦ x i) = μ.map (fun ω ↦ X ω i) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX]; rfl
  refine ⟨fun h i hi D hD_up hD_meas ↦ ?_, fun h i hi D hD_up hD_meas ↦ ?_⟩
  · obtain ⟨g, hg_mono, h_ae⟩ := h i hi D hD_up hD_meas; refine ⟨g, hg_mono, ?_⟩
    dsimp only [id_eq]; rw [hmap i]; filter_upwards [hcomp i, h_ae] with u hu1 hu2; rw [hu1, hu2]
  · obtain ⟨g, hg_mono, h_ae⟩ := h i hi D hD_up hD_meas; dsimp only [id_eq] at h_ae
    rw [hmap i] at h_ae; refine ⟨g, hg_mono, ?_⟩
    filter_upwards [hcomp i, h_ae] with u hu1 hu2; rw [← hu1, hu2]

/-- `ProbabilityTheory.IsPRDS` for an `AEMeasurable` vector `X` under `μ` is equivalent to
`IsPRDS id` under its pushforward law `μ.map X`. -/
theorem isPRDS_map_iff {X : Ω → ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : AEMeasurable X μ) : IsPRDS X μ ↔ IsPRDS (id : (ι → ℝ) → ι → ℝ) (μ.map X) := by
  simpa [isPRDS_iff] using isPRDSOn_map_iff hX Set.univ

/-- Transporting `IsPRDSOn id` along `HasLaw X ν μ`. -/
theorem IsPRDSOn.of_hasLaw {X : Ω → ι → ℝ} {ν : Measure (ι → ℝ)} {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hX : HasLaw X ν μ) {I₀ : Set ι}
    (hν : IsPRDSOn (id : (ι → ℝ) → ι → ℝ) I₀ ν) : IsPRDSOn X I₀ μ :=
  (isPRDSOn_map_iff hX.aemeasurable I₀).2 fun i hi D hD_up hD_meas ↦ by
    simpa [hX.map_eq] using hν i hi D hD_up hD_meas

/-- Transporting `IsPRDS id` along `HasLaw X ν μ`. -/
theorem IsPRDS.of_hasLaw {X : Ω → ι → ℝ} {ν : Measure (ι → ℝ)} {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hX : HasLaw X ν μ)
    (hν : IsPRDS (id : (ι → ℝ) → ι → ℝ) ν) : IsPRDS X μ := IsPRDSOn.of_hasLaw hX hν

end Definitions

/-! ### Explicit Markov-Kernel Disintegration Criterion -/

section KernelCriterion

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]

private lemma exists_monotone_condDistrib_of_condKernel_set {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℝ} (hX : AEMeasurable X μ) (i : ι) (κ : Kernel ℝ (ι → ℝ)) [IsFiniteKernel κ]
    (hκ : μ.map (fun ω ↦ (X ω i, X ω)) = μ.map (fun ω ↦ X ω i) ⊗ₘ κ)
    {S : Set ℝ} (hS_null : μ.map (fun ω ↦ X ω i) Sᶜ = 0)
    {D : Set (ι → ℝ)} (h_mono : MonotoneOn (fun u ↦ κ u D) S) :
    ∃ g : ℝ → ℝ≥0∞, Monotone g ∧
      (fun u ↦ condDistrib X (fun ω ↦ X ω i) μ u D) =ᵐ[μ.map (fun ω ↦ X ω i)] g := by
  have hXi : AEMeasurable (fun ω ↦ X ω i) μ := (measurable_pi_apply i).comp_aemeasurable hX
  refine ⟨fun u ↦ ⨆ x ∈ S ∩ Set.Iic u, κ x D, fun _ _ huv ↦ iSup₂_le fun x hx ↦
    le_iSup₂_of_le x ⟨hx.1, hx.2.trans huv⟩ le_rfl, ?_⟩
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hXi hX hκ,
    ae_iff.2 hS_null] with u hu_cd hu_S
  rw [hu_cd]; symm; exact le_antisymm (iSup₂_le fun x hx ↦ h_mono hx.1 hu_S hx.2)
    (le_iSup₂_of_le u ⟨hu_S, le_rfl⟩ le_rfl)

/-- Single-coordinate PRDS criterion from an explicit finite disintegration kernel `κ` that is
monotone on a full-measure support set `S : Set ℝ`. -/
theorem exists_monotone_condDistrib_of_condKernel {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℝ} (hX : AEMeasurable X μ) (i : ι) (κ : Kernel ℝ (ι → ℝ)) [IsFiniteKernel κ]
    (hκ : μ.map (fun ω ↦ (X ω i, X ω)) = μ.map (fun ω ↦ X ω i) ⊗ₘ κ)
    {S : Set ℝ} (hS_null : μ.map (fun ω ↦ X ω i) Sᶜ = 0)
    (h_mono : ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
      MonotoneOn (fun u ↦ κ u D) S) :
    ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
      ∃ g : ℝ → ℝ≥0∞, Monotone g ∧
        (fun u ↦ condDistrib X (fun ω ↦ X ω i) μ u D) =ᵐ[μ.map (fun ω ↦ X ω i)] g :=
  fun D hD_up hD_meas ↦
    exists_monotone_condDistrib_of_condKernel_set hX i κ hκ hS_null (h_mono D hD_up hD_meas)

/-- Real-valued single-coordinate PRDS criterion from a finite disintegration kernel `κ` whose
real-valued upper-set probabilities are monotone on a full-measure support set `S`. -/
theorem exists_monotone_condDistrib_of_condKernel_real {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℝ} (hX : AEMeasurable X μ) (i : ι) (κ : Kernel ℝ (ι → ℝ)) [IsFiniteKernel κ]
    (hκ : μ.map (fun ω ↦ (X ω i, X ω)) = μ.map (fun ω ↦ X ω i) ⊗ₘ κ)
    {S : Set ℝ} (hS_null : μ.map (fun ω ↦ X ω i) Sᶜ = 0)
    (h_mono : ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
      MonotoneOn (fun u ↦ (κ u).real D) S) :
    ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
      ∃ g : ℝ → ℝ≥0∞, Monotone g ∧
        (fun u ↦ condDistrib X (fun ω ↦ X ω i) μ u D) =ᵐ[μ.map (fun ω ↦ X ω i)] g :=
  exists_monotone_condDistrib_of_condKernel hX i κ hκ hS_null fun D hD_up hD_meas
      u hu v hv huv ↦ by
    have hle := h_mono D hD_up hD_meas hu hv huv
    dsimp only at hle ⊢; rw [measureReal_def, measureReal_def] at hle
    simpa only [ENNReal.ofReal_toReal (measure_ne_top (κ u) D),
      ENNReal.ofReal_toReal (measure_ne_top (κ v) D)] using ENNReal.ofReal_le_ofReal hle

/-- Subset PRDS criterion from coordinatewise finite disintegration kernels `κ i` that are
monotone on full-measure support sets `S i`. -/
theorem isPRDSOn_of_condKernel {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℝ} (hX : AEMeasurable X μ) {I₀ : Set ι}
    (κ : ∀ i ∈ I₀, Kernel ℝ (ι → ℝ)) (hκ_fin : ∀ i (hi : i ∈ I₀), IsFiniteKernel (κ i hi))
    (hκ : ∀ i (hi : i ∈ I₀),
      μ.map (fun ω ↦ (X ω i, X ω)) = μ.map (fun ω ↦ X ω i) ⊗ₘ κ i hi)
    (S : ∀ i ∈ I₀, Set ℝ)
    (hS_null : ∀ i (hi : i ∈ I₀), μ.map (fun ω ↦ X ω i) (S i hi)ᶜ = 0)
    (h_mono : ∀ i (hi : i ∈ I₀), ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
      MonotoneOn (fun u ↦ κ i hi u D) (S i hi)) :
    IsPRDSOn X I₀ μ := fun i hi D hD_up hD_meas ↦
  let _ := hκ_fin i hi
  exists_monotone_condDistrib_of_condKernel hX i (κ i hi) (hκ i hi)
    (hS_null i hi) (h_mono i hi) D hD_up hD_meas

/-- Real-valued subset PRDS criterion from coordinatewise finite disintegration kernels. -/
theorem isPRDSOn_of_condKernel_real {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℝ} (hX : AEMeasurable X μ) {I₀ : Set ι}
    (κ : ∀ i ∈ I₀, Kernel ℝ (ι → ℝ)) (hκ_fin : ∀ i (hi : i ∈ I₀), IsFiniteKernel (κ i hi))
    (hκ : ∀ i (hi : i ∈ I₀),
      μ.map (fun ω ↦ (X ω i, X ω)) = μ.map (fun ω ↦ X ω i) ⊗ₘ κ i hi)
    (S : ∀ i ∈ I₀, Set ℝ)
    (hS_null : ∀ i (hi : i ∈ I₀), μ.map (fun ω ↦ X ω i) (S i hi)ᶜ = 0)
    (h_mono : ∀ i (hi : i ∈ I₀), ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
      MonotoneOn (fun u ↦ (κ i hi u).real D) (S i hi)) :
    IsPRDSOn X I₀ μ := fun i hi D hD_up hD_meas ↦
  let _ := hκ_fin i hi
  exists_monotone_condDistrib_of_condKernel_real hX i (κ i hi) (hκ i hi)
    (hS_null i hi) (h_mono i hi) D hD_up hD_meas

/-- Full-index PRDS criterion from coordinatewise finite disintegration kernels. -/
theorem isPRDS_of_condKernel {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℝ} (hX : AEMeasurable X μ)
    (κ : ι → Kernel ℝ (ι → ℝ)) [∀ i, IsFiniteKernel (κ i)]
    (hκ : ∀ i : ι, μ.map (fun ω ↦ (X ω i, X ω)) = μ.map (fun ω ↦ X ω i) ⊗ₘ κ i)
    (S : ι → Set ℝ) (hS_null : ∀ i : ι, μ.map (fun ω ↦ X ω i) (S i)ᶜ = 0)
    (h_mono : ∀ i : ι, ∀ D : Set (ι → ℝ), IsUpperSet D → MeasurableSet D →
      MonotoneOn (fun u ↦ κ i u D) (S i)) :
    IsPRDS X μ :=
  isPRDSOn_of_condKernel hX (fun i _ ↦ κ i) (fun _ _ ↦ inferInstance) (fun i _ ↦ hκ i)
    (fun i _ ↦ S i) (fun i _ ↦ hS_null i) (fun i _ ↦ h_mono i)

end KernelCriterion

/-! ### Structural Properties of PRDS -/

section Structural

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma compProd_map_const_kernel_of_prod {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] (μ₀ : Measure ℝ) (ν : Measure β) [IsFiniteMeasure μ₀]
    [IsFiniteMeasure ν] {F : ℝ × β → γ} (hF : Measurable F) :
    (μ₀.prod ν).map (fun p : ℝ × β ↦ (p.1, F p)) =
      μ₀ ⊗ₘ ((Kernel.id ×ₖ Kernel.const ℝ ν).map F) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_fst.prodMk hF) hA, Measure.compProd_apply hA,
    Measure.prod_apply (hA.preimage (measurable_fst.prodMk hF))]
  refine lintegral_congr fun u ↦ ?_
  rw [Kernel.map_apply' _ hF _ (measurable_prodMk_left hA), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.prod_apply ((measurable_prodMk_left hA).preimage hF),
    lintegral_dirac]; rfl

private lemma map_prod_const_kernel_apply {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (ν : Measure β) [IsFiniteMeasure ν] {F : ℝ × β → γ} (hF : Measurable F)
    {D : Set γ} (hD : MeasurableSet D) (u : ℝ) :
    (((Kernel.id ×ₖ Kernel.const ℝ ν).map F) u) D = ν {y : β | F (u, y) ∈ D} := by
  rw [Kernel.map_apply' _ hF _ hD, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.prod_apply (hD.preimage hF), lintegral_dirac]; rfl

/-- `ProbabilityTheory.IsPRDSOn` is antitone in the index subset `I₀`. -/
theorem IsPRDSOn.mono {ι : Type*} [Countable ι] {X : Ω → ι → ℝ} {I₀ I₁ : Set ι}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hsub : I₁ ⊆ I₀) (h : IsPRDSOn X I₀ μ) :
    IsPRDSOn X I₁ μ := fun i hi D hD_up hD_meas ↦ h i (hsub hi) D hD_up hD_meas

/-- Every random vector is trivially PRDS on the empty subset. -/
theorem isPRDSOn_empty {ι : Type*} [Countable ι] (X : Ω → ι → ℝ) (μ : Measure Ω)
    [IsFiniteMeasure μ] : IsPRDSOn X ∅ μ := fun _ hi ↦ False.elim hi

/-- Reindexing coordinates along an equivalence `e : ι₀ ≃ ι₁` preserves `IsPRDSOn`. -/
theorem isPRDSOn_comp_equiv_iff {ι₀ ι₁ : Type*} [Countable ι₀] [Countable ι₁]
    (e : ι₀ ≃ ι₁) {X : Ω → ι₁ → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : AEMeasurable X μ) (I₀ : Set ι₁) :
    IsPRDSOn (fun ω i ↦ X ω (e i)) (e ⁻¹' I₀) μ ↔ IsPRDSOn X I₀ μ := by
  let Φ : (ι₀ → ℝ) ≃ᵐ (ι₁ → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  have hΦ_symm : ∀ x : ι₁ → ℝ, ∀ i : ι₀, Φ.symm x i = x (e i) := fun _ _ ↦ rfl
  have hΦ_apply : ∀ y : ι₀ → ℝ, ∀ j : ι₁, Φ y j = y (e.symm j) := fun y j ↦ by
    simpa [Φ.symm_apply_apply] using (hΦ_symm (Φ y) (e.symm j)).symm
  have hΦ_mono : Monotone Φ := fun _ _ hy j ↦ by rw [hΦ_apply, hΦ_apply]; exact hy _
  have hΦ_symm_mono : Monotone Φ.symm := fun _ _ hx i ↦ by rw [hΦ_symm, hΦ_symm]; exact hx _
  have hY : AEMeasurable (fun ω i ↦ X ω (e i)) μ := Φ.symm.measurable.comp_aemeasurable hX
  have hX_eq : Φ ∘ (fun ω j ↦ X ω (e j)) = X := funext fun ω ↦ Φ.apply_symm_apply (X ω)
  refine ⟨fun h i hi D hD_up hD_meas ↦ ?_, fun h i₀ hi₀ D hD_up hD_meas ↦ ?_⟩
  · have hXi : AEMeasurable (fun ω ↦ X ω (e (e.symm i))) μ :=
      (measurable_pi_apply (e (e.symm i))).comp_aemeasurable hX
    have hcd : condDistrib X (fun ω ↦ X ω (e (e.symm i))) μ =ᵐ[μ.map fun ω ↦ X ω (e (e.symm i))]
        (condDistrib (fun ω j ↦ X ω (e j)) (fun ω ↦ X ω (e (e.symm i))) μ).map Φ := by
      simpa only [hX_eq] using condDistrib_comp hXi hY Φ.measurable
    obtain ⟨g, hg_mono, h_ae⟩ := h (e.symm i) (by simpa using hi) (Φ ⁻¹' D)
      (hD_up.preimage hΦ_mono) (hD_meas.preimage Φ.measurable)
    refine ⟨g, hg_mono, ?_⟩; rw [← e.apply_symm_apply i]
    filter_upwards [hcd, h_ae] with u hu1 hu2
    rw [hu1, Kernel.map_apply' _ Φ.measurable _ hD_meas, ← hu2]
  · have hXi : AEMeasurable (fun ω ↦ X ω (e i₀)) μ :=
      (measurable_pi_apply (e i₀)).comp_aemeasurable hX
    obtain ⟨g, hg_mono, h_ae⟩ := h (e i₀) hi₀ (Φ.symm ⁻¹' D)
      (hD_up.preimage hΦ_symm_mono) (hD_meas.preimage Φ.symm.measurable)
    refine ⟨g, hg_mono, ?_⟩
    filter_upwards [condDistrib_comp hXi hX Φ.symm.measurable, h_ae] with u hu1 hu2
    rw [show condDistrib (fun ω i ↦ X ω (e i)) (fun ω ↦ X ω (e i₀)) μ u =
        ((condDistrib X (fun ω ↦ X ω (e i₀)) μ).map Φ.symm) u from hu1,
      Kernel.map_apply' _ Φ.symm.measurable _ hD_meas, ← hu2]

/-- Reindexing coordinates along an equivalence preserves `IsPRDSOn`. -/
theorem IsPRDSOn.comp_equiv {ι₀ ι₁ : Type*} [Countable ι₀] [Countable ι₁]
    (e : ι₀ ≃ ι₁) {X : Ω → ι₁ → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : AEMeasurable X μ) {I₀ : Set ι₁} (h : IsPRDSOn X I₀ μ) :
    IsPRDSOn (fun ω i ↦ X ω (e i)) (e ⁻¹' I₀) μ := (isPRDSOn_comp_equiv_iff e hX I₀).2 h

private lemma measurable_strictMono_leftInv {f : ℝ → ℝ} (hf : StrictMono f) :
    ∃ (I : Set ℝ) (ψ : ℝ → ℝ), MeasurableSet I ∧ MonotoneOn ψ I ∧ Measurable ψ ∧
      (∀ x : ℝ, f x ∈ I) ∧ (∀ x : ℝ, ψ (f x) = x) := by
  let I : Set ℝ := {y : ℝ | {x : ℝ | f x ≤ y}.Nonempty ∧ BddAbove {x : ℝ | f x ≤ y}}
  let g₀ : ℝ → ℝ := fun y ↦ sSup {x : ℝ | f x ≤ y}
  have hI_ord : I.OrdConnected := ⟨fun _ hy₁ _ hy₂ _ hy ↦
    ⟨⟨hy₁.1.some, hy₁.1.some_mem.trans hy.1⟩,
      hy₂.2.some, fun _ hz ↦ hy₂.2.some_mem (hz.trans hy.2)⟩⟩
  have hg₀_mono : MonotoneOn g₀ I := fun _ hy₁ _ hy₂ hy ↦
    csSup_le_csSup hy₂.2 hy₁.1 fun _ (hx : f _ ≤ _) ↦ hx.trans hy
  let ψ : ℝ → ℝ := I.indicator g₀
  have hmem (x₀ : ℝ) : f x₀ ∈ I :=
    ⟨⟨x₀, show f x₀ ≤ f x₀ from le_rfl⟩, x₀, fun _ hx ↦ hf.le_iff_le.1 hx⟩
  refine ⟨I, ψ, hI_ord.measurableSet, fun _ hy₁ _ hy₂ hy ↦ ?_,
    measurable_of_Iic fun c ↦ ?_, hmem, fun x₀ ↦ ?_⟩
  · simp only [ψ, Set.indicator_of_mem hy₁, Set.indicator_of_mem hy₂]; exact hg₀_mono hy₁ hy₂ hy
  · have hsub : MeasurableSet {y ∈ I | g₀ y ≤ c} := (⟨fun _ hy₁ _ hy₂ _ hy ↦
      ⟨hI_ord.out hy₁.1 hy₂.1 hy,
        (hg₀_mono (hI_ord.out hy₁.1 hy₂.1 hy) hy₂.1 hy.2).trans hy₂.2⟩⟩ :
      {y ∈ I | g₀ y ≤ c}.OrdConnected).measurableSet
    by_cases hc : 0 ≤ c
    · rw [show ψ ⁻¹' Set.Iic c = Iᶜ ∪ {y ∈ I | g₀ y ≤ c} by
        ext y; by_cases hy : y ∈ I <;> simp [ψ, hy, hc]]
      exact hI_ord.measurableSet.compl.union hsub
    · rw [show ψ ⁻¹' Set.Iic c = {y ∈ I | g₀ y ≤ c} by
        ext y; by_cases hy : y ∈ I <;> simp [ψ, hy, hc]]; exact hsub
  · have hset : {x : ℝ | f x ≤ f x₀} = Set.Iic x₀ := by ext x; exact hf.le_iff_le
    simp only [ψ, Set.indicator_of_mem (hmem x₀), g₀, hset, csSup_Iic]

/-- Componentwise strictly increasing transformations preserve `ProbabilityTheory.IsPRDSOn`. -/
theorem IsPRDSOn.comp_strictMono {ι : Type*} [Countable ι] {X : Ω → ι → ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : AEMeasurable X μ) {I₀ : Set ι}
    (hPRDS : IsPRDSOn X I₀ μ) (φ : ι → ℝ → ℝ) (hφ : ∀ i, StrictMono (φ i)) :
    IsPRDSOn (fun ω i ↦ φ i (X ω i)) I₀ μ := by
  have hφ_meas (i : ι) : Measurable (φ i) := (hφ i).monotone.measurable
  let Φ : (ι → ℝ) → (ι → ℝ) := fun x i ↦ φ i (x i)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun i ↦ (hφ_meas i).comp (measurable_pi_apply i)
  have hY : AEMeasurable (fun ω i ↦ φ i (X ω i)) μ := hΦ_meas.comp_aemeasurable hX
  intro i hi D hD_up hD_meas
  obtain ⟨I, ψ, hI_meas, hψ_mono, hψ_meas, hI_mem, hψ_inv⟩ := measurable_strictMono_leftInv (hφ i)
  let κ₀ : Kernel ℝ (ι → ℝ) := condDistrib X (fun ω ↦ X ω i) μ
  let κ : Kernel ℝ (ι → ℝ) := (κ₀.comap ψ hψ_meas).map Φ
  have hXi : AEMeasurable (fun ω ↦ X ω i) μ := (measurable_pi_apply i).comp_aemeasurable hX
  have hmap_i : μ.map (fun ω ↦ φ i (X ω i)) = (μ.map (fun ω ↦ X ω i)).map (φ i) := by
    rw [AEMeasurable.map_map_of_aemeasurable (hφ_meas i).aemeasurable hXi]; rfl
  have hκ_eq : μ.map (fun ω ↦ (φ i (X ω i), Φ (X ω))) = μ.map (fun ω ↦ φ i (X ω i)) ⊗ₘ κ := by
    refine Measure.ext fun s hs ↦ ?_
    have hprod_eq : μ.map (fun ω ↦ (φ i (X ω i), Φ (X ω))) =
        (μ.map (fun ω ↦ (X ω i, X ω))).map (Prod.map (φ i) Φ) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        ((hφ_meas i).prodMap hΦ_meas).aemeasurable (hXi.prodMk hX)]; rfl
    rw [hprod_eq, Measure.map_apply ((hφ_meas i).prodMap hΦ_meas) hs,
      ← compProd_map_condDistrib hXi hX,
      Measure.compProd_apply (((hφ_meas i).prodMap hΦ_meas) hs), Measure.compProd_apply hs,
      hmap_i, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (hφ_meas i)]
    refine lintegral_congr fun u ↦ ?_
    rw [Kernel.map_apply' _ hΦ_meas _ (measurable_prodMk_left hs), Kernel.comap_apply _ hψ_meas,
      hψ_inv u]; rfl
  obtain ⟨g, hg_mono, hg_ae⟩ := hPRDS i hi (Φ ⁻¹' D)
    (hD_up.preimage fun _ _ hxy j ↦ (hφ j).monotone (hxy j)) (hD_meas.preimage hΦ_meas)
  let T : Set ℝ := {u : ℝ | κ₀ u (Φ ⁻¹' D) = g u}
  have hT_meas : MeasurableSet T :=
    measurableSet_eq_fun (κ₀.measurable_coe (hD_meas.preimage hΦ_meas)) hg_mono.measurable
  have hS_null : (μ.map (fun ω ↦ φ i (X ω i))) (I ∩ ψ ⁻¹' T)ᶜ = 0 := by
    rw [hmap_i, Measure.map_apply (hφ_meas i) (hI_meas.inter (hT_meas.preimage hψ_meas)).compl,
      show (φ i) ⁻¹' (I ∩ ψ ⁻¹' T)ᶜ = Tᶜ by ext u; simp [T, hI_mem u, hψ_inv u]]
    exact ae_iff.1 hg_ae
  refine exists_monotone_condDistrib_of_condKernel_set hY i κ hκ_eq hS_null
    fun _ hy₁ _ hy₂ hy ↦ ?_
  dsimp only
  rw [Kernel.map_apply' _ hΦ_meas _ hD_meas, Kernel.comap_apply _ hψ_meas,
    Kernel.map_apply' _ hΦ_meas _ hD_meas, Kernel.comap_apply _ hψ_meas, hy₁.2, hy₂.2]
  exact hg_mono (hψ_mono hy₁.1 hy₂.1 hy)

/-- Mutually independent real-valued random variables are PRDS. -/
theorem iIndepFun.isPRDS {ι : Type*} [Countable ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → ℝ} (hX_indep : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i)) :
    IsPRDS (fun ω i ↦ X i ω) μ := by
  classical
  have hX : AEMeasurable (fun ω i ↦ X i ω) μ := (measurable_pi_iff.mpr hX_meas).aemeasurable
  have hupd_meas (i : ι) : Measurable (fun p : ℝ × (ι → ℝ) ↦ Function.update p.2 i p.1) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases h : j = i
      · subst h; simpa using measurable_fst
      · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd
  let Y : ι → Ω → ι → ℝ := fun i ω j ↦ if j = i then 0 else X j ω
  have hY_meas (i : ι) : Measurable (Y i) :=
    measurable_pi_iff.mpr fun j ↦ by by_cases h : j = i <;> simp [Y, h, hX_meas]
  let κ : ι → Kernel ℝ (ι → ℝ) := fun i ↦
    (Kernel.id ×ₖ Kernel.const ℝ (μ.map (Y i))).map fun p ↦ Function.update p.2 i p.1
  refine isPRDS_of_condKernel hX κ (fun i ↦ ?_) (fun _ ↦ Set.univ) (fun _ ↦ by simp)
    (fun i D hD_up hD_meas u _ v _ huv ↦ ?_)
  · have hind : (fun ω ↦ X i ω) ⟂ᵢ[μ] Y i := by
      have hset := hX_indep.indepFun_set {i} {j : ι | j ≠ i} (by simp) hX_meas
      have hR : Measurable (fun (f : ({j : ι | j ≠ i} : Set ι) → ℝ) j ↦
          if h : j = i then (0 : ℝ) else f ⟨j, h⟩) := measurable_pi_iff.mpr fun j ↦ by
        by_cases h : j = i
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact measurable_pi_apply (⟨j, h⟩ : {j : ι | j ≠ i})
      simpa [Y, Function.comp_def] using
        hset.comp (measurable_pi_apply (⟨i, Set.mem_singleton i⟩ : ({i} : Set ι))) hR
    have hprod_eq : μ.map (fun ω ↦ (X i ω, fun j ↦ X j ω)) =
        ((μ.map (fun ω ↦ X i ω)).prod (μ.map (Y i))).map
          (fun p : ℝ × (ι → ℝ) ↦ (p.1, Function.update p.2 i p.1)) := by
      rw [← hind.map_prod_eq_prod_map_map (hX_meas i).aemeasurable (hY_meas i).aemeasurable,
        Measure.map_map (measurable_fst.prodMk (hupd_meas i)) ((hX_meas i).prodMk (hY_meas i))]
      congr 1; ext ω j <;> [rfl; (by_cases h : j = i <;> simp [Y, h])]
    rw [hprod_eq, compProd_map_const_kernel_of_prod _ _ (hupd_meas i)]
  · dsimp only [κ]; rw [map_prod_const_kernel_apply _ (hupd_meas i) hD_meas u,
      map_prod_const_kernel_apply _ (hupd_meas i) hD_meas v]
    refine measure_mono fun y hy ↦ hD_up (fun j ↦ ?_) hy
    by_cases h : j = i <;> simp [h, huv]

/-- A finite product measure of probability measures on `ℝ` satisfies
`ProbabilityTheory.IsPRDS`. -/
theorem isPRDS_id_pi {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] : IsPRDS (id : (ι → ℝ) → ι → ℝ) (Measure.pi ν) :=
  (iIndepFun_pi (X := fun (_ : ι) ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id.aemeasurable).isPRDS
    fun i ↦ measurable_pi_apply i

private lemma measure_eq_zero_of_forall_mem_inter_Ici {ν : Measure ℝ} (S : Set ℝ)
    (hS : ∀ u ∈ S, ν (S ∩ Set.Ici u) = 0) : ν S = 0 := by
  refine measure_mono_null (t := ⋃ n : ℕ, S ∩ Set.Ici (-(n : ℝ))) (fun x hx ↦ ?_)
    (measure_iUnion_null fun n ↦ ?_)
  · obtain ⟨n, hn⟩ := exists_nat_ge (-x); exact Set.mem_iUnion.2 ⟨n, hx, neg_le.mp hn⟩
  · let Sn : Set ℝ := S ∩ Set.Ici (-(n : ℝ))
    by_cases hne : Sn.Nonempty
    · have hbdd : BddBelow Sn := ⟨-(n : ℝ), fun _ hx ↦ hx.2⟩
      let a : ℝ := sInf Sn
      by_cases ha : a ∈ Sn
      · exact measure_mono_null (fun _ hx ↦ Set.mem_inter hx.1 (csInf_le hbdd hx)) (hS a ha.1)
      · choose u huSn hu_lt using fun k : ℕ ↦ exists_lt_of_csInf_lt hne
          (lt_add_of_pos_right a (by positivity : 0 < 1 / ((k : ℝ) + 1)))
        refine measure_mono_null (fun x (hx : x ∈ Sn) ↦ ?_)
          (measure_iUnion_null fun k ↦ hS (u k) (huSn k).1)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (lt_of_le_of_ne (csInf_le hbdd hx)
          fun heq ↦ by dsimp only [a] at ha; exact ha (heq ▸ hx)))
        exact Set.mem_iUnion.2 ⟨k, Set.mem_inter hx.1 ((hu_lt k).le.trans (by linarith))⟩
    · change ν Sn = 0; rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]

private lemma exists_monotone_ae_eq_of_ae_prod_mono {ν : Measure ℝ} [IsFiniteMeasure ν]
    {F : ℝ → ℝ≥0∞} (hF_meas : Measurable F)
    (hF_ae : ∀ᵐ p ∂(ν.prod ν), p.1 ≤ p.2 → F p.1 ≤ F p.2) :
    ∃ g : ℝ → ℝ≥0∞, Monotone g ∧ F =ᵐ[ν] g := by
  let A : ℚ → Set ℝ := fun q ↦ {u : ℝ | ENNReal.ofReal (q : ℝ) < F u}
  let B : ℚ → Set ℝ := fun q ↦ {u : ℝ | F u ≤ ENNReal.ofReal (q : ℝ)}
  let I : ℚ → Set ℝ := fun q ↦ {u : ℝ | ν (B q ∩ Set.Ici u) = 0}
  have h_ae_iff (q : ℚ) : ∀ᵐ u ∂ν, u ∈ I q ↔ ENNReal.ofReal (q : ℝ) < F u := by
    let Sq : Set (ℝ × ℝ) := (A q ×ˢ B q) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
    have hSq_meas : MeasurableSet Sq := ((hF_meas measurableSet_Ioi).prod
      (hF_meas measurableSet_Iic)).inter (measurableSet_le measurable_fst measurable_snd)
    have hSq_null : (ν.prod ν) Sq = 0 := measure_mono_null
      (fun _ hp ↦ not_imp.2 ⟨hp.2, not_le.2 (hp.1.2.trans_lt hp.1.1)⟩) (ae_iff.1 hF_ae)
    have hAI : ∀ᵐ u ∂ν, u ∈ A q → u ∈ I q := by
      have h0 : ∫⁻ u, ν (Prod.mk u ⁻¹' Sq) ∂ν = 0 := by
        rw [← Measure.prod_apply hSq_meas, hSq_null]
      filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_left hSq_meas)).1 h0] with
        u hu huA using measure_mono_null
          (fun v (hv : v ∈ B q ∩ Set.Ici u) ↦ show (u, v) ∈ Sq from ⟨⟨huA, hv.1⟩, hv.2⟩) hu
    have hIA_ae : ∀ᵐ u ∂ν, u ∈ I q → u ∈ A q := ae_iff.2 (measure_mono_null
      (fun u (hu : ¬ (u ∈ I q → u ∈ A q)) ↦ by
        push Not at hu; simp only [A, Set.mem_ofPred_eq, not_lt] at hu; exact ⟨hu.1, hu.2⟩)
      (measure_eq_zero_of_forall_mem_inter_Ici (I q ∩ B q) fun _ hu ↦
        measure_mono_null (Set.inter_subset_inter_left _ Set.inter_subset_right) hu.1))
    filter_upwards [hAI, hIA_ae] with u h1 h2 using ⟨h2, h1⟩
  refine ⟨fun u ↦ ⨆ q ∈ {q : ℚ | u ∈ I q}, ENNReal.ofReal (q : ℝ), fun _ _ huv ↦
    iSup₂_le fun q hq ↦ le_iSup₂_of_le q (measure_mono_null
      (Set.inter_subset_inter_right _ (Set.Ici_subset_Ici.2 huv)) hq) le_rfl, ?_⟩
  filter_upwards [ae_all_iff.2 h_ae_iff] with u hu
  refine (le_antisymm (iSup₂_le fun q hq ↦ ((hu q).1 hq).le)
    (le_of_forall_lt fun _ hy ↦ ?_)).symm
  obtain ⟨q, _, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hy
  exact hq1.trans_le (le_iSup₂_of_le q ((hu q).2 hq2) le_rfl)

/-- Extending a PRDS family `Y` on index set `J` by an independent family `Z` preserves `IsPRDSOn`
on the `Y`-coordinates `Sum.inl '' J`. -/
theorem IsPRDSOn.sumElim_indep {ι₀ ι₁ : Type*} [Countable ι₀] [Countable ι₁]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ι₀ → ℝ} {Z : Ω → ι₁ → ℝ}
    (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ) (hYZ : Y ⟂ᵢ[μ] Z)
    {J : Set ι₀} (hPRDS : IsPRDSOn Y J μ) :
    IsPRDSOn (fun ω ↦ Sum.elim (Y ω) (Z ω)) (Sum.inl '' J) μ := by
  let eSum : (ι₀ → ℝ) × (ι₁ → ℝ) → (ι₀ ⊕ ι₁ → ℝ) := fun p ↦ Sum.elim p.1 p.2
  have heSum_meas : Measurable eSum := measurable_pi_iff.mpr fun
    | .inl i => (measurable_pi_apply i).comp measurable_fst
    | .inr j => (measurable_pi_apply j).comp measurable_snd
  have hX : AEMeasurable (fun ω ↦ Sum.elim (Y ω) (Z ω)) μ :=
    heSum_meas.comp_aemeasurable (hY.prodMk hZ)
  rintro s ⟨i, hi, rfl⟩ D hD_up hD_meas
  let κY : Kernel ℝ (ι₀ → ℝ) := condDistrib Y (fun ω ↦ Y ω i) μ
  let ρ : Measure (ι₁ → ℝ) := μ.map Z
  let κ : Kernel ℝ (ι₀ ⊕ ι₁ → ℝ) := (κY ×ₖ Kernel.const ℝ ρ).map eSum
  have hYi : AEMeasurable (fun ω ↦ Y ω i) μ := (measurable_pi_apply i).comp_aemeasurable hY
  have hκ_eq : μ.map (fun ω ↦ (Y ω i, Sum.elim (Y ω) (Z ω))) = μ.map (fun ω ↦ Y ω i) ⊗ₘ κ := by
    let gMap : (ℝ × (ι₀ → ℝ)) × (ι₁ → ℝ) → ℝ × (ι₀ ⊕ ι₁ → ℝ) := fun q ↦ (q.1.1, eSum (q.1.2, q.2))
    have hgMap_meas : Measurable gMap := (measurable_fst.comp measurable_fst).prodMk
      (heSum_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hcomp_eq : μ.map (fun ω ↦ (Y ω i, Sum.elim (Y ω) (Z ω))) =
        (((μ.map fun ω ↦ Y ω i) ⊗ₘ κY).prod ρ).map gMap := by
      have hind := hYZ.comp ((measurable_pi_apply i).prodMk measurable_id) measurable_id
      rw [compProd_map_condDistrib hYi hY, ← hind.map_prod_eq_prod_map_map (hYi.prodMk hY) hZ,
        AEMeasurable.map_map_of_aemeasurable hgMap_meas.aemeasurable ((hYi.prodMk hY).prodMk hZ)]
      rfl
    rw [hcomp_eq]; refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hgMap_meas hA, Measure.prod_apply (hA.preimage hgMap_meas),
      Measure.lintegral_compProd (measurable_measure_prodMk_left (hA.preimage hgMap_meas)),
      Measure.compProd_apply hA]
    refine lintegral_congr fun u ↦ ?_
    rw [Kernel.map_apply' _ heSum_meas _ (measurable_prodMk_left hA), Kernel.prod_apply,
      Kernel.const_apply, Measure.prod_apply ((measurable_prodMk_left hA).preimage heSum_meas)]
    rfl
  let f : ℝ → (ι₁ → ℝ) → ℝ≥0∞ := fun u z ↦ κY u {y : ι₀ → ℝ | Sum.elim y z ∈ D}
  have hf_meas : Measurable (Function.uncurry f) := by
    let κ' : Kernel (ℝ × (ι₁ → ℝ)) (ι₀ → ℝ) := κY.comap Prod.fst measurable_fst
    have heq : Function.uncurry f = fun p : ℝ × (ι₁ → ℝ) ↦
        ∫⁻ y, D.indicator (fun _ ↦ 1) (eSum (y, p.2)) ∂(κ' p) := by
      ext ⟨u, z⟩; simp only [Function.uncurry_apply_pair, f, κ', Kernel.comap_apply]
      have hsub : MeasurableSet {y : ι₀ → ℝ | Sum.elim y z ∈ D} :=
        hD_meas.preimage (heSum_meas.comp (measurable_id.prodMk measurable_const))
      rw [← lintegral_indicator_one hsub]
      exact lintegral_congr fun y ↦ by by_cases hy : Sum.elim y z ∈ D <;> simp [eSum, hy]
    rw [heq]
    exact Measurable.lintegral_kernel_prod_right' (measurable_one.indicator (hD_meas.preimage
      (heSum_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))
  let ν : Measure ℝ := μ.map fun ω ↦ Y ω i
  let E : Set ((ℝ × ℝ) × (ι₁ → ℝ)) := {q | q.1.1 ≤ q.1.2 ∧ f q.1.2 q.2 < f q.1.1 q.2}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)).inter (measurableSet_lt
        (hf_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        (hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hE_null : ((ν.prod ν).prod ρ) E = 0 := by
    rw [Measure.prod_apply_symm hE_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z ↦ ?_)
    have hDz_up : IsUpperSet {y : ι₀ → ℝ | Sum.elim y z ∈ D} := fun _ _ hy h1 ↦
      hD_up (fun t ↦ by cases t with | inl k => exact hy k | inr _ => exact le_rfl) h1
    obtain ⟨gz, hgz_mono, hgz_ae⟩ := hPRDS i hi _ hDz_up
      (hD_meas.preimage (heSum_meas.comp (measurable_id.prodMk measurable_const)))
    have hfz : ∀ᵐ p ∂(ν.prod ν), p.1 ≤ p.2 → f p.1 z ≤ f p.2 z := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgz_ae,
        Measure.quasiMeasurePreserving_snd.ae hgz_ae] with p hp1 hp2 hp_le
      dsimp only [f]; rw [hp1, hp2]; exact hgz_mono hp_le
    exact measure_mono_null (fun _ hp ↦ not_imp.2 ⟨hp.1, not_le.2 hp.2⟩) (ae_iff.1 hfz)
  have hF_ae : ∀ᵐ p ∂(ν.prod ν), p.1 ≤ p.2 → κ p.1 D ≤ κ p.2 D := by
    have h0 : ∫⁻ p, ρ (Prod.mk p ⁻¹' E) ∂(ν.prod ν) = 0 := by
      rw [← Measure.prod_apply hE_meas, hE_null]
    filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_left hE_meas)).1 h0] with
      p hp hle
    rw [Kernel.map_apply' _ heSum_meas _ hD_meas, Kernel.map_apply' _ heSum_meas _ hD_meas,
      Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply,
      Measure.prod_apply_symm (hD_meas.preimage heSum_meas),
      Measure.prod_apply_symm (hD_meas.preimage heSum_meas)]
    exact lintegral_mono_ae (ae_iff.2 (measure_mono_null
      (fun z (hz : z ∈ {z | ¬ f p.1 z ≤ f p.2 z}) ↦
        show p.1 ≤ p.2 ∧ f p.2 z < f p.1 z from ⟨hle, not_le.1 hz⟩) hp))
  obtain ⟨g, hg_mono, hg_ae⟩ :=
    exists_monotone_ae_eq_of_ae_prod_mono (κ.measurable_coe hD_meas) hF_ae
  refine ⟨g, hg_mono, ?_⟩
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hYi hX hκ_eq, hg_ae] with u hu1 hu2
  change condDistrib (fun ω ↦ Sum.elim (Y ω) (Z ω)) (fun ω ↦ Y ω i) μ u D = g u
  rw [hu1, hu2]

/-- Extending a full-index PRDS family `Y` by an independent family `Z` preserves `IsPRDSOn`
on `Set.range Sum.inl`. -/
theorem IsPRDS.sumElim_indep {ι₀ ι₁ : Type*} [Countable ι₀] [Countable ι₁]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ι₀ → ℝ} {Z : Ω → ι₁ → ℝ}
    (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ) (hYZ : Y ⟂ᵢ[μ] Z)
    (hPRDS : IsPRDS Y μ) : IsPRDSOn (fun ω ↦ Sum.elim (Y ω) (Z ω)) (Set.range Sum.inl) μ := by
  simpa [Set.image_univ] using IsPRDSOn.sumElim_indep hY hZ hYZ hPRDS

/-- Extending an `m`-dimensional PRDS vector `Y` by an independent scalar `Z` via `Fin.snoc`
preserves `IsPRDSOn` on `Set.range Fin.castSucc`. -/
theorem IsPRDS.snoc_indep {m : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → Fin m → ℝ} {Z : Ω → ℝ}
    (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ) (hYZ : Y ⟂ᵢ[μ] Z)
    (hPRDS : IsPRDS Y μ) :
    IsPRDSOn (fun ω ↦ Fin.snoc (Y ω) (Z ω)) (Set.range Fin.castSucc) μ := by
  let e : Fin m ⊕ Unit ≃ Fin (m + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last m)
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := fun s ↦ by cases s <;> simp
      right_inv := fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j }
  have hZ_unit : AEMeasurable (fun ω (_ : Unit) ↦ Z ω) μ :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_id).comp_aemeasurable hZ
  have hsum := hPRDS.sumElim_indep hY hZ_unit
    (hYZ.comp measurable_id (measurable_pi_iff.mpr fun _ ↦ measurable_id))
  have heProd_meas : Measurable (fun p : (Fin m → ℝ) × (Unit → ℝ) ↦ Sum.elim p.1 p.2) :=
    measurable_pi_iff.mpr fun
      | .inl i => (measurable_pi_apply i).comp measurable_fst
      | .inr u => (measurable_pi_apply u).comp measurable_snd
  have htrans := hsum.comp_equiv e.symm (heProd_meas.comp_aemeasurable (hY.prodMk hZ_unit))
  change IsPRDSOn (fun ω (j : Fin (m + 1)) ↦ Sum.elim (Y ω) (fun _ : Unit ↦ Z ω) (e.symm j))
    (e.symm ⁻¹' Set.range Sum.inl) μ at htrans
  have heq : (fun ω (j : Fin (m + 1)) ↦ Sum.elim (Y ω) (fun _ : Unit ↦ Z ω) (e.symm j)) =
      fun ω ↦ Fin.snoc (Y ω) (Z ω) := by
    ext ω j; refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [e]
  have hset : e.symm ⁻¹' Set.range Sum.inl = Set.range Fin.castSucc := by
    ext j; rw [Set.mem_preimage, Set.mem_range, Set.mem_range]
    refine Fin.lastCases (by simp only [e, Equiv.coe_fn_symm_mk, Fin.lastCases_last, reduceCtorEq,
      exists_false, false_iff, not_exists]; exact fun k hk ↦ (Fin.castSucc_lt_last k).ne hk)
      (fun _ ↦ by simp [e]) j
  rwa [heq, hset] at htrans

/-- If the first `m` coordinates of `X : Ω → Fin (m + 1) → ℝ` are `IsPRDS` and independent of
`X · (Fin.last m)`, then `X` is `IsPRDSOn` on `Set.range Fin.castSucc`. -/
theorem isPRDSOn_range_castSucc_of_indep {m : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Fin (m + 1) → ℝ} (hX : AEMeasurable X μ)
    (h_ind : (fun ω (i : Fin m) ↦ X ω i.castSucc) ⟂ᵢ[μ] (fun ω ↦ X ω (Fin.last m)))
    (hPRDS : IsPRDS (fun ω (i : Fin m) ↦ X ω i.castSucc) μ) :
    IsPRDSOn X (Set.range Fin.castSucc) μ := by
  have hsnoc := hPRDS.snoc_indep ((measurable_pi_iff.mpr fun (i : Fin m) ↦
    measurable_pi_apply i.castSucc).comp_aemeasurable hX)
    ((measurable_pi_apply (Fin.last m)).comp_aemeasurable hX) h_ind
  dsimp only [Function.comp_def] at hsnoc
  have heq : (fun ω ↦ Fin.snoc (fun i : Fin m ↦ X ω i.castSucc) (X ω (Fin.last m))) = X := by
    ext ω j; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
  rwa [heq] at hsnoc

end Structural

/-! ### Two-Component Stochastically Ordered Mixtures -/

section TwoComponentMixture

/-- Two-component product mixture `(1 - p) ν₀^{⊗ ι} + p ν₁^{⊗ ι}` on `ι → ℝ`. -/
def twoComponentMixture (ν₀ ν₁ : Measure ℝ) (p : ℝ) (ι : Type*) [Fintype ι] :
    Measure (ι → ℝ) :=
  (ENNReal.ofReal (1 - p)) • Measure.pi (fun _ : ι ↦ ν₀) +
    (ENNReal.ofReal p) • Measure.pi (fun _ : ι ↦ ν₁)

/-- Definitional formula for `ProbabilityTheory.twoComponentMixture`. -/
theorem twoComponentMixture_def (ν₀ ν₁ : Measure ℝ) (p : ℝ) (ι : Type*) [Fintype ι] :
    twoComponentMixture ν₀ ν₁ p ι =
      (ENNReal.ofReal (1 - p)) • Measure.pi (fun _ : ι ↦ ν₀) +
        (ENNReal.ofReal p) • Measure.pi (fun _ : ι ↦ ν₁) := by simp only [twoComponentMixture]

/-- Measure of a set under `ProbabilityTheory.twoComponentMixture`. -/
@[simp, grind =]
theorem twoComponentMixture_apply (ν₀ ν₁ : Measure ℝ) (p : ℝ) (ι : Type*) [Fintype ι]
    (s : Set (ι → ℝ)) :
    twoComponentMixture ν₀ ν₁ p ι s =
      ENNReal.ofReal (1 - p) * (Measure.pi fun _ : ι ↦ ν₀) s +
        ENNReal.ofReal p * (Measure.pi fun _ : ι ↦ ν₁) s := by simp [twoComponentMixture]

/-- A two-component product mixture of finite measures over a finite index type is finite. -/
instance instIsFiniteMeasureTwoComponentMixture {ι : Type*} [Fintype ι] (ν₀ ν₁ : Measure ℝ)
    [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] (p : ℝ) :
    IsFiniteMeasure (twoComponentMixture ν₀ ν₁ p ι) :=
  ⟨by rw [twoComponentMixture_apply]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩

/-- A two-component product mixture of probability measures with weight `p ∈ [0, 1]` is a
probability measure. -/
theorem isProbabilityMeasure_twoComponentMixture {ι : Type*} [Fintype ι]
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoComponentMixture ν₀ ν₁ p ι) :=
  ⟨by rw [twoComponentMixture_apply, measure_univ, measure_univ, mul_one, mul_one,
        ← ENNReal.ofReal_add (sub_nonneg.2 hp1) hp0]; simp⟩

private lemma measurable_piSplitAt_symm {ι : Type*} [DecidableEq ι] (i : ι) :
    Measurable (Equiv.piSplitAt i (fun _ : ι ↦ ℝ)).symm :=
  measurable_pi_iff.mpr fun j ↦ by
    by_cases h : j = i
    · subst h; simpa [Equiv.piSplitAt_symm_apply] using measurable_fst
    · simp only [Equiv.piSplitAt_symm_apply, h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, h⟩ : {k : ι // k ≠ i})).comp measurable_snd

private def splitKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (ν : Measure ℝ) :
    Kernel ℝ (ι → ℝ) :=
  (Kernel.id ×ₖ Kernel.const ℝ (Measure.pi fun _ : {j : ι // j ≠ i} ↦ ν)).map
    (Equiv.piSplitAt i (fun _ : ι ↦ ℝ)).symm

private lemma splitKernel_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (u : ℝ) : splitKernel i ν u Set.univ = 1 := by
  rw [splitKernel, Kernel.map_apply' _ (measurable_piSplitAt_symm i) _ MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private instance splitKernel_markov {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsMarkovKernel (splitKernel i ν) :=
  ⟨fun u ↦ ⟨splitKernel_univ i ν u⟩⟩

private lemma pi_map_eval_prod_self {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : ι ↦ ν).map (fun x : ι → ℝ ↦ (x i, x)) = ν ⊗ₘ splitKernel i ν := by
  let split := Equiv.piSplitAt i (fun _ : ι ↦ ℝ)
  have hsplit : Measurable split :=
    (measurable_pi_apply i).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  have hsymm := measurable_piSplitAt_symm i
  have hcomp : (fun p : ℝ × ({j : ι // j ≠ i} → ℝ) ↦ (p.1, split.symm p)) ∘ split =
      fun x : ι → ℝ ↦ (x i, x) := by
    ext x j <;> [rfl; exact congrFun (split.symm_apply_apply x) j]
  rw [← hcomp, ← Measure.map_map (measurable_fst.prodMk hsymm) hsplit,
    (TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ ν) i).map_eq]
  exact compProd_map_const_kernel_of_prod ν _ hsymm

private lemma splitKernel_mono {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {D : Set (ι → ℝ)}
    (hD_up : IsUpperSet D) (hD_meas : MeasurableSet D) :
    Monotone (fun u ↦ splitKernel i ν u D) := fun u v huv ↦ by
  dsimp only
  rw [splitKernel, map_prod_const_kernel_apply _ (measurable_piSplitAt_symm i) hD_meas u,
    map_prod_const_kernel_apply _ (measurable_piSplitAt_symm i) hD_meas v]
  refine measure_mono fun y hy ↦ hD_up (fun j ↦ ?_) hy
  by_cases h : j = i
  · subst h; simpa [Equiv.piSplitAt_symm_apply] using huv
  · simp [Equiv.piSplitAt_symm_apply, h]

private lemma splitKernel_le_of_coupling {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {γ : Measure (ℝ × ℝ)} (hγ_fst : γ.fst = ν₀) (hγ_snd : γ.snd = ν₁)
    (hγ_le : ∀ᵐ z ∂γ, z.1 ≤ z.2) {D : Set (ι → ℝ)}
    (hD_up : IsUpperSet D) (hD_meas : MeasurableSet D) (t : ℝ) :
    splitKernel i ν₀ t D ≤ splitKernel i ν₁ t D := by
  let J := {j : ι // j ≠ i}
  let split := Equiv.piSplitAt i (fun _ : ι ↦ ℝ)
  have hsymm := measurable_piSplitAt_symm i
  have hγ_prob : IsProbabilityMeasure γ := ⟨by
    have hfst : (γ.map Prod.fst) Set.univ = 1 := by rw [← Measure.fst, hγ_fst, measure_univ]
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at hfst⟩
  let μγ : Measure (J → ℝ × ℝ) := Measure.pi fun _ : J ↦ γ
  have hmap_side (f : ℝ × ℝ → ℝ) (hm : Measurable f) {ν : Measure ℝ} (hν : γ.map f = ν) :
      μγ.map (fun z j ↦ f (z j)) = Measure.pi fun _ : J ↦ ν := by
    simpa [μγ, hν] using Measure.pi_map_pi (μ := fun _ : J ↦ γ) (f := fun _ ↦ f)
      fun _ ↦ hm.aemeasurable
  have hm₀ : Measurable (fun (z : J → ℝ × ℝ) j ↦ (z j).1) :=
    measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  have hm₁ : Measurable (fun (z : J → ℝ × ℝ) j ↦ (z j).2) :=
    measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  have hSet_meas : MeasurableSet {y : J → ℝ | split.symm (t, y) ∈ D} :=
    hD_meas.preimage (hsymm.comp (measurable_const.prodMk measurable_id))
  have hae : ∀ᵐ z ∂μγ, ∀ j : J, (z j).1 ≤ (z j).2 := ae_all_iff.2 fun j ↦
    (measurePreserving_eval (fun _ : J ↦ γ) j).quasiMeasurePreserving.ae hγ_le
  rw [splitKernel, map_prod_const_kernel_apply _ hsymm hD_meas t,
    splitKernel, map_prod_const_kernel_apply _ hsymm hD_meas t,
    ← hmap_side Prod.fst measurable_fst hγ_fst, ← hmap_side Prod.snd measurable_snd hγ_snd,
    Measure.map_apply hm₀ hSet_meas, Measure.map_apply hm₁ hSet_meas]
  refine measure_mono_ae (hae.mono fun z hz h0 ↦ hD_up (fun j ↦ ?_) h0)
  by_cases h : j = i
  · subst h; simp [split, Equiv.piSplitAt_symm_apply]
  · simpa [split, Equiv.piSplitAt_symm_apply, h] using hz ⟨j, h⟩

/-- Two-component stochastically ordered latent-mixture PRDS theorem under an explicit monotone
coupling `γ` of the component laws `ν₀` and `ν₁`. -/
theorem isPRDS_id_twoComponentMixture_of_coupling {ι : Type*} [Fintype ι]
    {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {f₀ f₁ : ℝ → ℝ} (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nonneg : ∀ u, 0 ≤ f₀ u) (hf₁_nonneg : ∀ u, 0 ≤ f₁ u)
    (hν₀ : ν₀ = volume.withDensity fun u ↦ ENNReal.ofReal (f₀ u))
    (hν₁ : ν₁ = volume.withDensity fun u ↦ ENNReal.ofReal (f₁ u))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {γ : Measure (ℝ × ℝ)} (hγ_fst : γ.fst = ν₀) (hγ_snd : γ.snd = ν₁)
    (hγ_le : ∀ᵐ z ∂γ, z.1 ≤ z.2)
    {S : Set ℝ} (hS_null : volume {u ∈ Sᶜ | 0 < (1 - p) * f₀ u + p * f₁ u} = 0)
    (hw_mono : MonotoneOn (fun u ↦ p * f₁ u / ((1 - p) * f₀ u + p * f₁ u)) S) :
    IsPRDS (id : (ι → ℝ) → ι → ℝ) (twoComponentMixture ν₀ ν₁ p ι) := by
  classical
  let fMix : ℝ → ℝ := fun u ↦ (1 - p) * f₀ u + p * f₁ u
  have hfMix_meas : Measurable fMix :=
    (measurable_const.mul hf₀_meas).add (measurable_const.mul hf₁_meas)
  have hfMix_nn (u : ℝ) : 0 ≤ fMix u :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hp1) (hf₀_nonneg u)) (mul_nonneg hp0 (hf₁_nonneg u))
  let w : ℝ → ℝ := fun u ↦ p * f₁ u / fMix u
  have hw_meas : Measurable w := (measurable_const.mul hf₁_meas).div hfMix_meas
  have hw_nn (u : ℝ) : 0 ≤ w u := div_nonneg (mul_nonneg hp0 (hf₁_nonneg u)) (hfMix_nn u)
  have hw_le1 (u : ℝ) : w u ≤ 1 := if h : fMix u = 0 then by simp [w, h] else
    (div_le_one (lt_of_le_of_ne (hfMix_nn u) (Ne.symm h))).2
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 hp1) (hf₀_nonneg u)))
  have hzero (u : ℝ) (h : fMix u = 0) : (1 - p) * f₀ u = 0 ∧ p * f₁ u = 0 := by
    have h0 := mul_nonneg (sub_nonneg.2 hp1) (hf₀_nonneg u)
    have h1 := mul_nonneg hp0 (hf₁_nonneg u); exact ⟨by linarith, by linarith⟩
  have hw_eq₁ (u : ℝ) : ENNReal.ofReal (w u) * ENNReal.ofReal (fMix u) =
      ENNReal.ofReal p * ENNReal.ofReal (f₁ u) := by
    rw [← ENNReal.ofReal_mul (hw_nn u), ← ENNReal.ofReal_mul hp0]; congr 1
    by_cases h : fMix u = 0
    · simp [w, h, (hzero u h).2]
    · exact div_mul_cancel₀ _ h
  have hw_eq₀ (u : ℝ) : ENNReal.ofReal (1 - w u) * ENNReal.ofReal (fMix u) =
      ENNReal.ofReal (1 - p) * ENNReal.ofReal (f₀ u) := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.2 (hw_le1 u)), ← ENNReal.ofReal_mul (sub_nonneg.2 hp1)]
    congr 1; by_cases h : fMix u = 0
    · simp [w, h, (hzero u h).1]
    · rw [sub_mul, one_mul, div_mul_cancel₀ _ h]; dsimp only [fMix]; ring
  have hmarg_i (i : ι) : (twoComponentMixture ν₀ ν₁ p ι).map (fun x : ι → ℝ ↦ x i) =
      volume.withDensity fun u ↦ ENNReal.ofReal (fMix u) := by
    have hmarg_eq : (ENNReal.ofReal (1 - p)) • ν₀ + (ENNReal.ofReal p) • ν₁ =
        volume.withDensity fun u ↦ ENNReal.ofReal (fMix u) := by
      rw [hν₀, hν₁, ← withDensity_smul _ hf₀_meas.ennreal_ofReal,
        ← withDensity_smul _ hf₁_meas.ennreal_ofReal,
        ← withDensity_add_left (hf₀_meas.ennreal_ofReal.const_smul _)]
      congr 1; ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fMix]
      rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hp1) (hf₀_nonneg u))
        (mul_nonneg hp0 (hf₁_nonneg u)), ENNReal.ofReal_mul (sub_nonneg.2 hp1),
        ENNReal.ofReal_mul hp0]
    rw [← hmarg_eq, twoComponentMixture, Measure.map_add _ _ (measurable_pi_apply i),
      Measure.map_smul _ (measurable_pi_apply i).aemeasurable,
      Measure.map_smul _ (measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : ι ↦ ν₀) i).map_eq,
      (measurePreserving_eval (fun _ : ι ↦ ν₁) i).map_eq]
  let κ : ι → Kernel ℝ (ι → ℝ) := fun i ↦ Kernel.mk
    (fun u ↦ (ENNReal.ofReal (1 - w u)) • splitKernel i ν₀ u +
      (ENNReal.ofReal (w u)) • splitKernel i ν₁ u)
    (Measure.measurable_of_measurable_coe _ fun A hA ↦
      (((measurable_const.sub hw_meas).ennreal_ofReal).mul
        ((splitKernel i ν₀).measurable_coe hA)).add
        ((hw_meas.ennreal_ofReal).mul ((splitKernel i ν₁).measurable_coe hA)))
  have hκ_markov (i : ι) : IsMarkovKernel (κ i) := ⟨fun u ↦ ⟨by
    change ENNReal.ofReal (1 - w u) * splitKernel i ν₀ u Set.univ +
      ENNReal.ofReal (w u) * splitKernel i ν₁ u Set.univ = 1
    rw [splitKernel_univ, splitKernel_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.2 (hw_le1 u)) (hw_nn u)]; simp⟩⟩
  refine isPRDS_of_condKernel measurable_id.aemeasurable κ ?_ (fun _ ↦ S) ?_ ?_
  · intro i
    have := hκ_markov i
    have hpair_meas : Measurable (fun x : ι → ℝ ↦ (x i, x)) :=
      (measurable_pi_apply i).prodMk measurable_id
    change (twoComponentMixture ν₀ ν₁ p ι).map (fun x : ι → ℝ ↦ (x i, x)) =
      ((twoComponentMixture ν₀ ν₁ p ι).map fun x : ι → ℝ ↦ x i) ⊗ₘ κ i
    rw [hmarg_i i, twoComponentMixture, Measure.map_add _ _ hpair_meas,
      Measure.map_smul _ hpair_meas.aemeasurable, Measure.map_smul _ hpair_meas.aemeasurable,
      pi_map_eval_prod_self i ν₀, pi_map_eval_prod_self i ν₁]
    refine Measure.ext fun A hA ↦ ?_
    have hI (ν : Measure ℝ) [IsProbabilityMeasure ν] (f : ℝ → ℝ) (hm : Measurable f)
        (hν : ν = volume.withDensity fun u ↦ ENNReal.ofReal (f u)) :
        ∫⁻ u, (splitKernel i ν u) (Prod.mk u ⁻¹' A) ∂ν = ∫⁻ u,
          ((fun x ↦ ENNReal.ofReal (f x)) * fun a ↦ (splitKernel i ν a) (Prod.mk a ⁻¹' A))
          u ∂volume := by
      nth_rw 1 [hν]; exact lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal
        ((splitKernel i ν).measurable_kernel_prodMk_left hA)
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, Measure.compProd_apply hA,
      Measure.compProd_apply hA, Measure.compProd_apply hA, hI ν₀ f₀ hf₀_meas hν₀,
      hI ν₁ f₁ hf₁_meas hν₁, lintegral_withDensity_eq_lintegral_mul _ hfMix_meas.ennreal_ofReal
        ((κ i).measurable_kernel_prodMk_left hA),
      ← lintegral_const_mul _ (hf₀_meas.ennreal_ofReal.mul
        ((splitKernel i ν₀).measurable_kernel_prodMk_left hA)),
      ← lintegral_const_mul _ (hf₁_meas.ennreal_ofReal.mul
        ((splitKernel i ν₁).measurable_kernel_prodMk_left hA)),
      ← lintegral_add_left ((hf₀_meas.ennreal_ofReal.mul
        ((splitKernel i ν₀).measurable_kernel_prodMk_left hA)).const_mul _)]
    refine lintegral_congr fun u ↦ ?_
    change ENNReal.ofReal (1 - p) * (ENNReal.ofReal (f₀ u) * splitKernel i ν₀ u _) +
        ENNReal.ofReal p * (ENNReal.ofReal (f₁ u) * splitKernel i ν₁ u _) =
      ENNReal.ofReal (fMix u) * (ENNReal.ofReal (1 - w u) * splitKernel i ν₀ u _ +
        ENNReal.ofReal (w u) * splitKernel i ν₁ u _)
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_comm (ENNReal.ofReal (fMix u)) (ENNReal.ofReal (1 - w u)),
      mul_comm (ENNReal.ofReal (fMix u)) (ENNReal.ofReal (w u)), hw_eq₀ u, hw_eq₁ u]
  · intro i
    change ((twoComponentMixture ν₀ ν₁ p ι).map fun x : ι → ℝ ↦ x i) Sᶜ = 0
    rw [hmarg_i i, withDensity_apply']
    obtain ⟨N, hSN, _, hN_null⟩ := exists_measurable_superset_of_null hS_null
    have hsub : Sᶜ ⊆ N ∪ fMix ⁻¹' Set.Iic 0 := fun u hu ↦
      if hpos : 0 < fMix u then Or.inl (hSN ⟨hu, hpos⟩) else Or.inr (not_lt.1 hpos)
    refine le_antisymm
      ((lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)) bot_le
    rw [setLIntegral_measure_zero N _ hN_null, zero_add,
      lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_forall_mem
        (hfMix_meas measurableSet_Iic) fun _ hu ↦ ENNReal.ofReal_of_nonpos hu)]
  · intro i D hD_up hD_meas u hu v hv huv
    let g₀ : ℝ → ℝ := fun t ↦ (splitKernel i ν₀ t D).toReal
    let g₁ : ℝ → ℝ := fun t ↦ (splitKernel i ν₁ t D).toReal
    have htop (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) : splitKernel i ν t D ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ D)).trans (splitKernel_univ i ν t).le)
    have hQ (t : ℝ) : κ i t D = ENNReal.ofReal ((1 - w t) * g₀ t + w t * g₁ t) := by
      rw [show κ i t D = ENNReal.ofReal (1 - w t) * splitKernel i ν₀ t D +
          ENNReal.ofReal (w t) * splitKernel i ν₁ t D from rfl,
        ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (hw_le1 t)) ENNReal.toReal_nonneg)
          (mul_nonneg (hw_nn t) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (sub_nonneg.2 (hw_le1 t)), ENNReal.ofReal_mul (hw_nn t)]
      simp only [ENNReal.ofReal_toReal (htop ν₀ t), ENNReal.ofReal_toReal (htop ν₁ t)]
    dsimp only; rw [hQ u, hQ v]; refine ENNReal.ofReal_le_ofReal ?_
    have hg₀ := ENNReal.toReal_mono (htop ν₀ v) (splitKernel_mono i ν₀ hD_up hD_meas huv)
    have hg₁ := ENNReal.toReal_mono (htop ν₁ v) (splitKernel_mono i ν₁ hD_up hD_meas huv)
    have hg_le := ENNReal.toReal_mono (htop ν₁ u)
      (splitKernel_le_of_coupling i hγ_fst hγ_snd hγ_le hD_up hD_meas u)
    rw [← sub_nonneg, show (1 - w v) * g₀ v + w v * g₁ v - ((1 - w u) * g₀ u + w u * g₁ u) =
      (1 - w v) * (g₀ v - g₀ u) + w v * (g₁ v - g₁ u) + (w v - w u) * (g₁ u - g₀ u) by ring]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 (hw_le1 v)) (sub_nonneg.2 hg₀))
      (mul_nonneg (hw_nn v) (sub_nonneg.2 hg₁)))
      (mul_nonneg (sub_nonneg.2 (hw_mono hu hv huv)) (sub_nonneg.2 hg_le))

/-- Two-component stochastically ordered latent-mixture PRDS theorem for any random vector `X`
with mixture law `(1 - p) ν₀^{⊗ ι} + p ν₁^{⊗ ι}` under a monotone coupling `γ`. -/
theorem isPRDS_twoComponentMixture_of_coupling {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ι → ℝ} {ν₀ ν₁ : Measure ℝ}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] {f₀ f₁ : ℝ → ℝ} (hf₀_meas : Measurable f₀)
    (hf₁_meas : Measurable f₁) (hf₀_nonneg : ∀ u, 0 ≤ f₀ u) (hf₁_nonneg : ∀ u, 0 ≤ f₁ u)
    (hν₀ : ν₀ = volume.withDensity fun u ↦ ENNReal.ofReal (f₀ u))
    (hν₁ : ν₁ = volume.withDensity fun u ↦ ENNReal.ofReal (f₁ u)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hX : HasLaw X ((ENNReal.ofReal (1 - p)) • Measure.pi (fun _ : ι ↦ ν₀) +
      (ENNReal.ofReal p) • Measure.pi (fun _ : ι ↦ ν₁)) μ) {γ : Measure (ℝ × ℝ)}
    (hγ_fst : γ.fst = ν₀) (hγ_snd : γ.snd = ν₁) (hγ_le : ∀ᵐ z ∂γ, z.1 ≤ z.2) {S : Set ℝ}
    (hS_null : volume {u ∈ Sᶜ | 0 < (1 - p) * f₀ u + p * f₁ u} = 0)
    (hw_mono : MonotoneOn (fun u ↦ p * f₁ u / ((1 - p) * f₀ u + p * f₁ u)) S) : IsPRDS X μ :=
  IsPRDS.of_hasLaw (ν := twoComponentMixture ν₀ ν₁ p ι) hX
    (isPRDS_id_twoComponentMixture_of_coupling hf₀_meas hf₁_meas hf₀_nonneg hf₁_nonneg
      hν₀ hν₁ hp0 hp1 hγ_fst hγ_snd hγ_le hS_null hw_mono)

/-- Two-component stochastically ordered latent-mixture PRDS theorem via first-order stochastic
dominance (`cdf ν₁ x ≤ cdf ν₀ x` for all `x`). -/
theorem isPRDS_id_twoComponentMixture {ι : Type*} [Fintype ι] {ν₀ ν₁ : Measure ℝ}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] {f₀ f₁ : ℝ → ℝ} (hf₀_meas : Measurable f₀)
    (hf₁_meas : Measurable f₁) (hf₀_nonneg : ∀ u, 0 ≤ f₀ u) (hf₁_nonneg : ∀ u, 0 ≤ f₁ u)
    (hν₀ : ν₀ = volume.withDensity fun u ↦ ENNReal.ofReal (f₀ u))
    (hν₁ : ν₁ = volume.withDensity fun u ↦ ENNReal.ofReal (f₁ u)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (h_stoch : ∀ x : ℝ, (cdf ν₁) x ≤ (cdf ν₀) x) {S : Set ℝ}
    (hS_null : volume {u ∈ Sᶜ | 0 < (1 - p) * f₀ u + p * f₁ u} = 0)
    (hw_mono : MonotoneOn (fun u ↦ p * f₁ u / ((1 - p) * f₀ u + p * f₁ u)) S) :
    IsPRDS (id : (ι → ℝ) → ι → ℝ) (twoComponentMixture ν₀ ν₁ p ι) :=
  isPRDS_id_twoComponentMixture_of_coupling hf₀_meas hf₁_meas hf₀_nonneg hf₁_nonneg hν₀ hν₁
    hp0 hp1 (Measure.isCoupling_quantileCoupling ν₀ ν₁).fst_eq
    (Measure.isCoupling_quantileCoupling ν₀ ν₁).snd_eq
    (Measure.ae_fst_le_snd_quantileCoupling ν₀ ν₁ h_stoch) hS_null hw_mono

/-- Two-component stochastically ordered latent-mixture PRDS theorem for a random vector `X`
via first-order stochastic dominance (`cdf ν₁ x ≤ cdf ν₀ x` for all `x`). -/
theorem isPRDS_twoComponentMixture {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ι → ℝ} {ν₀ ν₁ : Measure ℝ}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] {f₀ f₁ : ℝ → ℝ} (hf₀_meas : Measurable f₀)
    (hf₁_meas : Measurable f₁) (hf₀_nonneg : ∀ u, 0 ≤ f₀ u) (hf₁_nonneg : ∀ u, 0 ≤ f₁ u)
    (hν₀ : ν₀ = volume.withDensity fun u ↦ ENNReal.ofReal (f₀ u))
    (hν₁ : ν₁ = volume.withDensity fun u ↦ ENNReal.ofReal (f₁ u)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hX : HasLaw X ((ENNReal.ofReal (1 - p)) • Measure.pi (fun _ : ι ↦ ν₀) +
      (ENNReal.ofReal p) • Measure.pi (fun _ : ι ↦ ν₁)) μ)
    (h_stoch : ∀ x : ℝ, (cdf ν₁) x ≤ (cdf ν₀) x) {S : Set ℝ}
    (hS_null : volume {u ∈ Sᶜ | 0 < (1 - p) * f₀ u + p * f₁ u} = 0)
    (hw_mono : MonotoneOn (fun u ↦ p * f₁ u / ((1 - p) * f₀ u + p * f₁ u)) S) : IsPRDS X μ :=
  isPRDS_twoComponentMixture_of_coupling hf₀_meas hf₁_meas hf₀_nonneg hf₁_nonneg hν₀ hν₁ hp0 hp1
    hX (Measure.isCoupling_quantileCoupling ν₀ ν₁).fst_eq
    (Measure.isCoupling_quantileCoupling ν₀ ν₁).snd_eq
    (Measure.ae_fst_le_snd_quantileCoupling ν₀ ν₁ h_stoch) hS_null hw_mono

/-- Two-component stochastically ordered latent-mixture PRDS theorem when `ν₀` and `ν₁` arise as
pushforwards `τ.map T₀` and `τ.map T₁` with `T₀ ≤ᵐ[τ] T₁`. -/
theorem isPRDS_twoComponentMixture_of_maps {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ι → ℝ}
    {τ : Measure Ω'} {T₀ T₁ : Ω' → ℝ} {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν₁] (hT₀_law : HasLaw T₀ ν₀ τ) (hT₁_law : HasLaw T₁ ν₁ τ)
    (hT_le : T₀ ≤ᵐ[τ] T₁) {f₀ f₁ : ℝ → ℝ} (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nonneg : ∀ u, 0 ≤ f₀ u) (hf₁_nonneg : ∀ u, 0 ≤ f₁ u)
    (hν₀ : ν₀ = volume.withDensity fun u ↦ ENNReal.ofReal (f₀ u))
    (hν₁ : ν₁ = volume.withDensity fun u ↦ ENNReal.ofReal (f₁ u)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hX : HasLaw X ((ENNReal.ofReal (1 - p)) • Measure.pi (fun _ : ι ↦ ν₀) +
      (ENNReal.ofReal p) • Measure.pi (fun _ : ι ↦ ν₁)) μ) {S : Set ℝ}
    (hS_null : volume {u ∈ Sᶜ | 0 < (1 - p) * f₀ u + p * f₁ u} = 0)
    (hw_mono : MonotoneOn (fun u ↦ p * f₁ u / ((1 - p) * f₀ u + p * f₁ u)) S) : IsPRDS X μ := by
  have hT_meas := hT₀_law.aemeasurable.prodMk hT₁_law.aemeasurable
  refine isPRDS_twoComponentMixture_of_coupling (γ := τ.map fun t ↦ (T₀ t, T₁ t)) hf₀_meas
    hf₁_meas hf₀_nonneg hf₁_nonneg hν₀ hν₁ hp0 hp1 hX
    (by rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hT_meas]
        exact hT₀_law.map_eq)
    (by rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hT_meas]
        exact hT₁_law.map_eq)
    (by rw [ae_map_iff hT_meas (measurableSet_le measurable_fst measurable_snd)]; exact hT_le)
    hS_null hw_mono

end TwoComponentMixture

/-! ### One-Sided Gaussian `p`-Values Under Positive Common Factors -/

section GaussianPValues

/-- If `W ~ N(0, 1)` under `μ`, then the one-sided `p`-value `gaussianQ ∘ W` is uniformly
distributed on `(0, 1)`. -/
theorem hasLaw_gaussianQ_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} (hW : HasLaw W (gaussianReal 0 1) μ) :
    HasLaw (fun ω ↦ gaussianQ (W ω)) (TauCeti.Probability.uniformMeasure 0 1) μ := by
  have hq : Measurable gaussianQ := continuous_gaussianQ.measurable
  refine ⟨hq.comp_aemeasurable hW.aemeasurable, ?_⟩
  change Measure.map (gaussianQ ∘ W) μ = TauCeti.Probability.uniformMeasure 0 1
  rw [← AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hW.aemeasurable, hW.map_eq]
  have : IsProbabilityMeasure ((gaussianReal 0 1).map gaussianQ) :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  refine Measure.eq_of_cdf _ _ ?_; ext x
  rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, cdf_eq_real]
  by_cases hx0 : x ≤ 0
  · have hpre : gaussianQ ⁻¹' Set.Iic x = ∅ := Set.eq_empty_of_forall_notMem
      fun w (hw : gaussianQ w ≤ x) ↦ not_lt_of_ge (hw.trans hx0) (gaussianQ_pos w)
    simp [measureReal_def, Measure.map_apply hq measurableSet_Iic, hpre, hx0]
  · by_cases hx1 : 1 ≤ x
    · have hpre : gaussianQ ⁻¹' Set.Iic x = Set.univ :=
        Set.eq_univ_of_forall fun w ↦ (gaussianQ_lt_one w).le.trans hx1
      simp [measureReal_def, Measure.map_apply hq measurableSet_Iic, hpre, hx0, hx1]
    · let u : ℝ := stdNormalUpperQuantile x
      have hu_cdf : (cdf (gaussianReal 0 1)) u = 1 - x :=
        cdf_gaussianReal_stdNormalUpperQuantile (lt_of_not_ge hx0) (lt_of_not_ge hx1)
      have hneg_law : (gaussianReal 0 1).map (fun w : ℝ ↦ -w) = gaussianReal 0 1 := by
        have h := (gaussianReal_neg (⟨aemeasurable_id, Measure.map_id⟩ :
          HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1))).map_eq
        rw [show (fun w : ℝ ↦ -w) = -id from funext fun _ ↦ rfl]; simpa [neg_zero] using h
      have hpre : gaussianQ ⁻¹' Set.Iic x = (fun w : ℝ ↦ -w) ⁻¹' Set.Iic (-u) := by
        ext w; simp only [Set.mem_preimage, Set.mem_Iic, neg_le_neg_iff]
        rw [← show gaussianQ u = x by rw [gaussianQ_eq_one_sub_cdf, hu_cdf]; ring,
          strictAnti_gaussianQ.le_iff_ge]
      rw [measureReal_def, Measure.map_apply hq measurableSet_Iic, hpre,
        ← Measure.map_apply measurable_neg measurableSet_Iic, hneg_law, ← measureReal_def,
        ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one_neg u, hu_cdf]
      simp [hx0, hx1]

/-- For independent `Z₀, Z₁ ~ N(0, 1)` and `a ^ 2 + b ^ 2 = 1`, the one-sided `p`-value
`gaussianQ (a * Z₀ + b * Z₁)` is uniformly distributed on `(0, 1)`. -/
theorem hasLaw_gaussianQ_linear_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z₀ Z₁ : Ω → ℝ} (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) μ)
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) μ) (h_ind : Z₀ ⟂ᵢ[μ] Z₁)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    HasLaw (fun ω ↦ gaussianQ (a * Z₀ ω + b * Z₁ ω))
      (TauCeti.Probability.uniformMeasure 0 1) μ := by
  have hprod := h_ind.hasLaw_prod hZ₀ hZ₁
  have hm : Measurable (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  refine hasLaw_gaussianQ_uniformMeasure ⟨hm.comp_aemeasurable hprod.aemeasurable, ?_⟩
  change Measure.map ((fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) ∘ fun ω ↦ (Z₀ ω, Z₁ ω)) μ = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hprod.aemeasurable, hprod.map_eq,
    TauCeti.Probability.gaussianReal_map_linear_combination a b hab]

private lemma gaussian_prod_map_orthogonal {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, b * p.1 - a * p.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, -a]
  have hL_orth : L * 1 * L.transpose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [hab]
  let toE : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  let fromE : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v ↦ (v.ofLp 0, v.ofLp 1)
  have htoE_meas : Measurable toE := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> simp [measurable_fst, measurable_snd])
  have hfromE_meas : Measurable fromE := ((measurable_pi_apply 0).prodMk
    (measurable_pi_apply 1)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have htoE_law : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map toE =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← (measurePreserving_piFinTwo fun _ : Fin 2 ↦ gaussianReal 0 1).map_eq,
      Measure.map_map htoE_meas (MeasurableEquiv.piFinTwo fun _ ↦ ℝ).measurable,
      show toE ∘ (MeasurableEquiv.piFinTwo fun _ ↦ ℝ) = WithLp.toLp 2 by
        ext x i; fin_cases i <;> rfl, TauCeti.Probability.multivariateGaussian_one_eq_map_pi]; rfl
  have hL_meas : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ Matrix.toEuclideanLin L v + 0) :=
    ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin L)).add
      continuous_const).measurable
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one L 0
  rw [hL_orth, map_zero, add_zero] at haff
  have hcomp : (fromE ∘ (fun v ↦ Matrix.toEuclideanLin L v + 0) ∘ toE) =
      fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, b * p.1 - a * p.2) := by
    ext p <;> simp [fromE, toE, Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply, L]; ring
  rw [← hcomp, ← Measure.map_map hfromE_meas (hL_meas.comp htoE_meas),
    ← Measure.map_map hL_meas htoE_meas, htoE_law, haff, ← htoE_law,
    Measure.map_map hfromE_meas htoE_meas, show fromE ∘ toE = id by ext p <;> rfl, Measure.map_id]

private def gaussianFactorMap {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) (i : ι)
    (q : ℝ × (ℝ × ({j : ι // j ≠ i} → ℝ))) : ι → ℝ :=
  fun j ↦ if h : j = i then q.1 else
    gaussianQ (a j * (a i * stdNormalUpperQuantile q.1 + b i * q.2.1) + b j * q.2.2 ⟨j, h⟩)

private lemma measurable_gaussianFactorMap {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) (i : ι) :
    Measurable (gaussianFactorMap a b i) := by
  have hq : Measurable stdNormalUpperQuantile := by
    rw [show stdNormalUpperQuantile = fun u ↦ (gaussianReal 0 1).quantile (1 - u) by
      ext u; rw [stdNormalUpperQuantile_apply, stdNormalQuantile_eq_quantile]]
    exact (Measure.measurable_quantile _).comp (measurable_const.sub measurable_id)
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases h : j = i
  · subst h; simp [gaussianFactorMap, measurable_fst]
  · simp only [gaussianFactorMap, h, ↓reduceDIte]
    exact continuous_gaussianQ.measurable.comp
      ((measurable_const.mul ((measurable_const.mul (hq.comp measurable_fst)).add
        (measurable_const.mul (measurable_fst.comp measurable_snd)))).add
        (measurable_const.mul ((measurable_pi_apply (⟨j, h⟩ : {k : ι // k ≠ i})).comp
          (measurable_snd.comp measurable_snd))))

private lemma isPRDS_gaussianQ_commonFactor_measurable {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] {μ : Measure Ω} [IsFiniteMeasure μ] {Z₀ : Ω → ℝ} {Z : ι → Ω → ℝ}
    (hZ₀_meas : Measurable Z₀) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ₀_law : HasLaw Z₀ (gaussianReal 0 1) μ) (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (h_indep : iIndepFun (Option.elim' Z₀ Z) μ) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ^ 2 + b i ^ 2 = 1) :
    IsPRDS (fun ω i ↦ gaussianQ (a i * Z₀ ω + b i * Z i ω)) μ := by
  classical
  let P : Ω → ι → ℝ := fun ω i ↦ gaussianQ (a i * Z₀ ω + b i * Z i ω)
  have hP_meas : Measurable P := measurable_pi_iff.mpr fun i ↦
    continuous_gaussianQ.measurable.comp
      ((measurable_const.mul hZ₀_meas).add (measurable_const.mul (hZ_meas i)))
  have hq_inv (w : ℝ) : stdNormalUpperQuantile (gaussianQ w) = w := by
    rw [stdNormalUpperQuantile_apply, gaussianQ_eq_one_sub_cdf, sub_sub_cancel,
      stdNormalQuantile_cdf_gaussianReal]
  let V (i : ι) : Ω → {j : ι // j ≠ i} → ℝ := fun ω j ↦ Z j.1 ω
  have hV_meas (i : ι) : Measurable (V i) := measurable_pi_iff.mpr fun j ↦ hZ_meas j.1
  let κ : ι → Kernel ℝ (ι → ℝ) := fun i ↦
    (Kernel.id ×ₖ Kernel.const ℝ ((gaussianReal 0 1).prod (μ.map (V i)))).map
      (gaussianFactorMap a b i)
  refine isPRDS_of_condKernel hP_meas.aemeasurable κ ?_ (fun _ ↦ Set.Ioo 0 1) ?_ ?_
  · intro i
    let W : Ω → ℝ := fun ω ↦ a i * Z₀ ω + b i * Z i ω
    let U : Ω → ℝ := fun ω ↦ b i * Z₀ ω - a i * Z i ω
    have hZ0i_ind_V : (fun ω ↦ (Z₀ ω, Z i ω)) ⟂ᵢ[μ] V i := by
      have hind_set := h_indep.indepFun_set {none, some i} {some j | j ≠ i}
        (by simp [Set.disjoint_left]) fun | .none => hZ₀_meas | .some j => hZ_meas j
      simpa [V, Function.comp_def] using hind_set.comp
        ((measurable_pi_apply (⟨none, by simp⟩ : ({none, some i} : Set (Option ι)))).prodMk
          (measurable_pi_apply (⟨some i, by simp⟩ : ({none, some i} : Set (Option ι)))))
        (measurable_pi_iff.mpr fun k : {j : ι // j ≠ i} ↦
          measurable_pi_apply (⟨some k.1, k.1, k.2, rfl⟩ : ({some j | j ≠ i} : Set (Option ι))))
    have hWU_map : Measurable (fun p : ℝ × ℝ ↦ (a i * p.1 + b i * p.2, b i * p.1 - a i * p.2)) :=
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).prodMk
        ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd))
    have hZ0i_law :
        HasLaw (fun ω ↦ (Z₀ ω, Z i ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) μ :=
      (h_indep.indepFun (i := none) (j := some i) (by simp)).hasLaw_prod hZ₀_law (hZ_law i)
    have hWU_law : HasLaw (fun ω ↦ (W ω, U ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) μ :=
      ⟨hWU_map.comp_aemeasurable hZ0i_law.aemeasurable, by
        change Measure.map ((fun p : ℝ × ℝ ↦ (a i * p.1 + b i * p.2, b i * p.1 - a i * p.2)) ∘
          fun ω ↦ (Z₀ ω, Z i ω)) μ = _
        rw [← AEMeasurable.map_map_of_aemeasurable hWU_map.aemeasurable hZ0i_law.aemeasurable,
          hZ0i_law.map_eq, gaussian_prod_map_orthogonal (hab i)]⟩
    have hWUV_law := (hZ0i_ind_V.comp hWU_map measurable_id).hasLaw_prod hWU_law
      ⟨(hV_meas i).aemeasurable, rfl⟩
    have hPi_map : μ.map (fun ω ↦ P ω i) = (gaussianReal 0 1).map gaussianQ := by
      rw [(hasLaw_gaussianQ_linear_uniformMeasure hZ₀_law (hZ_law i)
          (h_indep.indepFun (i := none) (j := some i) (by simp)) (hab i)).map_eq,
        ← (hasLaw_gaussianQ_uniformMeasure (⟨aemeasurable_id, Measure.map_id⟩ :
          HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1))).map_eq]; rfl
    have hprod_PUV : μ.map (fun ω ↦ (P ω i, (U ω, V i ω))) =
        (μ.map (fun ω ↦ P ω i)).prod ((gaussianReal 0 1).prod (μ.map (V i))) := by
      change Measure.map ((Prod.map gaussianQ id ∘ ⇑MeasurableEquiv.prodAssoc) ∘
        fun ω ↦ ((W ω, U ω), V i ω)) μ = _
      rw [← AEMeasurable.map_map_of_aemeasurable ((continuous_gaussianQ.measurable.prodMap
          measurable_id).comp MeasurableEquiv.prodAssoc.measurable).aemeasurable
          hWUV_law.aemeasurable, hWUV_law.map_eq,
        ← Measure.map_map (continuous_gaussianQ.measurable.prodMap measurable_id)
          MeasurableEquiv.prodAssoc.measurable,
        (measurePreserving_prodAssoc (gaussianReal 0 1) (gaussianReal 0 1) (μ.map (V i))).map_eq,
        ← Measure.map_prod_map (gaussianReal 0 1) ((gaussianReal 0 1).prod (μ.map (V i)))
          continuous_gaussianQ.measurable measurable_id, Measure.map_id, hPi_map]
    have hF_eval (ω : Ω) : gaussianFactorMap a b i (P ω i, (U ω, V i ω)) = P ω := by
      ext j; by_cases hj : j = i
      · subst hj; simp [gaussianFactorMap]
      · have hlin : a i * (a i * Z₀ ω + b i * Z i ω) + b i * (b i * Z₀ ω - a i * Z i ω) =
            Z₀ ω := by linear_combination Z₀ ω * hab i
        simp only [gaussianFactorMap, hj, ↓reduceDIte, P, V, U]; rw [hq_inv, hlin]
    have hPUV_meas : Measurable (fun ω ↦ (P ω i, (U ω, V i ω))) :=
      ((measurable_pi_apply i).comp hP_meas).prodMk (((measurable_const.mul hZ₀_meas).sub
        (measurable_const.mul (hZ_meas i))).prodMk (hV_meas i))
    have hP_comp : μ.map (fun ω ↦ (P ω i, P ω)) =
        ((μ.map fun ω ↦ P ω i).prod ((gaussianReal 0 1).prod (μ.map (V i)))).map
          (fun q ↦ (q.1, gaussianFactorMap a b i q)) := by
      rw [← hprod_PUV, Measure.map_map
        (measurable_fst.prodMk (measurable_gaussianFactorMap a b i)) hPUV_meas]
      congr 1; funext ω; exact Prod.ext rfl (hF_eval ω).symm
    rw [hP_comp, compProd_map_const_kernel_of_prod _ _ (measurable_gaussianFactorMap a b i)]
  · intro i
    have hPi_meas : Measurable (fun ω ↦ P ω i) := (measurable_pi_apply i).comp hP_meas
    rw [show (fun ω ↦ gaussianQ (a i * Z₀ ω + b i * Z i ω)) = (fun ω ↦ P ω i) from rfl,
      Measure.map_apply hPi_meas measurableSet_Ioo.compl,
      show (fun ω ↦ P ω i) ⁻¹' (Set.Ioo 0 1)ᶜ = ∅ from Set.eq_empty_of_forall_notMem
        fun ω hω ↦ hω ⟨gaussianQ_pos _, gaussianQ_lt_one _⟩, measure_empty]
  · intro i D hD_up hD_meas u hu v hv huv
    have hF_meas := measurable_gaussianFactorMap a b i; dsimp only [κ]
    rw [map_prod_const_kernel_apply _ hF_meas hD_meas u,
      map_prod_const_kernel_apply _ hF_meas hD_meas v]
    refine measure_mono fun q hq ↦ hD_up (fun j ↦ ?_) hq
    by_cases h : j = i
    · subst h; simpa [gaussianFactorMap] using huv
    · simp only [gaussianFactorMap, h, ↓reduceDIte]; refine antitone_gaussianQ ?_
      have hq_le : stdNormalUpperQuantile v ≤ stdNormalUpperQuantile u := by
        rw [stdNormalUpperQuantile_apply, stdNormalUpperQuantile_apply]
        exact strictMonoOn_stdNormalQuantile.monotoneOn ⟨by linarith [hv.2], by linarith [hv.1]⟩
          ⟨by linarith [hu.2], by linarith [hu.1]⟩ (sub_le_sub_left huv 1)
      nlinarith [mul_nonneg (ha j) (ha i)]

/-- One-sided Gaussian `p`-values `P ω i = gaussianQ (a i * Z₀ ω + b i * Z i ω)` constructed from
mutually independent standard normal random variables `(Z₀, (Z i)_i)` with `0 ≤ a i` and
`a i ^ 2 + b i ^ 2 = 1` satisfy `ProbabilityTheory.IsPRDS`. -/
theorem isPRDS_gaussianQ_commonFactor {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z₀ : Ω → ℝ} {Z : ι → Ω → ℝ}
    (hZ₀_law : HasLaw Z₀ (gaussianReal 0 1) μ) (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (h_indep : iIndepFun (Option.elim' Z₀ Z) μ) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ^ 2 + b i ^ 2 = 1) :
    IsPRDS (fun ω i ↦ gaussianQ (a i * Z₀ ω + b i * Z i ω)) μ := by
  have hZ₀_ae := hZ₀_law.aemeasurable.ae_eq_mk
  have hZ_ae (i : ι) := (hZ_law i).aemeasurable.ae_eq_mk
  refine (isPRDS_gaussianQ_commonFactor_measurable hZ₀_law.aemeasurable.measurable_mk
    (fun i ↦ (hZ_law i).aemeasurable.measurable_mk) (hZ₀_law.congr hZ₀_ae.symm)
    (fun i ↦ (hZ_law i).congr (hZ_ae i).symm)
    (h_indep.congr fun | .none => hZ₀_ae | .some i => hZ_ae i) ha hab).congr_ae ?_
  filter_upwards [hZ₀_ae, ae_all_iff.2 hZ_ae] with ω hω₀ hωi; ext j; rw [hω₀, hωi j]

private lemma iIndepFun_option_elim {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z₀ : Ω → ℝ} {Z : ι → Ω → ℝ}
    (hZ₀ : Z₀ ⟂ᵢ[μ] (fun ω i ↦ Z i ω)) (hZ : iIndepFun Z μ) :
    iIndepFun (Option.elim' Z₀ Z) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let T : Finset ι := (S.erase none).preimage some (fun _ _ _ _ h ↦ Option.some.inj h)
  have hT_img : T.image some = S.erase none := by
    ext x; cases x with
    | none => simp [T]
    | some i => rw [Finset.mem_image]; exact ⟨fun ⟨j, hj, hji⟩ ↦ hji ▸ Finset.mem_preimage.1 hj,
        fun hi ↦ ⟨i, Finset.mem_preimage.2 hi, rfl⟩⟩
  have hZ_set (s : ι) (hs : s ∈ T) : MeasurableSet (sets (some s)) :=
    hsets (some s) (Finset.erase_subset _ _ (Finset.mem_preimage.1 hs))
  have hY_meas : MeasurableSet (⋂ i ∈ T, (fun y : ι → ℝ ↦ y i) ⁻¹' sets (some i)) :=
    MeasurableSet.biInter T.countable_toSet fun i hi ↦
      (hZ_set i hi).preimage (measurable_pi_apply i)
  have hZ_inter : μ ((fun ω i ↦ Z i ω) ⁻¹'
      (⋂ i ∈ T, (fun y : ι → ℝ ↦ y i) ⁻¹' sets (some i))) =
      ∏ i ∈ T, μ (Z i ⁻¹' sets (some i)) := by
    rw [show (fun ω i ↦ Z i ω) ⁻¹' (⋂ i ∈ T, (fun y : ι → ℝ ↦ y i) ⁻¹' sets (some i)) =
      ⋂ i ∈ T, Z i ⁻¹' sets (some i) by ext ω; simp]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hZ) T hZ_set
  have hT_inter : (⋂ x ∈ S.erase none, Option.elim' Z₀ Z x ⁻¹' sets x) =
      (fun ω i ↦ Z i ω) ⁻¹' (⋂ i ∈ T, (fun y : ι → ℝ ↦ y i) ⁻¹' sets (some i)) := by
    rw [← hT_img]; ext ω; simp
  have hprod_erase : ∏ x ∈ S.erase none, μ (Option.elim' Z₀ Z x ⁻¹' sets x) =
      ∏ i ∈ T, μ (Z i ⁻¹' sets (some i)) := by
    rw [← hT_img, Finset.prod_image fun _ _ _ _ h ↦ Option.some.inj h]; rfl
  by_cases hnone : (none : Option ι) ∈ S
  · have hS_eq : (⋂ x ∈ S, Option.elim' Z₀ Z x ⁻¹' sets x) =
        (Z₀ ⁻¹' sets none) ∩ (⋂ x ∈ S.erase none, Option.elim' Z₀ Z x ⁻¹' sets x) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h none hnone, fun x hx ↦ h x hx.2⟩, fun ⟨h0, h1⟩ x hx ↦ by
        cases x with | none => exact h0 | some i => exact h1 _ ⟨by simp, hx⟩⟩
    rw [hS_eq, hT_inter, hZ₀.measure_inter_preimage_eq_mul _ _ (hsets none hnone) hY_meas,
      hZ_inter, ← hprod_erase, ← Finset.mul_prod_erase S _ hnone]; rfl
  · rw [Finset.erase_eq_of_notMem hnone] at hT_inter hprod_erase
    rw [hT_inter, hZ_inter, ← hprod_erase]

/-- One-sided Gaussian `p`-values `P ω i = gaussianQ (a i * Z₀ ω + b i * Z i ω)` satisfy
`ProbabilityTheory.IsPRDS` when `Z₀` is independent of the mutually independent vector `Z`. -/
theorem isPRDS_gaussianQ_commonFactor' {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z₀ : Ω → ℝ} {Z : ι → Ω → ℝ}
    (hZ₀_law : HasLaw Z₀ (gaussianReal 0 1) μ) (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hZ₀_indep : Z₀ ⟂ᵢ[μ] (fun ω i ↦ Z i ω)) (hZ_indep : iIndepFun Z μ)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ^ 2 + b i ^ 2 = 1) :
    IsPRDS (fun ω i ↦ gaussianQ (a i * Z₀ ω + b i * Z i ω)) μ :=
  isPRDS_gaussianQ_commonFactor hZ₀_law hZ_law (iIndepFun_option_elim hZ₀_indep hZ_indep) ha hab

/-- Equicorrelated one-sided Gaussian `p`-values `gaussianQ (√ρ * Z₀ + √(1 - ρ) * Z i)` with
correlation `ρ ∈ [0, 1]` satisfy `ProbabilityTheory.IsPRDS`. -/
theorem isPRDS_gaussianQ_equicorr {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z₀ : Ω → ℝ} {Z : ι → Ω → ℝ}
    (hZ₀_law : HasLaw Z₀ (gaussianReal 0 1) μ) (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (h_indep : iIndepFun (Option.elim' Z₀ Z) μ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsPRDS (fun ω i ↦ gaussianQ (Real.sqrt ρ * Z₀ ω + Real.sqrt (1 - ρ) * Z i ω)) μ :=
  isPRDS_gaussianQ_commonFactor hZ₀_law hZ_law h_indep (fun _ ↦ Real.sqrt_nonneg ρ)
    fun _ ↦ by rw [Real.sq_sqrt hρ0, Real.sq_sqrt (sub_nonneg.2 hρ1)]; ring

end GaussianPValues

/-! ### Base Cases and Sharpness Counterexamples -/

section Examples

/-- Base case: two independent uniform `(0, 1)` coordinates satisfy `ProbabilityTheory.IsPRDS`. -/
theorem isPRDS_id_pi_uniform_fin_two :
    IsPRDS (id : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  exact isPRDS_id_pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1

/-- Base case: equicorrelated one-sided Gaussian `p`-values with correlation `1 / 2` on `Fin 2`
satisfy `ProbabilityTheory.IsPRDS` and have `uniformMeasure 0 1` marginals. -/
theorem isPRDS_gaussianQ_equicorr_half_fin_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z₀ : Ω → ℝ} {Z : Fin 2 → Ω → ℝ}
    (hZ₀_law : HasLaw Z₀ (gaussianReal 0 1) μ) (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (h_indep : iIndepFun (Option.elim' Z₀ Z) μ) :
    (∀ i : Fin 2, HasLaw (fun ω ↦ gaussianQ (Real.sqrt (1 / 2) * Z₀ ω +
        Real.sqrt (1 - 1 / 2) * Z i ω)) (TauCeti.Probability.uniformMeasure 0 1) μ) ∧
      IsPRDS (fun ω (i : Fin 2) ↦ gaussianQ (Real.sqrt (1 / 2) * Z₀ ω +
        Real.sqrt (1 - 1 / 2) * Z i ω)) μ := by
  refine ⟨fun i ↦ ?_,
    isPRDS_gaussianQ_equicorr hZ₀_law hZ_law h_indep (by norm_num) (by norm_num)⟩
  refine hasLaw_gaussianQ_linear_uniformMeasure hZ₀_law (hZ_law i)
    (h_indep.indepFun (i := none) (j := some i) (by simp)) ?_
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; ring

/-- Sharpness counterexample: the countermonotonic pair `u ↦ ![u, 1 - u]` under
`uniformMeasure 0 1` has `uniformMeasure 0 1` marginals on both coordinates yet fails `IsPRDS`. -/
theorem not_isPRDS_countermonotonic_uniform_fin_two :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let X : ℝ → Fin 2 → ℝ := fun u ↦ ![u, 1 - u]
    (∀ i : Fin 2, HasLaw (fun u ↦ X u i) μ μ) ∧ ¬ IsPRDS X μ := by
  intro μ X
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hX_meas : Measurable X := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i <;> [exact measurable_id'; exact measurable_const.sub measurable_id']
  constructor
  · intro i; fin_cases i
    · exact ⟨aemeasurable_id, Measure.map_id⟩
    · have hsub_meas : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id'
      refine ⟨hsub_meas.aemeasurable, Measure.eq_of_cdf _ _ ?_⟩
      change cdf (Measure.map (fun u : ℝ ↦ 1 - u) μ) = cdf μ; ext x
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, cdf_eq_real, measureReal_def,
        Measure.map_apply hsub_meas measurableSet_Iic,
        show (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Iic x = Set.Ici (1 - x) by ext u; exact sub_le_comm]
      dsimp only [μ]
      by_cases hx0 : x ≤ 0
      · rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by linarith),
          ENNReal.ofReal_of_nonpos (by linarith)]; simp [hx0]
      · by_cases hx1 : 1 ≤ x
        · have hinter : Set.Ici (1 - x) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 :=
            Set.inter_eq_right.2 fun u (hu : u ∈ Set.Ioc (0 : ℝ) 1) ↦ by
              change 1 - x ≤ u; linarith [hu.1]
          rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]; simp [hx0, hx1]
        · rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by linarith),
            ENNReal.toReal_ofReal (by linarith)]; simp only [hx0, ↓reduceIte, hx1]; ring
  · intro hPRDS
    let D : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | 3 / 4 ≤ y 1}
    have hD_meas : MeasurableSet D := (measurable_pi_apply 1) measurableSet_Ici
    obtain ⟨g, hg_mono, hg_ae⟩ :=
      hPRDS 0 (Set.mem_univ 0) D (fun _ _ hy h1 ↦ le_trans h1 (hy 1)) hD_meas
    rw [show (fun u ↦ X u 0) = id from rfl, Measure.map_id] at hg_ae
    let A₁ : Set ℝ := Set.Ioo 0 (1 / 4)
    let A₂ : Set ℝ := Set.Ioo (1 / 2) 1
    have hdisj (A : Set ℝ) (hA : MeasurableSet A) :
        μ.map (fun u ↦ (id u, X u)) (A ×ˢ D) = ∫⁻ u in A, g u ∂μ := by
      rw [← compProd_map_condDistrib aemeasurable_id hX_meas.aemeasurable,
        Measure.compProd_apply_prod hA hD_meas, Measure.map_id]
      exact MeasureTheory.lintegral_congr_ae (ae_restrict_of_ae hg_ae)
    have hμA₁ : μ A₁ = ENNReal.ofReal (1 / 4) := by
      rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_left.2 fun u (hu : u ∈ A₁) ↦
        show u ∈ Set.Ioc 0 1 from ⟨hu.1, by linarith [hu.2]⟩, Real.volume_Ioo]; norm_num
    have hμA₂ : μ A₂ = ENNReal.ofReal (1 / 2) := by
      rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_left.2 fun u (hu : u ∈ A₂) ↦
        show u ∈ Set.Ioc 0 1 from ⟨by linarith [hu.1], hu.2.le⟩, Real.volume_Ioo]; norm_num
    have hLHS₁ : μ.map (fun u ↦ (id u, X u)) (A₁ ×ˢ D) = ENNReal.ofReal (1 / 4) := by
      rw [Measure.map_apply (measurable_id.prodMk hX_meas) (measurableSet_Ioo.prod hD_meas),
        show (fun u ↦ (id u, X u)) ⁻¹' (A₁ ×ˢ D) = A₁ by
          ext u; refine ⟨fun hu ↦ hu.1, fun hu ↦ ⟨hu, ?_⟩⟩
          simp only [D, Set.mem_ofPred_eq, X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          linarith [hu.2], hμA₁]
    have hLHS₂ : μ.map (fun u ↦ (id u, X u)) (A₂ ×ˢ D) = 0 := by
      rw [Measure.map_apply (measurable_id.prodMk hX_meas) (measurableSet_Ioo.prod hD_meas),
        show (fun u ↦ (id u, X u)) ⁻¹' (A₂ ×ˢ D) = ∅ from
          Set.eq_empty_of_forall_notMem fun u (hu : (id u, X u) ∈ A₂ ×ˢ D) ↦ by
            simp only [Set.mem_prod, A₂, Set.mem_Ioo, D, Set.mem_ofPred_eq, X, id_eq,
              Matrix.cons_val_one, Matrix.cons_val_fin_one] at hu
            linarith [hu.1.1, hu.2], measure_empty]
    have hc₁ : ENNReal.ofReal (1 / 4) ≤ g (1 / 3) * ENNReal.ofReal (1 / 4) := by
      nth_rw 1 [← hLHS₁, hdisj _ measurableSet_Ioo, ← hμA₁, ← setLIntegral_const A₁ (g (1 / 3))]
      exact setLIntegral_mono' measurableSet_Ioo fun u hu ↦ hg_mono (by linarith [hu.2])
    have hc₂ : g (1 / 3) * ENNReal.ofReal (1 / 2) = 0 := by
      refine le_antisymm ?_ bot_le; nth_rw 1 [← hμA₂]
      rw [← hLHS₂, hdisj _ measurableSet_Ioo, ← setLIntegral_const A₂ (g (1 / 3))]
      exact setLIntegral_mono' measurableSet_Ioo fun u hu ↦ hg_mono (by linarith [hu.1])
    rw [(mul_eq_zero.1 hc₂).resolve_right (by positivity), zero_mul] at hc₁
    exact absurd hc₁ (by norm_num)

/-- Sharpness counterexample: the opposite-sign Gaussian `p`-value pair
`ω ↦ ![gaussianQ (Z₀ ω), gaussianQ (-Z₀ ω)]` has `uniformMeasure 0 1` marginals yet fails
`IsPRDS`. -/
theorem not_isPRDS_gaussianQ_signOpposite {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z₀ : Ω → ℝ}
    (hZ₀_law : HasLaw Z₀ (gaussianReal 0 1) μ) :
    let P : Ω → Fin 2 → ℝ := fun ω ↦ ![gaussianQ (Z₀ ω), gaussianQ (-Z₀ ω)]
    (∀ i : Fin 2, HasLaw (fun ω ↦ P ω i) (TauCeti.Probability.uniformMeasure 0 1) μ) ∧
      ¬ IsPRDS P μ := by
  intro P
  have h0 := hasLaw_gaussianQ_uniformMeasure hZ₀_law
  have h1 := hasLaw_gaussianQ_uniformMeasure
    (by simpa only [neg_zero] using gaussianReal_neg hZ₀_law)
  constructor
  · intro i; fin_cases i <;> simpa [P] using ‹_›
  · intro hPRDS
    let φ : ℝ → Fin 2 → ℝ := fun u ↦ ![u, 1 - u]
    have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦ by
      fin_cases i <;> [exact measurable_id'; exact measurable_const.sub measurable_id']
    have hP_eq : P = φ ∘ fun ω ↦ gaussianQ (Z₀ ω) := by
      ext ω i; fin_cases i <;> simp [P, φ, gaussianQ_neg]
    have hP_meas : AEMeasurable P μ := hP_eq ▸ hφ_meas.comp_aemeasurable h0.aemeasurable
    have hPRDS_map := (isPRDS_map_iff hP_meas).1 hPRDS
    have hmap : μ.map P = (TauCeti.Probability.uniformMeasure 0 1).map φ := by
      rw [hP_eq, ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable h0.aemeasurable,
        h0.map_eq]
    exact not_isPRDS_countermonotonic_uniform_fin_two.2 ((isPRDS_map_iff hφ_meas.aemeasurable).2
      (by simpa [hmap] using hPRDS_map))

end Examples

end ProbabilityTheory
