module

public import PaperLib.MeasureTheory.MeasurableSpace.DoobDynkin
public import PaperLib.Probability.GraphicalModel.Graphoid
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Regular Conditional Kernels, Disintegration, Rao–Blackwell, and Conditional Independence

This module develops the measure-theoretic theory of regular conditional probability kernels
(disintegrations) on Mathlib's canonical `ProbabilityTheory.Kernel` carrier, under standard Lean
axioms.

## Main definitions

* `PaperLib.Probability.RegularConditional.IsRegularConditionalKernel`: predicate expressing that a
  Markov kernel `κ : Kernel Y X` disintegrates `P : Measure X` along a measurable map `π : X → Y`,
  i.e. `(P.map π) ⊗ₘ κ = P.map (fun x ↦ (π x, x))`.
* `PaperLib.Probability.RegularConditional.kernelCondExp`: Banach-space valued conditional
  expectation `y ↦ ∫ x, Z x ∂(κ y)` with respect to a kernel `κ`.
* `PaperLib.Probability.RegularConditional.kernelCondVar` and
  `PaperLib.Probability.RegularConditional.kernelCondCov`: kernel conditional variance and
  covariance.
* `PaperLib.Probability.RegularConditional.KernelCondIndep`: product-kernel conditional
  independence `HasCondDistrib (fun ω ↦ (X ω, Y ω)) Z (κX ×ₖ κY) P` for Markov kernels `κX`, `κY`.

## Main results

* Rectangle characterization (`isRegularConditionalKernel_iff_setLIntegral`), existence on standard
  Borel spaces (`isRegularConditionalKernel_condDistrib`), a.e. uniqueness
  (`IsRegularConditionalKernel.ae_eq`), fiber concentration
  (`IsRegularConditionalKernel.ae_fiber_concentrated`), pushforward functoriality
  (`IsRegularConditionalKernel.map_codomain`), and Doob–Dynkin factorization bridge.
* Disintegration / Fubini formulas (`disintegration_lintegral_eq`, `disintegration_fubini_eq`),
  identification with `P[Z | mY.comap π]` (`kernelCondExp_comp_ae_eq_condExp`), and
  pull-out-what-is-known (`kernelCondExp_mul_comp_ae`).
* Tower property for composed regular conditional kernels (`IsRegularConditionalKernel.comp`,
  `towerProperty_conditionalKernel`).
* Conditional Jensen inequality (`conditionalJensen_kernel_le`) and Rao–Blackwell convex risk
  reduction (`raoBlackwell_convexRisk_le`).
* Law of total covariance (`lawOfTotalCovariance`), Eve's law (`conditionalVariance_eveLaw`), and
  Rao–Blackwell variance and MSE reduction.
* Three-way equivalence of `KernelCondIndep`, invariance of `X | (Y, Z)`, and
  `ProbabilityTheory.SubsigmaCondIndep`, Dawid's semi-graphoid axioms, and connection to
  `ProbabilityTheory.IsSemiGraphoid` and `ProbabilityTheory.IsGraphoid`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.Probability.RegularConditional
private lemma isProbMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

/-! ### 1. Regular Conditional Probability Kernels -/

section RegularConditionalKernel

variable {X Y W X' : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  [mW : MeasurableSpace W] [mX' : MeasurableSpace X']
/-- A Markov kernel `κ : Kernel Y X` is a regular conditional probability kernel (disintegration)
of `P : Measure X` along `π : X → Y` if `π` is measurable and
`(P.map π) ⊗ₘ κ = P.map (fun x ↦ (π x, x))`. -/
def IsRegularConditionalKernel (P : Measure X) (π : X → Y) (κ : Kernel Y X) : Prop :=
  IsMarkovKernel κ ∧ Measurable π ∧ (P.map π) ⊗ₘ κ = P.map (fun x ↦ (π x, x))

/-- Definitional equality for `IsRegularConditionalKernel`. -/
theorem isRegularConditionalKernel_def (P : Measure X) (π : X → Y) (κ : Kernel Y X) :
    IsRegularConditionalKernel P π κ =
      (IsMarkovKernel κ ∧ Measurable π ∧ (P.map π) ⊗ₘ κ = P.map (fun x ↦ (π x, x))) := by rfl

/-- Characterization of `IsRegularConditionalKernel` by its defining conjunction. -/
@[grind =]
theorem isRegularConditionalKernel_iff {P : Measure X} {π : X → Y} {κ : Kernel Y X} :
    IsRegularConditionalKernel P π κ ↔
      IsMarkovKernel κ ∧ Measurable π ∧ (P.map π) ⊗ₘ κ = P.map (fun x ↦ (π x, x)) := by rfl

/-- A regular conditional kernel is a Markov kernel. -/
theorem IsRegularConditionalKernel.isMarkovKernel {P : Measure X} {π : X → Y} {κ : Kernel Y X}
    (h : IsRegularConditionalKernel P π κ) : IsMarkovKernel κ := h.1

/-- The conditioning map of a regular conditional kernel is measurable. -/
theorem IsRegularConditionalKernel.measurable {P : Measure X} {π : X → Y} {κ : Kernel Y X}
    (h : IsRegularConditionalKernel P π κ) : Measurable π := h.2.1

/-- The joint composition-product identity of a regular conditional kernel. -/
theorem IsRegularConditionalKernel.compProd_eq {P : Measure X} {π : X → Y} {κ : Kernel Y X}
    (h : IsRegularConditionalKernel P π κ) :
    (P.map π) ⊗ₘ κ = P.map (fun x ↦ (π x, x)) := h.2.2

/-- A regular conditional kernel yields `ProbabilityTheory.HasCondDistrib id π κ P`. -/
theorem IsRegularConditionalKernel.hasCondDistrib {P : Measure X} {π : X → Y} {κ : Kernel Y X}
    (h : IsRegularConditionalKernel P π κ) : HasCondDistrib id π κ P where
  aemeasurable := (h.measurable.prodMk measurable_id).aemeasurable
  map_eq := h.compProd_eq.symm

/-- Characterization of `IsRegularConditionalKernel` via set Lebesgue integrals over rectangles. -/
theorem isRegularConditionalKernel_iff_setLIntegral {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} :
    IsRegularConditionalKernel P π κ ↔
      IsMarkovKernel κ ∧ Measurable π ∧
        ∀ s t, MeasurableSet s → MeasurableSet t →
          ∫⁻ y in t, κ y s ∂(P.map π) = P (π ⁻¹' t ∩ s) := by
  constructor
  · rintro ⟨hκ, hπ, hcomp⟩
    have := isProbMap (P := P) hπ
    refine ⟨hκ, hπ, fun s t hs ht ↦ ?_⟩
    calc ∫⁻ y in t, κ y s ∂(P.map π)
        = ((P.map π) ⊗ₘ κ) (t ×ˢ s) := (Measure.compProd_apply_prod ht hs).symm
      _ = P.map (fun x ↦ (π x, x)) (t ×ˢ s) := by rw [hcomp]
      _ = P (π ⁻¹' t ∩ s) := Measure.map_apply (hπ.prodMk measurable_id) (ht.prod hs)
  · rintro ⟨hκ, hπ, hrect⟩
    have := isProbMap (P := P) hπ
    refine ⟨hκ, hπ, Measure.ext_prod fun {t s} ht hs ↦ ?_⟩
    rw [Measure.compProd_apply_prod ht hs, hrect s t hs ht]
    exact (Measure.map_apply (hπ.prodMk measurable_id) (ht.prod hs)).symm

/-- Marginalization of a regular conditional kernel recovers `P`: `κ ∘ₘ (P.map π) = P`. -/
theorem IsRegularConditionalKernel.comp_map_eq {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ) :
    κ ∘ₘ (P.map π) = P := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  calc κ ∘ₘ (P.map π)
      = ((P.map π) ⊗ₘ κ).snd := (Measure.snd_compProd (P.map π) κ).symm
    _ = (P.map (fun x ↦ (π x, x))).snd := by rw [h.compProd_eq]
    _ = P.map (Prod.snd ∘ fun x ↦ (π x, x)) :=
        Measure.map_map measurable_snd (h.measurable.prodMk measurable_id)
    _ = P := Measure.map_id

/-- Existence of a regular conditional kernel on a nonempty standard Borel space via
`ProbabilityTheory.condDistrib`. -/
theorem isRegularConditionalKernel_condDistrib [StandardBorelSpace X] [Nonempty X]
    {P : Measure X} [IsProbabilityMeasure P] {π : X → Y} (hπ : Measurable π) :
    IsRegularConditionalKernel P π (condDistrib id π P) :=
  ⟨inferInstance, hπ, ((condDistrib_ae_eq_iff_measure_eq_compProd hπ.aemeasurable
    measurable_id.aemeasurable (condDistrib id π P)).mp Filter.EventuallyEq.rfl).symm⟩

/-- Almost-everywhere uniqueness of regular conditional kernels under `P.map π`. -/
theorem IsRegularConditionalKernel.ae_eq [MeasurableSpace.CountableOrCountablyGenerated Y X]
    {P : Measure X} [IsProbabilityMeasure P] {π : X → Y} {κ₁ κ₂ : Kernel Y X}
    (h₁ : IsRegularConditionalKernel P π κ₁) (h₂ : IsRegularConditionalKernel P π κ₂) :
    κ₁ =ᵐ[P.map π] κ₂ := by
  have := h₁.isMarkovKernel; have := h₂.isMarkovKernel; have := isProbMap (P := P) h₁.measurable
  exact Kernel.ae_eq_of_compProd_eq (h₁.compProd_eq.trans h₂.compProd_eq.symm)

/-- Any regular conditional kernel agrees a.e. with `condDistrib id π P` under `P.map π`. -/
theorem IsRegularConditionalKernel.ae_eq_condDistrib [StandardBorelSpace X] [Nonempty X]
    {P : Measure X} [IsProbabilityMeasure P] {π : X → Y} {κ : Kernel Y X}
    (h : IsRegularConditionalKernel P π κ) :
    κ =ᵐ[P.map π] condDistrib id π P :=
  h.ae_eq (isRegularConditionalKernel_condDistrib h.measurable)

/-- Almost-sure fiber concentration: when the diagonal of `Y` is measurable, for `(P.map π)`-a.e.
`y`, the kernel measure `κ y` concentrates on `{x | π x = y}`. -/
theorem IsRegularConditionalKernel.ae_fiber_concentrated {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    (hdiag : MeasurableSet (Set.diagonal Y)) :
    ∀ᵐ y ∂(P.map π), ∀ᵐ x ∂(κ y), π x = y := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hS : MeasurableSet {p : Y × X | π p.2 = p.1} :=
    hdiag.preimage ((h.measurable.comp measurable_snd).prodMk measurable_fst)
  have hae : ∀ᵐ p ∂((P.map π) ⊗ₘ κ), π p.2 = p.1 := by
    rw [h.compProd_eq, ae_iff]
    change P.map (fun x ↦ (π x, x)) {p : Y × X | π p.2 = p.1}ᶜ = 0
    have hpre : (fun x : X ↦ (π x, x)) ⁻¹' {p : Y × X | π p.2 = p.1}ᶜ = ∅ := by ext x; simp
    have hpair : Measurable (fun x : X ↦ (π x, x)) := h.measurable.prodMk measurable_id
    rw [Measure.map_apply hpair hS.compl, hpre, measure_empty]
  exact Measure.ae_ae_of_ae_compProd hae

/-- Almost-sure unit mass on point fibers `π ⁻¹' {y}` under measurable diagonal and singletons. -/
theorem IsRegularConditionalKernel.ae_measure_preimage_singleton_eq_one
    {P : Measure X} [IsProbabilityMeasure P] [MeasurableSingletonClass Y]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    (hdiag : MeasurableSet (Set.diagonal Y)) :
    ∀ᵐ y ∂(P.map π), κ y (π ⁻¹' {y}) = 1 := by
  have := h.isMarkovKernel
  filter_upwards [h.ae_fiber_concentrated hdiag] with y hy
  have hcompl : κ y (π ⁻¹' {y})ᶜ = 0 := by rwa [ae_iff] at hy
  have hsum : κ y (π ⁻¹' {y}) + κ y (π ⁻¹' {y})ᶜ = 1 := by
    rw [measure_add_measure_compl (h.measurable (measurableSet_singleton y)), measure_univ]
  simpa [hcompl] using hsum

/-- Fiber concentration for second-countable Hausdorff Borel target spaces. -/
theorem IsRegularConditionalKernel.ae_fiber_concentrated_of_t2
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {π : X → Y} {κ : Kernel Y X}
    (h : IsRegularConditionalKernel P π κ) :
    ∀ᵐ y ∂(P.map π), ∀ᵐ x ∂(κ y), π x = y :=
  h.ae_fiber_concentrated isClosed_diagonal.measurableSet

/-- Fiber concentration for countable discrete target spaces. -/
theorem IsRegularConditionalKernel.ae_fiber_concentrated_of_countable
    [Countable Y] [MeasurableSingletonClass Y]
    {P : Measure X} [IsProbabilityMeasure P] {π : X → Y} {κ : Kernel Y X}
    (h : IsRegularConditionalKernel P π κ) :
    ∀ᵐ y ∂(P.map π), ∀ᵐ x ∂(κ y), π x = y := by
  have hdiag : MeasurableSet (Set.diagonal Y) := by
    have hEq : Set.diagonal Y = ⋃ y : Y, ({y} : Set Y) ×ˢ ({y} : Set Y) := by
      ext ⟨y₁, y₂⟩; simp [Set.mem_diagonal_iff, eq_comm]
    rw [hEq]
    exact MeasurableSet.iUnion fun y ↦
      (measurableSet_singleton y).prod (measurableSet_singleton y)
  exact h.ae_fiber_concentrated hdiag

/-- Pushforward functoriality along a measurable map `f : X → X'` factoring `π = π' ∘ f`. -/
theorem IsRegularConditionalKernel.map_codomain {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {f : X → X'} (hf : Measurable f) {π' : X' → Y} (hπ' : Measurable π')
    (hfac : π' ∘ f = π) :
    IsRegularConditionalKernel (P.map f) π' (κ.map f) := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  refine ⟨Kernel.IsMarkovKernel.map κ hf, hπ', ?_⟩
  calc ((P.map f).map π') ⊗ₘ (κ.map f)
      = (P.map π) ⊗ₘ (κ.map f) := by rw [Measure.map_map hπ' hf, hfac]
    _ = ((P.map π) ⊗ₘ κ).map (Prod.map id f) := Measure.compProd_map hf
    _ = (P.map (fun x ↦ (π x, x))).map (Prod.map id f) := by rw [h.compProd_eq]
    _ = P.map (Prod.map id f ∘ fun x ↦ (π x, x)) :=
        Measure.map_map (measurable_id.prodMap hf) (h.measurable.prodMk measurable_id)
    _ = P.map ((fun x' ↦ (π' x', x')) ∘ f) := by congr 1; ext x <;> simp [← hfac]
    _ = (P.map f).map (fun x' ↦ (π' x', x')) :=
        (Measure.map_map (hπ'.prodMk measurable_id) hf).symm

/-- Pushforward of a regular conditional kernel along any measurable `f : X → X'` yields
`HasCondDistrib f π (κ.map f) P`. -/
theorem IsRegularConditionalKernel.hasCondDistrib_map {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {f : X → X'} (hf : Measurable f) :
    HasCondDistrib f π (κ.map f) P := by
  have := h.isMarkovKernel
  simpa using h.hasCondDistrib.comp_left hf

/-- Composition of regular conditional kernels along a tower `X → Y → W`. -/
theorem IsRegularConditionalKernel.comp {P : Measure X} [IsProbabilityMeasure P]
    {π₁ : X → Y} {π₂ : Y → W} {κ₁ : Kernel Y X} {κ₂ : Kernel W Y}
    (h₁ : IsRegularConditionalKernel P π₁ κ₁)
    (h₂ : IsRegularConditionalKernel (P.map π₁) π₂ κ₂) :
    IsRegularConditionalKernel P (π₂ ∘ π₁) (κ₁ ∘ₖ κ₂) := by
  have := h₁.isMarkovKernel; have := h₂.isMarkovKernel
  have := isProbMap (P := P) h₁.measurable
  have := isProbMap (P := P.map π₁) h₂.measurable
  rw [isRegularConditionalKernel_iff_setLIntegral]
  refine ⟨inferInstance, h₂.measurable.comp h₁.measurable, fun s u hs hu ↦ ?_⟩
  rw [← Measure.map_map h₂.measurable h₁.measurable]
  have hmeas : Measurable (fun p : W × Y ↦ κ₁ p.2 s) :=
    (Kernel.measurable_coe κ₁ hs).comp measurable_snd
  calc ∫⁻ w in u, (κ₁ ∘ₖ κ₂) w s ∂((P.map π₁).map π₂)
      = ∫⁻ w in u, ∫⁻ y, κ₁ y s ∂(κ₂ w) ∂((P.map π₁).map π₂) :=
          setLIntegral_congr_fun hu fun w _ ↦ Kernel.comp_apply' κ₁ κ₂ w hs
    _ = ∫⁻ p in u ×ˢ Set.univ, κ₁ p.2 s ∂(((P.map π₁).map π₂) ⊗ₘ κ₂) := by
          symm; simpa using Measure.setLIntegral_compProd hmeas hu MeasurableSet.univ
    _ = ∫⁻ p in u ×ˢ Set.univ, κ₁ p.2 s ∂((P.map π₁).map (fun y ↦ (π₂ y, y))) := by
          rw [h₂.compProd_eq]
    _ = ∫⁻ y in (fun y ↦ (π₂ y, y)) ⁻¹' (u ×ˢ Set.univ), κ₁ y s ∂(P.map π₁) :=
          setLIntegral_map (hu.prod MeasurableSet.univ) hmeas (h₂.measurable.prodMk measurable_id)
    _ = ∫⁻ y in π₂ ⁻¹' u, κ₁ y s ∂(P.map π₁) := by
          have hpre : (fun y : Y ↦ (π₂ y, y)) ⁻¹' (u ×ˢ Set.univ) = π₂ ⁻¹' u := by ext y; simp
          rw [hpre]
    _ = P ((π₂ ∘ π₁) ⁻¹' u ∩ s) :=
          (isRegularConditionalKernel_iff_setLIntegral.mp h₁).2.2 s (π₂ ⁻¹' u) hs
            (h₂.measurable hu)

end RegularConditionalKernel

/-! ### 2. Disintegration, Fubini, Doob–Dynkin Bridge, and Conditional Expectation -/

section DisintegrationFubini

variable {X Y W E : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  [mW : MeasurableSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Kernel conditional expectation `y ↦ ∫ x, Z x ∂(κ y)` with respect to `κ : Kernel Y X`. -/
noncomputable def kernelCondExp (κ : Kernel Y X) (Z : X → E) (y : Y) : E :=
  ∫ x, Z x ∂(κ y)

/-- Definitional equality for `kernelCondExp`. -/
theorem kernelCondExp_def (κ : Kernel Y X) (Z : X → E) :
    kernelCondExp κ Z = fun y ↦ ∫ x, Z x ∂(κ y) := by rfl

/-- Evaluation formula for `kernelCondExp`. -/
@[simp]
theorem kernelCondExp_apply (κ : Kernel Y X) (Z : X → E) (y : Y) :
    kernelCondExp κ Z y = ∫ x, Z x ∂(κ y) := by rfl

/-- Strong measurability of `kernelCondExp κ Z` for strongly measurable `Z`. -/
theorem stronglyMeasurable_kernelCondExp {κ : Kernel Y X}
    {Z : X → E} (hZ : StronglyMeasurable Z) :
    StronglyMeasurable (kernelCondExp κ Z) :=
  hZ.integral_kernel

/-- A.e. strong measurability of `kernelCondExp κ Z` under `P.map π`. -/
theorem aestronglyMeasurable_kernelCondExp {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → E} (hZ : AEStronglyMeasurable Z P) :
    AEStronglyMeasurable (kernelCondExp κ Z) (P.map π) := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hmk : AEStronglyMeasurable Z ((κ ∘ₖ Kernel.const Unit (P.map π)) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, h.comp_map_eq]; exact hZ
  simpa [kernelCondExp_def] using hmk.integral_kernel_comp

omit [NormedSpace ℝ E] in
/-- Almost-everywhere fiberwise integrability of `Z` under a regular conditional kernel. -/
theorem ae_integrable_of_isRegularConditionalKernel {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → E} (hZ : Integrable Z P) :
    ∀ᵐ y ∂(P.map π), Integrable Z (κ y) := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  exact Measure.ae_integrable_of_integrable_comp (h.comp_map_eq.symm ▸ hZ)

/-- Integrability of `kernelCondExp κ Z` with respect to `P.map π`. -/
theorem integrable_kernelCondExp {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → E} (hZ : Integrable Z P) :
    Integrable (kernelCondExp κ Z) (P.map π) := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hZ' : Integrable Z ((κ ∘ₖ Kernel.const Unit (P.map π)) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, h.comp_map_eq]; exact hZ
  simpa [kernelCondExp_def] using hZ'.integral_comp

/-- Disintegration formula for Lebesgue integrals of measurable nonnegative functions. -/
theorem disintegration_lintegral_eq {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂P = ∫⁻ y, (∫⁻ x, f x ∂(κ y)) ∂(P.map π) := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  calc ∫⁻ x, f x ∂P
      = ∫⁻ p, f p.2 ∂(P.map (fun x ↦ (π x, x))) :=
          (lintegral_map (hf.comp measurable_snd) (h.measurable.prodMk measurable_id)).symm
    _ = ∫⁻ p, f p.2 ∂((P.map π) ⊗ₘ κ) := by rw [h.compProd_eq]
    _ = ∫⁻ y, (∫⁻ x, f x ∂(κ y)) ∂(P.map π) := Measure.lintegral_compProd (hf.comp measurable_snd)

/-- Disintegration / Fubini formula for Bochner integrals of integrable Banach-space functions. -/
theorem disintegration_fubini_eq {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → E} (hZ : Integrable Z P) :
    ∫ x, Z x ∂P = ∫ y, kernelCondExp κ Z y ∂(P.map π) := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hZprod : Integrable (fun p : Y × X ↦ Z p.2) ((P.map π) ⊗ₘ κ) := by
    rw [h.compProd_eq]; exact hZ.comp_snd_map_prodMk h.measurable.aemeasurable
  calc ∫ x, Z x ∂P
      = ∫ p, Z p.2 ∂(P.map (fun x ↦ (π x, x))) :=
          (integral_map (h.measurable.prodMk measurable_id).aemeasurable
            (h.compProd_eq ▸ hZprod.aestronglyMeasurable)).symm
    _ = ∫ p, Z p.2 ∂((P.map π) ⊗ₘ κ) := by rw [h.compProd_eq]
    _ = ∫ y, kernelCondExp κ Z y ∂(P.map π) := Measure.integral_compProd hZprod

/-- Disintegration / Fubini formula pulled back to the ambient probability space `(X, P)`. -/
theorem disintegration_fubini_comp_eq {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → E} (hZ : Integrable Z P) :
    ∫ x, Z x ∂P = ∫ x, kernelCondExp κ Z (π x) ∂P := by
  rw [disintegration_fubini_eq h hZ]
  exact integral_map h.measurable.aemeasurable
    (aestronglyMeasurable_kernelCondExp h hZ.aestronglyMeasurable)

/-- Bridge to Mathlib's conditional expectation: `kernelCondExp κ Z ∘ π =ᵐ[P] P[Z | mY.comap π]`. -/
theorem kernelCondExp_comp_ae_eq_condExp [CompleteSpace E] {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → E} (hZ : Integrable Z P) :
    (fun x ↦ kernelCondExp κ Z (π x)) =ᵐ[P] P[Z | mY.comap π] := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hK_asm := aestronglyMeasurable_kernelCondExp h hZ.aestronglyMeasurable
  have hcomp_int : Integrable (fun x ↦ kernelCondExp κ Z (π x)) P :=
    (integrable_kernelCondExp h hZ).comp_measurable h.measurable
  have hcomp_asm : AEStronglyMeasurable[mY.comap π] (fun x ↦ kernelCondExp κ Z (π x)) P :=
    ⟨hK_asm.mk (kernelCondExp κ Z) ∘ π,
      hK_asm.stronglyMeasurable_mk.comp_measurable (comap_measurable π),
      ae_of_ae_map h.measurable.aemeasurable hK_asm.ae_eq_mk⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq h.measurable.comap_le hZ
    (fun _ _ _ ↦ hcomp_int.integrableOn) ?_ hcomp_asm
  rintro _ ⟨t, ht, rfl⟩ _
  have hZprod : Integrable (fun p : Y × X ↦ Z p.2) ((P.map π) ⊗ₘ κ) := by
    rw [h.compProd_eq]; exact hZ.comp_snd_map_prodMk h.measurable.aemeasurable
  calc ∫ x in π ⁻¹' t, kernelCondExp κ Z (π x) ∂P
      = ∫ y in t, kernelCondExp κ Z y ∂(P.map π) :=
          (setIntegral_map ht hK_asm h.measurable.aemeasurable).symm
    _ = ∫ p in t ×ˢ Set.univ, Z p.2 ∂((P.map π) ⊗ₘ κ) := by
          symm; simpa [kernelCondExp_def] using
            Measure.setIntegral_compProd ht MeasurableSet.univ hZprod.integrableOn
    _ = ∫ p in t ×ˢ Set.univ, Z p.2 ∂(P.map (fun x ↦ (π x, x))) := by rw [h.compProd_eq]
    _ = ∫ x in (fun x ↦ (π x, x)) ⁻¹' (t ×ˢ Set.univ), Z x ∂P :=
          setIntegral_map (ht.prod MeasurableSet.univ)
            (h.compProd_eq ▸ hZprod.aestronglyMeasurable)
            (h.measurable.prodMk measurable_id).aemeasurable
    _ = ∫ x in π ⁻¹' t, Z x ∂P := by
          have hpre : (fun x : X ↦ (π x, x)) ⁻¹' (t ×ˢ Set.univ) = π ⁻¹' t := by ext x; simp
          rw [hpre]

/-- Pull-out-what-is-known for scalar-valued factors (general Banach codomain `E`). -/
theorem kernelCondExp_smul_comp_ae {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    (hdiag : MeasurableSet (Set.diagonal Y)) {g : Y → ℝ} {Z : X → E} :
    ∀ᵐ y ∂(P.map π), kernelCondExp κ (fun x ↦ g (π x) • Z x) y = g y • kernelCondExp κ Z y := by
  filter_upwards [h.ae_fiber_concentrated hdiag] with y hy
  simp only [kernelCondExp_apply]
  rw [← integral_smul]
  exact integral_congr_ae (hy.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Pull-out-what-is-known for real-valued random variables. -/
theorem kernelCondExp_mul_comp_ae {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    (hdiag : MeasurableSet (Set.diagonal Y)) {g : Y → ℝ} {Z : X → ℝ} :
    ∀ᵐ y ∂(P.map π), kernelCondExp κ (fun x ↦ g (π x) * Z x) y = g y * kernelCondExp κ Z y :=
  kernelCondExp_smul_comp_ae h hdiag

/-- Doob–Dynkin measurability inclusion for `kernelCondExp κ Z ∘ π`. -/
theorem comap_kernelCondExp_comp_le [MeasurableSpace E] [BorelSpace E]
    {π : X → Y} {κ : Kernel Y X}
    {Z : X → E} (hZ : StronglyMeasurable Z) :
    (inferInstance : MeasurableSpace E).comap (kernelCondExp κ Z ∘ π) ≤ mY.comap π :=
  ((stronglyMeasurable_kernelCondExp hZ).measurable.comp (comap_measurable π)).comap_le

/-- Doob–Dynkin factorization bridge: every `mY.comap π`-measurable function `g : X → ℝ` factors
as `g = h ∘ π` for a measurable `h : Y → ℝ`, with `kernelCondExp κ g =ᵐ[P.map π] h`. -/
theorem exists_doobDynkin_factor_kernelCondExp_ae_eq {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (hκ : IsRegularConditionalKernel P π κ)
    (hdiag : MeasurableSet (Set.diagonal Y)) {g : X → ℝ}
    (hg : (inferInstance : MeasurableSpace ℝ).comap g ≤ mY.comap π) :
    ∃ h : Y → ℝ, Measurable h ∧ g = h ∘ π ∧ kernelCondExp κ g =ᵐ[P.map π] h := by
  have := hκ.isMarkovKernel
  rcases MeasurableSpace.comap_le_comap_iff_exists_measurable_comp.mp hg with ⟨h, hh, rfl⟩
  refine ⟨h, hh, rfl, ?_⟩
  filter_upwards [hκ.ae_fiber_concentrated hdiag] with y hy
  simp only [kernelCondExp_apply, Function.comp_apply]
  rw [integral_congr_ae (hy.mono fun _ hx ↦ by rw [hx]), integral_const, probReal_univ, one_smul]

end DisintegrationFubini

/-! ### 3. Tower Property of Conditional Kernels -/

section TowerProperty

variable {X Y W E : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  [mW : MeasurableSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Tower property for composed regular conditional kernels. -/
theorem towerProperty_conditionalKernel {P : Measure X} [IsProbabilityMeasure P]
    {π₁ : X → Y} {π₂ : Y → W} {κ₁ : Kernel Y X} {κ₂ : Kernel W Y}
    (h₁ : IsRegularConditionalKernel P π₁ κ₁)
    (h₂ : IsRegularConditionalKernel (P.map π₁) π₂ κ₂)
    {Z : X → E} (hZ : Integrable Z P) :
    ∀ᵐ w ∂(P.map (π₂ ∘ π₁)),
      ∫ y, kernelCondExp κ₁ Z y ∂(κ₂ w) = kernelCondExp (κ₁ ∘ₖ κ₂) Z w := by
  have := h₁.isMarkovKernel; have := h₂.isMarkovKernel
  filter_upwards [ae_integrable_of_isRegularConditionalKernel (h₁.comp h₂) hZ] with w hw
  exact (Kernel.integral_comp hw).symm

/-- Tower property against an arbitrary regular conditional kernel `κ₁₂` for `π₂ ∘ π₁`. -/
theorem towerProperty_conditionalKernel_of_isRegular
    [MeasurableSpace.CountableOrCountablyGenerated W X] {P : Measure X} [IsProbabilityMeasure P]
    {π₁ : X → Y} {π₂ : Y → W} {κ₁ : Kernel Y X} {κ₂ : Kernel W Y} {κ₁₂ : Kernel W X}
    (h₁ : IsRegularConditionalKernel P π₁ κ₁)
    (h₂ : IsRegularConditionalKernel (P.map π₁) π₂ κ₂)
    (h₁₂ : IsRegularConditionalKernel P (π₂ ∘ π₁) κ₁₂)
    {Z : X → E} (hZ : Integrable Z P) :
    ∀ᵐ w ∂(P.map (π₂ ∘ π₁)),
      ∫ y, kernelCondExp κ₁ Z y ∂(κ₂ w) = kernelCondExp κ₁₂ Z w := by
  filter_upwards [towerProperty_conditionalKernel h₁ h₂ hZ, (h₁.comp h₂).ae_eq h₁₂] with w hw hκw
  rw [hw, kernelCondExp_apply, kernelCondExp_apply, hκw]

end TowerProperty

/-! ### 4. Conditional Jensen Inequality and Rao–Blackwell Convex Risk Reduction -/

section ConditionalJensen

variable {X Y E : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
/-- Pointwise conditional Jensen inequality for any Markov kernel `κ`. -/
theorem conditionalJensen_kernel_pointwise {κ : Kernel Y X} [IsMarkovKernel κ]
    {s : Set E} {φ : E → ℝ} {Z : X → E}
    (hφ : ConvexOn ℝ s φ) (hcont : ContinuousOn φ s) (hs : IsClosed s)
    {y : Y} (hmem : ∀ᵐ x ∂(κ y), Z x ∈ s)
    (hZ : Integrable Z (κ y)) (hφZ : Integrable (φ ∘ Z) (κ y)) :
    φ (kernelCondExp κ Z y) ≤ kernelCondExp κ (φ ∘ Z) y :=
  hφ.map_integral_le hcont hs hmem hZ hφZ

/-- Almost-everywhere conditional Jensen inequality for a regular conditional kernel. -/
theorem conditionalJensen_kernel_le {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {s : Set E} {φ : E → ℝ} {Z : X → E}
    (hφ : ConvexOn ℝ s φ) (hcont : ContinuousOn φ s) (hs : IsClosed s)
    (hmem : ∀ᵐ x ∂P, Z x ∈ s) (hZ : Integrable Z P) (hφZ : Integrable (φ ∘ Z) P) :
    ∀ᵐ y ∂(P.map π), φ (kernelCondExp κ Z y) ≤ kernelCondExp κ (φ ∘ Z) y := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hmem_ae : ∀ᵐ y ∂(P.map π), ∀ᵐ x ∂(κ y), Z x ∈ s :=
    Measure.ae_ae_of_ae_comp (h.comp_map_eq.symm ▸ hmem)
  filter_upwards [hmem_ae, ae_integrable_of_isRegularConditionalKernel h hZ,
    ae_integrable_of_isRegularConditionalKernel h hφZ] with y hym hyZ hyφZ
  exact conditionalJensen_kernel_pointwise hφ hcont hs hym hyZ hyφZ

/-- Rao–Blackwell convex risk reduction under a regular conditional kernel. -/
theorem raoBlackwell_convexRisk_le {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {s : Set E} {φ : E → ℝ} {Z : X → E}
    (hφ : ConvexOn ℝ s φ) (hcont : ContinuousOn φ s) (hs : IsClosed s)
    (hmem : ∀ᵐ x ∂P, Z x ∈ s) (hZ : Integrable Z P) (hφZ : Integrable (φ ∘ Z) P)
    (hφE : Integrable (fun y ↦ φ (kernelCondExp κ Z y)) (P.map π)) :
    ∫ y, φ (kernelCondExp κ Z y) ∂(P.map π) ≤ ∫ x, φ (Z x) ∂P := by
  change ∫ y, φ (kernelCondExp κ Z y) ∂(P.map π) ≤ ∫ x, (φ ∘ Z) x ∂P
  rw [disintegration_fubini_eq h hφZ]
  exact integral_mono_ae hφE (integrable_kernelCondExp h hφZ)
    (conditionalJensen_kernel_le h hφ hcont hs hmem hZ hφZ)

end ConditionalJensen

/-! ### 5. Law of Total Covariance, Eve's Law, and Rao–Blackwell Variance / MSE Reduction -/

section ConditionalVarianceEveLaw

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
/-- Kernel conditional variance `y ↦ Var[Z; κ y]`. -/
noncomputable def kernelCondVar (κ : Kernel Y X) (Z : X → ℝ) (y : Y) : ℝ :=
  ProbabilityTheory.variance Z (κ y)

/-- Definitional equality for `kernelCondVar`. -/
theorem kernelCondVar_def (κ : Kernel Y X) (Z : X → ℝ) :
    kernelCondVar κ Z = fun y ↦ ProbabilityTheory.variance Z (κ y) := by rfl

/-- Evaluation formula for `kernelCondVar`. -/
@[simp]
theorem kernelCondVar_apply (κ : Kernel Y X) (Z : X → ℝ) (y : Y) :
    kernelCondVar κ Z y = ProbabilityTheory.variance Z (κ y) := by rfl

/-- Kernel conditional covariance `y ↦ cov[Z, W; κ y]`. -/
noncomputable def kernelCondCov (κ : Kernel Y X) (Z W : X → ℝ) (y : Y) : ℝ :=
  ProbabilityTheory.covariance Z W (κ y)

/-- Definitional equality for `kernelCondCov`. -/
theorem kernelCondCov_def (κ : Kernel Y X) (Z W : X → ℝ) :
    kernelCondCov κ Z W = fun y ↦ ProbabilityTheory.covariance Z W (κ y) := by rfl

/-- Evaluation formula for `kernelCondCov`. -/
@[simp]
theorem kernelCondCov_apply (κ : Kernel Y X) (Z W : X → ℝ) (y : Y) :
    kernelCondCov κ Z W y = ProbabilityTheory.covariance Z W (κ y) := by rfl

/-- Kernel conditional variance is pointwise nonnegative. -/
theorem kernelCondVar_nonneg (κ : Kernel Y X) (Z : X → ℝ) (y : Y) :
    0 ≤ kernelCondVar κ Z y :=
  variance_nonneg Z (κ y)

/-- Self-covariance agrees with variance under a.e. measurability. -/
theorem kernelCondCov_self {κ : Kernel Y X} {Z : X → ℝ} {y : Y} (hZ : AEMeasurable Z (κ y)) :
    kernelCondCov κ Z Z y = kernelCondVar κ Z y :=
  covariance_self hZ

private lemma ae_memLp_two_of_isRegular {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → ℝ} (hZ : MemLp Z 2 P) :
    ∀ᵐ y ∂(P.map π), MemLp Z 2 (κ y) := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hasm_comp : AEStronglyMeasurable Z ((κ ∘ₖ Kernel.const Unit (P.map π)) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, h.comp_map_eq]; exact hZ.aestronglyMeasurable
  filter_upwards [show ∀ᵐ y ∂(P.map π), AEStronglyMeasurable Z (κ y) by simpa using hasm_comp.comp,
    ae_integrable_of_isRegularConditionalKernel h hZ.integrable_sq] with y hyasm hysq
  exact (memLp_two_iff_integrable_sq hyasm).mpr hysq

/-- Square-integrability is preserved by `kernelCondExp` (`L²` contraction). -/
theorem memLp_two_kernelCondExp {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → ℝ} (hZ : MemLp Z 2 P) :
    MemLp (kernelCondExp κ Z) 2 (P.map π) := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hasm := aestronglyMeasurable_kernelCondExp h hZ.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hasm]
  have hjensen : ∀ᵐ y ∂(P.map π),
      kernelCondExp κ Z y ^ 2 ≤ kernelCondExp κ (fun x ↦ Z x ^ 2) y :=
    conditionalJensen_kernel_le h even_two.convexOn_pow (continuous_pow 2).continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      (hZ.integrable one_le_two) hZ.integrable_sq
  refine Integrable.mono' (integrable_kernelCondExp h hZ.integrable_sq) (hasm.pow 2) ?_
  filter_upwards [hjensen] with y hy
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- Law of total covariance for a regular conditional kernel. -/
theorem lawOfTotalCovariance {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z W : X → ℝ} (hZ : MemLp Z 2 P) (hW : MemLp W 2 P) :
    cov[Z, W; P] =
      (∫ y, kernelCondCov κ Z W y ∂(P.map π)) +
        cov[kernelCondExp κ Z, kernelCondExp κ W; P.map π] := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hEZ := memLp_two_kernelCondExp h hZ
  have hEW := memLp_two_kernelCondExp h hW
  have hZW : Integrable (Z * W) P := hZ.integrable_mul hW
  have hprodE : Integrable (fun y ↦ kernelCondExp κ Z y * kernelCondExp κ W y) (P.map π) :=
    hEZ.integrable_mul hEW
  have hcov_ae :
      kernelCondCov κ Z W =ᵐ[P.map π]
        fun y ↦ kernelCondExp κ (Z * W) y - kernelCondExp κ Z y * kernelCondExp κ W y := by
    filter_upwards [ae_memLp_two_of_isRegular h hZ, ae_memLp_two_of_isRegular h hW] with y hyZ hyW
    simpa [kernelCondCov_apply, kernelCondExp_apply] using covariance_eq_sub hyZ hyW
  have hint_cov :
      ∫ y, kernelCondCov κ Z W y ∂(P.map π) =
        (∫ x, (Z * W) x ∂P) - ∫ y, (kernelCondExp κ Z * kernelCondExp κ W) y ∂(P.map π) := by
    rw [integral_congr_ae hcov_ae, integral_sub (integrable_kernelCondExp h hZW) hprodE,
      disintegration_fubini_eq h hZW]; rfl
  rw [hint_cov, covariance_eq_sub hZ hW, covariance_eq_sub hEZ hEW,
    ← disintegration_fubini_eq h (hZ.integrable one_le_two),
    ← disintegration_fubini_eq h (hW.integrable one_le_two)]
  ring

/-- Eve's law (law of total variance). -/
theorem conditionalVariance_eveLaw {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → ℝ} (hZ : MemLp Z 2 P) :
    Var[Z; P] =
      (∫ y, kernelCondVar κ Z y ∂(P.map π)) + Var[kernelCondExp κ Z; P.map π] := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hEZ := memLp_two_kernelCondExp h hZ
  have hcov_eq : (fun y ↦ kernelCondCov κ Z Z y) =ᵐ[P.map π] fun y ↦ kernelCondVar κ Z y := by
    filter_upwards [ae_memLp_two_of_isRegular h hZ] with y hy
    exact kernelCondCov_self hy.aestronglyMeasurable.aemeasurable
  have htot := lawOfTotalCovariance h hZ hZ
  rw [covariance_self hZ.aestronglyMeasurable.aemeasurable,
    covariance_self hEZ.aestronglyMeasurable.aemeasurable,
    integral_congr_ae hcov_eq] at htot
  exact htot

/-- Rao–Blackwell variance reduction: `Var[kernelCondExp κ Z; P.map π] ≤ Var[Z; P]`. -/
theorem variance_kernelCondExp_le {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → ℝ} (hZ : MemLp Z 2 P) :
    Var[kernelCondExp κ Z; P.map π] ≤ Var[Z; P] := by
  rw [conditionalVariance_eveLaw h hZ]
  have hnn : 0 ≤ ∫ y, kernelCondVar κ Z y ∂(P.map π) :=
    integral_nonneg fun y ↦ kernelCondVar_nonneg κ Z y
  linarith

/-- Expected conditional variance is bounded above by the total variance. -/
theorem integral_kernelCondVar_le {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → ℝ} (hZ : MemLp Z 2 P) :
    ∫ y, kernelCondVar κ Z y ∂(P.map π) ≤ Var[Z; P] := by
  rw [conditionalVariance_eveLaw h hZ]
  linarith [variance_nonneg (kernelCondExp κ Z) (P.map π)]

/-- Rao–Blackwell mean squared error decomposition around any target `θ : ℝ`. -/
theorem raoBlackwell_mse_eq {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → ℝ} (hZ : MemLp Z 2 P) (θ : ℝ) :
    ∫ x, (Z x - θ) ^ 2 ∂P =
      (∫ y, kernelCondVar κ Z y ∂(P.map π)) + ∫ y, (kernelCondExp κ Z y - θ) ^ 2 ∂(P.map π) := by
  have := h.isMarkovKernel; have := isProbMap (P := P) h.measurable
  have hEZ := memLp_two_kernelCondExp h hZ
  have hE_eq : ∫ y, (kernelCondExp κ Z y - θ) ∂(P.map π) = ∫ x, (Z x - θ) ∂P := by
    rw [integral_sub (hEZ.integrable one_le_two) (integrable_const θ),
      integral_sub (hZ.integrable one_le_two) (integrable_const θ),
      integral_const, integral_const, probReal_univ, probReal_univ,
      disintegration_fubini_eq h (hZ.integrable one_le_two)]
  have hZsub : MemLp (fun x ↦ Z x - θ) 2 P := hZ.sub (memLp_const θ)
  have hEZsub : MemLp (fun y ↦ kernelCondExp κ Z y - θ) 2 (P.map π) := hEZ.sub (memLp_const θ)
  have hvarZ : Var[Z; P] = (∫ x, (Z x - θ) ^ 2 ∂P) - (∫ x, (Z x - θ) ∂P) ^ 2 := by
    have h1 := variance_eq_sub hZsub
    rw [variance_sub_const hZ.aestronglyMeasurable θ] at h1
    simpa [Pi.pow_apply] using h1
  have hvarEZ : Var[kernelCondExp κ Z; P.map π] =
      (∫ y, (kernelCondExp κ Z y - θ) ^ 2 ∂(P.map π)) -
        (∫ y, (kernelCondExp κ Z y - θ) ∂(P.map π)) ^ 2 := by
    have h1 := variance_eq_sub hEZsub
    rw [variance_sub_const hEZ.aestronglyMeasurable θ] at h1
    simpa [Pi.pow_apply] using h1
  have heve := conditionalVariance_eveLaw h hZ
  rw [hvarZ, hvarEZ, hE_eq] at heve
  linarith

/-- Rao–Blackwell mean squared error reduction for any target `θ : ℝ`. -/
theorem raoBlackwell_mse_le {P : Measure X} [IsProbabilityMeasure P]
    {π : X → Y} {κ : Kernel Y X} (h : IsRegularConditionalKernel P π κ)
    {Z : X → ℝ} (hZ : MemLp Z 2 P) (θ : ℝ) :
    ∫ y, (kernelCondExp κ Z y - θ) ^ 2 ∂(P.map π) ≤ ∫ x, (Z x - θ) ^ 2 ∂P := by
  rw [raoBlackwell_mse_eq h hZ θ]
  have hnn : 0 ≤ ∫ y, kernelCondVar κ Z y ∂(P.map π) :=
    integral_nonneg fun y ↦ kernelCondVar_nonneg κ Z y
  linarith

end ConditionalVarianceEveLaw

/-! ### 6. Conditional Independence Factorizations and Dawid Graphoid Axioms -/

section ConditionalIndependenceGraphoid

variable {Ω α β γ δ : Type*} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
  [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ] [mδ : MeasurableSpace δ]
/-- Product-kernel conditional independence: `X` and `Y` are conditionally independent given `Z`
with Markov conditional kernels `κX` and `κY` when `(X, Y)` has conditional distribution
`κX ×ₖ κY` given `Z`. -/
def KernelCondIndep (P : Measure Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (κX : Kernel γ α) (κY : Kernel γ β) : Prop :=
  IsMarkovKernel κX ∧ IsMarkovKernel κY ∧
    HasCondDistrib (fun ω ↦ (X ω, Y ω)) Z (κX ×ₖ κY) P

/-- Definitional equality for `KernelCondIndep`. -/
theorem kernelCondIndep_def (P : Measure Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (κX : Kernel γ α) (κY : Kernel γ β) :
    KernelCondIndep P X Y Z κX κY =
      (IsMarkovKernel κX ∧ IsMarkovKernel κY ∧
        HasCondDistrib (fun ω ↦ (X ω, Y ω)) Z (κX ×ₖ κY) P) := by rfl

/-- Characterization of `KernelCondIndep`. -/
@[grind =]
theorem kernelCondIndep_iff {P : Measure Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {κX : Kernel γ α} {κY : Kernel γ β} :
    KernelCondIndep P X Y Z κX κY ↔
      IsMarkovKernel κX ∧ IsMarkovKernel κY ∧
        HasCondDistrib (fun ω ↦ (X ω, Y ω)) Z (κX ×ₖ κY) P := by rfl

/-- Marginal conditional distribution of `X` given `Z` extracted from `KernelCondIndep`. -/
theorem KernelCondIndep.hasCondDistrib_left {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {κX : Kernel γ α} {κY : Kernel γ β}
    (h : KernelCondIndep P X Y Z κX κY) : HasCondDistrib X Z κX P := by
  have := h.1; have := h.2.1
  simpa [Kernel.fst_prod] using h.2.2.fst

/-- Marginal conditional distribution of `Y` given `Z` extracted from `KernelCondIndep`. -/
theorem KernelCondIndep.hasCondDistrib_right {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {κX : Kernel γ α} {κY : Kernel γ β}
    (h : KernelCondIndep P X Y Z κX κY) : HasCondDistrib Y Z κY P := by
  have := h.1; have := h.2.1
  simpa [Kernel.snd_prod] using h.2.2.snd

/-- Symmetry of product-kernel conditional independence. -/
theorem KernelCondIndep.symm {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {κX : Kernel γ α} {κY : Kernel γ β}
    (h : KernelCondIndep P X Y Z κX κY) : KernelCondIndep P Y X Z κY κX := by
  have := h.1; have := h.2.1
  refine ⟨h.2.1, h.1, ?_⟩
  simpa [Function.comp_def, Kernel.map_prod_swap] using h.2.2.comp_left measurable_swap

private lemma condExp_indicator_preimage_of_hasCondDistrib {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Z : Ω → γ} {κ : Kernel γ α} [IsMarkovKernel κ]
    (hX : Measurable X) (hZ : Measurable Z) (hκ : HasCondDistrib X Z κ P)
    {s : Set α} (hs : MeasurableSet s) :
    P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mγ.comap Z] =ᵐ[P]
      fun ω ↦ (κ (Z ω)).real s := by
  have := isProbMap (P := P) hZ
  have hκ_meas : Measurable (fun z : γ ↦ (κ z).real s) :=
    (Kernel.measurable_coe κ hs).ennreal_toReal
  have hcomp_int : Integrable (fun ω ↦ (κ (Z ω)).real s) P :=
    (Kernel.IsMarkovKernel.integrable (P.map Z) κ hs).comp_measurable hZ
  have hcomp_asm : AEStronglyMeasurable[mγ.comap Z] (fun ω ↦ (κ (Z ω)).real s) P :=
    (hκ_meas.comp (comap_measurable Z)).stronglyMeasurable.aestronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le
    ((integrable_const (1 : ℝ)).indicator (hX hs))
    (fun _ _ _ ↦ hcomp_int.integrableOn) ?_ hcomp_asm).symm
  rintro _ ⟨u, hu, rfl⟩ _
  have hset_l : ∫ ω in Z ⁻¹' u, (κ (Z ω)).real s ∂P = ((P.map Z) ⊗ₘ κ).real (u ×ˢ s) := by
    rw [← setIntegral_map hu hκ_meas.aestronglyMeasurable hZ.aemeasurable,
      Measure.real, Measure.compProd_apply_prod hu hs]
    simp_rw [Measure.real]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      hκ_meas.aestronglyMeasurable.restrict]
    congr 1
    exact setLIntegral_congr_fun hu fun z _ ↦ ENNReal.ofReal_toReal (measure_ne_top (κ z) s)
  have hset_r : ∫ ω in Z ⁻¹' u, (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      P.real (Z ⁻¹' u ∩ X ⁻¹' s) := by
    rw [integral_indicator (hX hs), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.real, Measure.restrict_apply (hX hs), Set.inter_comm]
  rw [hset_l, hset_r, Measure.real, Measure.real, ← hκ.map_eq,
    Measure.map_apply (hZ.prodMk hX) (hu.prod hs)]
  rfl

/-- Equivalence (a) of conditional independence: given `HasCondDistrib Y Z κY P`,
`KernelCondIndep P X Y Z κX κY` holds iff `X` given `(Y, Z)` has conditional distribution
`κX.comap Prod.snd measurable_snd`. -/
theorem kernelCondIndep_iff_hasCondDistrib_comap_snd {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {κX : Kernel γ α} {κY : Kernel γ β}
    [IsMarkovKernel κX] [IsMarkovKernel κY]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hYκ : HasCondDistrib Y Z κY P) :
    KernelCondIndep P X Y Z κX κY ↔
      HasCondDistrib (m𝓧 := mβ.prod mγ) X (fun ω ↦ (Y ω, Z ω))
        (κX.comap (mγ := mβ.prod mγ) Prod.snd measurable_snd) P := by
  have := isProbMap (P := P) hZ
  have := isProbMap (P := P) (hY.prodMk hZ)
  have hrect_eq : ∀ (s : Set α) (t : Set β) (u : Set γ),
      MeasurableSet s → MeasurableSet t → MeasurableSet u →
      ((P.map (fun ω ↦ (Y ω, Z ω))) ⊗ₘ
          (κX.comap (mγ := mβ.prod mγ) Prod.snd measurable_snd)) ((t ×ˢ u) ×ˢ s) =
        ((P.map Z) ⊗ₘ (κX ×ₖ κY)) (u ×ˢ (s ×ˢ t)) := by
    intro s t u hs ht hu
    rw [Measure.compProd_apply_prod (ht.prod hu) hs, Measure.compProd_apply_prod hu (hs.prod ht)]
    have hsw : P.map (fun ω ↦ (Y ω, Z ω)) = (P.map (fun ω ↦ (Z ω, Y ω))).map Prod.swap := by
      rw [Measure.map_map measurable_swap (hZ.prodMk hY)]; rfl
    have hmeas1 :
        Measurable (fun p : β × γ ↦ (κX.comap (mγ := mβ.prod mγ) Prod.snd measurable_snd) p s) :=
      Kernel.measurable_coe _ hs
    have hmeas2 : Measurable (fun q : γ × β ↦ κX q.1 s) :=
      (Kernel.measurable_coe κX hs).comp measurable_fst
    calc ∫⁻ p in t ×ˢ u, (κX.comap (mγ := mβ.prod mγ) Prod.snd measurable_snd) p s
            ∂(P.map (fun ω ↦ (Y ω, Z ω)))
        = ∫⁻ p in t ×ˢ u, (κX.comap (mγ := mβ.prod mγ) Prod.snd measurable_snd) p s
            ∂((P.map (fun ω ↦ (Z ω, Y ω))).map Prod.swap) := by rw [hsw]
      _ = ∫⁻ q in u ×ˢ t, κX q.1 s ∂(P.map (fun ω ↦ (Z ω, Y ω))) := by
            rw [setLIntegral_map (ht.prod hu) hmeas1 measurable_swap]
            have hpre : Prod.swap ⁻¹' (t ×ˢ u) = u ×ˢ t := by ext ⟨z, y⟩; simp
            rw [hpre]; rfl
      _ = ∫⁻ q in u ×ˢ t, κX q.1 s ∂((P.map Z) ⊗ₘ κY) := by rw [hYκ.map_eq]
      _ = ∫⁻ z in u, ∫⁻ _ in t, κX z s ∂(κY z) ∂(P.map Z) :=
            Measure.setLIntegral_compProd hmeas2 hu ht
      _ = ∫⁻ z in u, (κX ×ₖ κY) z (s ×ˢ t) ∂(P.map Z) :=
            setLIntegral_congr_fun hu fun z _ ↦ by rw [setLIntegral_const, Kernel.prod_apply_prod]
  constructor
  · intro h
    refine ⟨((hY.prodMk hZ).prodMk hX).aemeasurable, ?_⟩
    symm
    refine Measure.ext_prod₃_iff'.mpr fun {t u s} ht hu hs ↦ ?_
    rw [hrect_eq s t u hs ht hu, ← h.2.2.map_eq,
      Measure.map_apply (hZ.prodMk (hX.prodMk hY)) (hu.prod (hs.prod ht)),
      Measure.map_apply ((hY.prodMk hZ).prodMk hX) ((ht.prod hu).prod hs)]
    congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_prod]; tauto
  · intro h
    refine ⟨inferInstance, inferInstance, (hZ.prodMk (hX.prodMk hY)).aemeasurable, ?_⟩
    symm
    refine Measure.ext_prod₃ fun {u s t} hu hs ht ↦ ?_
    rw [← hrect_eq s t u hs ht hu, ← h.map_eq,
      Measure.map_apply ((hY.prodMk hZ).prodMk hX) ((ht.prod hu).prod hs),
      Measure.map_apply (hZ.prodMk (hX.prodMk hY)) (hu.prod (hs.prod ht))]
    congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_prod]; tauto

/-- Equivalence (b) of conditional independence: given marginal conditional kernels `κX` and `κY`,
`KernelCondIndep P X Y Z κX κY` is equivalent to `SubsigmaCondIndep` of the generated
`σ`-algebras. -/
theorem kernelCondIndep_iff_subsigmaCondIndep {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {κX : Kernel γ α} {κY : Kernel γ β}
    [IsMarkovKernel κX] [IsMarkovKernel κY]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXκ : HasCondDistrib X Z κX P) (hYκ : HasCondDistrib Y Z κY P) :
    KernelCondIndep P X Y Z κX κY ↔
      SubsigmaCondIndep (mγ.comap Z) (mα.comap X) (mβ.comap Y) P := by
  have := isProbMap (P := P) hZ
  constructor
  · intro h
    rw [subsigmaCondIndep_iff]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have h1 := condExp_indicator_preimage_of_hasCondDistrib hX hZ hXκ hs
    have h2 := condExp_indicator_preimage_of_hasCondDistrib hY hZ hYκ ht
    have h12 := condExp_indicator_preimage_of_hasCondDistrib (hX.prodMk hY) hZ h.2.2 (hs.prod ht)
    change P[(X ⁻¹' s ∩ Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mγ.comap Z] =ᵐ[P] _ at h12
    filter_upwards [h1, h2, h12] with ω hω1 hω2 hω12
    simp only [Pi.mul_apply, hω1, hω2, hω12, Measure.real, Kernel.prod_apply_prod,
      ENNReal.toReal_mul]
  · intro hsub
    refine ⟨inferInstance, inferInstance, (hZ.prodMk (hX.prodMk hY)).aemeasurable, ?_⟩
    symm
    refine Measure.ext_prod₃ fun {u s t} hu hs ht ↦ ?_
    have h1 := condExp_indicator_preimage_of_hasCondDistrib hX hZ hXκ hs
    have h2 := condExp_indicator_preimage_of_hasCondDistrib hY hZ hYκ ht
    have hprod_ae :
        P[(X ⁻¹' s ∩ Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mγ.comap Z] =ᵐ[P]
          fun ω ↦ (κX (Z ω)).real s * (κY (Z ω)).real t := by
      filter_upwards [hsub ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩, h1, h2] with ω hω hω1 hω2
      simpa [Pi.mul_apply, hω1, hω2] using hω
    have hmeas_prod : Measurable (fun z : γ ↦ (κX z).real s * (κY z).real t) :=
      (Kernel.measurable_coe κX hs).ennreal_toReal.mul (Kernel.measurable_coe κY ht).ennreal_toReal
    have hmap_int :
        ∫ z in u, (κX z).real s * (κY z).real t ∂(P.map Z) =
          P.real (Z ⁻¹' u ∩ (X ⁻¹' s ∩ Y ⁻¹' t)) := by
      rw [setIntegral_map hu hmeas_prod.aestronglyMeasurable hZ.aemeasurable]
      calc ∫ ω in Z ⁻¹' u, (κX (Z ω)).real s * (κY (Z ω)).real t ∂P
          = ∫ ω in Z ⁻¹' u,
              P[(X ⁻¹' s ∩ Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mγ.comap Z] ω ∂P :=
              setIntegral_congr_ae (hZ hu) (hprod_ae.symm.mono fun _ hω _ ↦ hω)
        _ = ∫ ω in Z ⁻¹' u, (X ⁻¹' s ∩ Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
              setIntegral_condExp hZ.comap_le
                ((integrable_const (1 : ℝ)).indicator ((hX hs).inter (hY ht))) ⟨u, hu, rfl⟩
        _ = P.real (Z ⁻¹' u ∩ (X ⁻¹' s ∩ Y ⁻¹' t)) := by
              rw [integral_indicator ((hX hs).inter (hY ht)), setIntegral_const, smul_eq_mul,
                mul_one, Measure.real, Measure.real, Measure.restrict_apply ((hX hs).inter (hY ht)),
                Set.inter_comm]
    have hreal_eq :
        (((P.map Z) ⊗ₘ (κX ×ₖ κY)) (u ×ˢ (s ×ˢ t))).toReal =
          (P.map (fun ω ↦ (Z ω, (X ω, Y ω))) (u ×ˢ (s ×ˢ t))).toReal := by
      rw [Measure.compProd_apply_prod hu (hs.prod ht),
        Measure.map_apply (hZ.prodMk (hX.prodMk hY)) (hu.prod (hs.prod ht))]
      change (∫⁻ z in u, (κX ×ₖ κY) z (s ×ˢ t) ∂(P.map Z)).toReal =
        P.real (Z ⁻¹' u ∩ (X ⁻¹' s ∩ Y ⁻¹' t))
      rw [← hmap_int]
      simp_rw [Measure.real]
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        hmeas_prod.aestronglyMeasurable.restrict]
      congr 1
      refine setLIntegral_congr_fun hu fun z _ ↦ ?_
      rw [Kernel.prod_apply_prod, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top (κX z) s),
        ENNReal.ofReal_toReal (measure_ne_top (κY z) t)]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq

/-- Unconditional standard-Borel equivalence between `SubsigmaCondIndep` and product-kernel
conditional independence using canonical `condDistrib` kernels. -/
theorem subsigmaCondIndep_iff_kernelCondIndep_condDistrib
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    SubsigmaCondIndep (mγ.comap Z) (mα.comap X) (mβ.comap Y) P ↔
      KernelCondIndep P X Y Z (condDistrib X Z P) (condDistrib Y Z P) := by
  have hXκ : HasCondDistrib X Z (condDistrib X Z P) P :=
    ⟨(hZ.prodMk hX).aemeasurable, (condDistrib_ae_eq_iff_measure_eq_compProd hZ.aemeasurable
      hX.aemeasurable (condDistrib X Z P)).mp Filter.EventuallyEq.rfl⟩
  have hYκ : HasCondDistrib Y Z (condDistrib Y Z P) P :=
    ⟨(hZ.prodMk hY).aemeasurable, (condDistrib_ae_eq_iff_measure_eq_compProd hZ.aemeasurable
      hY.aemeasurable (condDistrib Y Z P)).mp Filter.EventuallyEq.rfl⟩
  exact (kernelCondIndep_iff_subsigmaCondIndep hX hY hZ hXκ hYκ).symm

/-- Decomposition axiom (Dawid) for product-kernel conditional independence. -/
theorem KernelCondIndep.decomp_right {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ}
    {κX : Kernel γ α} {κYW : Kernel γ (β × δ)}
    (h : KernelCondIndep P X (fun ω ↦ (Y ω, W ω)) Z κX κYW) :
    KernelCondIndep P X Y Z κX κYW.fst := by
  have := h.1; have := h.2.1
  refine ⟨h.1, inferInstance, ?_⟩
  have hker : (κX ×ₖ κYW).map (Prod.map id Prod.fst) = κX ×ₖ κYW.fst := by
    rw [← Kernel.map_prod_map κX κYW measurable_id measurable_fst, Kernel.map_id, Kernel.fst_eq]
  simpa [Function.comp_def, hker] using h.2.2.comp_left (measurable_id.prodMap measurable_fst)

/-- Weak union axiom (Dawid) for product-kernel conditional independence. -/
theorem KernelCondIndep.weak_union {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ}
    {κX : Kernel γ α} {κYW : Kernel γ (β × δ)} {κY_WZ : Kernel (δ × γ) β}
    [IsMarkovKernel κY_WZ]
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) (hZ : Measurable Z)
    (h : KernelCondIndep P X (fun ω ↦ (Y ω, W ω)) Z κX κYW)
    (hY_WZ : HasCondDistrib Y (fun ω ↦ (W ω, Z ω)) κY_WZ P) :
    KernelCondIndep P X Y (fun ω ↦ (W ω, Z ω))
      (κX.comap (mγ := mδ.prod mγ) Prod.snd measurable_snd) κY_WZ := by
  have := h.1; have := h.2.1
  have hX_YWZ := (kernelCondIndep_iff_hasCondDistrib_comap_snd hX (hY.prodMk hW) hZ
    h.hasCondDistrib_right).mp h
  have hX_Y_WZ :
      HasCondDistrib (m𝓧 := mβ.prod (mδ.prod mγ)) X (fun ω ↦ (Y ω, (W ω, Z ω)))
        ((κX.comap (mγ := mδ.prod mγ) Prod.snd measurable_snd).comap
          (mγ := mβ.prod (mδ.prod mγ)) Prod.snd measurable_snd) P := by
    have hassoc := hX_YWZ.measurableEquiv_comp_right MeasurableEquiv.prodAssoc
    have hker :
        (κX.comap (mγ := (mβ.prod mδ).prod mγ) Prod.snd measurable_snd).comap
            MeasurableEquiv.prodAssoc.symm MeasurableEquiv.prodAssoc.symm.measurable =
          (κX.comap (mγ := mδ.prod mγ) Prod.snd measurable_snd).comap
            (mγ := mβ.prod (mδ.prod mγ)) Prod.snd measurable_snd := by ext ⟨y, w, z⟩ s; rfl
    rwa [hker] at hassoc
  exact (kernelCondIndep_iff_hasCondDistrib_comap_snd hX hY (hW.prodMk hZ) hY_WZ).mpr hX_Y_WZ

/-- Contraction axiom (Dawid) for product-kernel conditional independence. -/
theorem KernelCondIndep.contraction {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ}
    {κX : Kernel γ α} {κY : Kernel γ β} {κW_YZ : Kernel (β × γ) δ}
    {κYW : Kernel γ (β × δ)} [IsMarkovKernel κYW]
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) (hZ : Measurable Z)
    (h₁ : KernelCondIndep P X Y Z κX κY)
    (h₂ : KernelCondIndep P X W (fun ω ↦ (Y ω, Z ω))
      (κX.comap (mγ := mβ.prod mγ) Prod.snd measurable_snd) κW_YZ)
    (hYW : HasCondDistrib (fun ω ↦ (Y ω, W ω)) Z κYW P) :
    KernelCondIndep P X (fun ω ↦ (Y ω, W ω)) Z κX κYW := by
  have := h₁.1; have := h₁.2.1; have := h₂.2.1
  have hsub₁ := (kernelCondIndep_iff_subsigmaCondIndep hX hY hZ
    h₁.hasCondDistrib_left h₁.hasCondDistrib_right).mp h₁
  have hsub₂ : SubsigmaCondIndep ((mβ.prod mγ).comap (fun ω ↦ (Y ω, Z ω)))
      (mα.comap X) (mδ.comap W) P :=
    (kernelCondIndep_iff_subsigmaCondIndep hX hW (hY.prodMk hZ)
      h₂.hasCondDistrib_left h₂.hasCondDistrib_right).mp h₂
  have hsup_YZ : (mβ.prod mγ).comap (fun ω ↦ (Y ω, Z ω)) = mβ.comap Y ⊔ mγ.comap Z := by
    change (mβ.comap Prod.fst ⊔ mγ.comap Prod.snd).comap (fun ω ↦ (Y ω, Z ω)) = _
    simp [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, Function.comp_def]
  rw [hsup_YZ] at hsub₂
  have hsub_all := SubsigmaCondIndep.sup_right hZ.comap_le hX.comap_le hY.comap_le hW.comap_le
    hsub₁ hsub₂
  have hsup_YW : (mβ.prod mδ).comap (fun ω ↦ (Y ω, W ω)) = mβ.comap Y ⊔ mδ.comap W := by
    change (mβ.comap Prod.fst ⊔ mδ.comap Prod.snd).comap (fun ω ↦ (Y ω, W ω)) = _
    simp [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, Function.comp_def]
  rw [← hsup_YW] at hsub_all
  exact (kernelCondIndep_iff_subsigmaCondIndep hX (hY.prodMk hW) hZ
    h₁.hasCondDistrib_left hYW).mpr hsub_all

/-- Semi-graphoid theorem for measurable families: `blockCondIndep X P` satisfies all five Dawid
semi-graphoid axioms (`ProbabilityTheory.IsSemiGraphoid`). -/
theorem isSemiGraphoid_of_measurableFamily {V : Type*} {ξ : V → Type*}
    [∀ v, MeasurableSpace (ξ v)] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ v, Ω → ξ v} (hX : ∀ v, Measurable (X v)) :
    IsSemiGraphoid (blockCondIndep X P) :=
  isSemiGraphoid_blockCondIndep hX

/-- Graphoid theorem for strictly positive finite configuration distributions:
`configCondIndep hp` satisfies all six graphoid axioms (including Intersection). -/
theorem isGraphoid_of_posConfigDist {V : Type*} [Finite V] {ξ : V → Type*} [∀ v, Finite (ξ v)]
    [Fintype (∀ v, ξ v)] {p : (∀ v, ξ v) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hpos : ∀ x, 0 < p x) :
    IsGraphoid (configCondIndep hp) :=
  isGraphoid_configCondIndep_of_pos hp hpos

end ConditionalIndependenceGraphoid

/-! ### 7. Non-Vacuity and Strict Sharpness Witnesses on `Bool × Bool` -/

section ConcreteWitnesses
/-- Non-degenerate joint probability measure on `Bool × Bool` with masses
`(false, false) ↦ 1/4`, `(false, true) ↦ 1/4`, `(true, false) ↦ 1/8`, `(true, true) ↦ 3/8`. -/
private noncomputable def exampleJointMeasure : Measure (Bool × Bool) :=
  ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, false) +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, true) +
    ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, false) +
    ((3 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, true)

private lemma exampleJointMeasure_apply (s : Set (Bool × Bool)) :
    exampleJointMeasure s =
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (false, false) +
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (false, true) +
        ((1 / 8 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (true, false) +
        ((3 / 8 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (true, true) := by
  simp only [exampleJointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (.of_discrete)]

/-- `exampleJointMeasure` is a probability measure. -/
private theorem isProbabilityMeasure_exampleJointMeasure :
    IsProbabilityMeasure exampleJointMeasure := by
  constructor
  rw [exampleJointMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]
  norm_num

/-- Explicit regular conditional kernel disintegrating `exampleJointMeasure` along `Prod.fst`. -/
private noncomputable def exampleCondKernel : Kernel Bool (Bool × Bool) :=
  Kernel.ofFunOfCountable fun b ↦
    if b then
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, false) +
        ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, true)
    else
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, false) +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, true)

/-- Evaluation of `exampleCondKernel` at `false`. -/
private theorem exampleCondKernel_false :
    exampleCondKernel false =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, false) +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, true) := by rfl

/-- Evaluation of `exampleCondKernel` at `true`. -/
private theorem exampleCondKernel_true :
    exampleCondKernel true =
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, false) +
        ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, true) := by rfl

/-- `exampleCondKernel` is a Markov kernel. -/
private theorem isMarkovKernel_exampleCondKernel : IsMarkovKernel exampleCondKernel := by
  refine ⟨fun b ↦ ⟨?_⟩⟩
  cases b <;>
    simp only [exampleCondKernel_false, exampleCondKernel_true, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one] <;>
    rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj] <;>
    norm_num

/-- The marginal of `exampleJointMeasure` under `Prod.fst` is uniform on `Bool`. -/
private theorem exampleJointMeasure_map_fst :
    exampleJointMeasure.map Prod.fst =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton b), exampleJointMeasure_apply]
  cases b <;>
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator, Set.mem_preimage,
      Set.mem_singleton_iff, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Pi.one_apply,
      mul_one, mul_zero, add_zero, zero_add] <;>
    (rw [← ENNReal.coe_add, ENNReal.coe_inj]; norm_num)

/-- `exampleCondKernel` is a regular conditional kernel for `exampleJointMeasure` along
`Prod.fst`. -/
private theorem isRegularConditionalKernel_example :
    IsRegularConditionalKernel exampleJointMeasure Prod.fst exampleCondKernel := by
  have := isProbabilityMeasure_exampleJointMeasure
  have := isMarkovKernel_exampleCondKernel
  refine ⟨inferInstance, measurable_fst, Measure.ext_of_singleton fun ⟨b, a, c⟩ ↦ ?_⟩
  have hpair : Measurable (fun x : Bool × Bool ↦ (x.1, x)) := measurable_fst.prodMk measurable_id
  rw [Measure.compProd_apply (measurableSet_singleton (b, a, c)),
    Measure.map_apply hpair (measurableSet_singleton (b, a, c)),
    exampleJointMeasure_map_fst, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, exampleJointMeasure_apply]
  cases b <;> cases a <;> cases c <;>
    simp only [exampleCondKernel_false, exampleCondKernel_true, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (.of_discrete),
      Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Bool.false_eq_true,
      Bool.true_eq_false, and_self, and_false, and_true, ↓reduceIte,
      Pi.one_apply, mul_one, mul_zero, add_zero, zero_add] <;>
    (rw [← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj]; push_cast; norm_num)

/-- Indicator observable `Z(b₁, b₂) = 1_{b₂ = true}` on `Bool × Bool`. -/
private def exampleObservable (p : Bool × Bool) : ℝ := if p.2 then 1 else 0

/-- Evaluation of `exampleObservable`. -/
private theorem exampleObservable_apply (p : Bool × Bool) :
    exampleObservable p = if p.2 then 1 else 0 := by rfl

private lemma integral_two_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : ℝ≥0) (x y : α) (f : α → ℝ) :
    ∫ z, f z ∂((a : ℝ≥0∞) • Measure.dirac x + (b : ℝ≥0∞) • Measure.dirac y) =
      (a : ℝ) * f x + (b : ℝ) * f y := by
  have h1 : Integrable f ((a : ℝ≥0∞) • Measure.dirac x) :=
    (integrable_dirac (a := x) (f := f) (by simp)).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable f ((b : ℝ≥0∞) • Measure.dirac y) :=
    (integrable_dirac (a := y) (f := f) (by simp)).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, ENNReal.coe_toReal,
    ENNReal.coe_toReal]

/-- Exact value of `kernelCondExp exampleCondKernel exampleObservable` at `false`. -/
private theorem kernelCondExp_exampleObservable_false :
    kernelCondExp exampleCondKernel exampleObservable false = 1 / 2 := by
  rw [kernelCondExp_apply, exampleCondKernel_false, integral_two_dirac]
  simp [exampleObservable]

/-- Exact value of `kernelCondExp exampleCondKernel exampleObservable` at `true`. -/
private theorem kernelCondExp_exampleObservable_true :
    kernelCondExp exampleCondKernel exampleObservable true = 3 / 4 := by
  rw [kernelCondExp_apply, exampleCondKernel_true, integral_two_dirac]
  simp [exampleObservable]

/-- Sharpness witness for Eve's law: both the expected conditional variance (`7/32`) and the
variance of the conditional expectation (`1/64`) are strictly positive, summing to `15/64`. -/
private theorem eveLaw_strict_positivity_witness :
    0 < ∫ y, kernelCondVar exampleCondKernel exampleObservable y
          ∂(exampleJointMeasure.map Prod.fst) ∧
      0 < Var[kernelCondExp exampleCondKernel exampleObservable;
            exampleJointMeasure.map Prod.fst] := by
  have := isProbabilityMeasure_exampleJointMeasure
  have := isMarkovKernel_exampleCondKernel
  have hvar_f : kernelCondVar exampleCondKernel exampleObservable false = 1 / 4 := by
    rw [kernelCondVar_apply, variance_eq_integral (by fun_prop),
      show (∫ x, exampleObservable x ∂exampleCondKernel false) = 1 / 2 from
        kernelCondExp_exampleObservable_false, exampleCondKernel_false, integral_two_dirac]
    simp only [exampleObservable_apply, Bool.false_eq_true, ↓reduceIte]; push_cast; norm_num
  have hvar_t : kernelCondVar exampleCondKernel exampleObservable true = 3 / 16 := by
    rw [kernelCondVar_apply, variance_eq_integral (by fun_prop),
      show (∫ x, exampleObservable x ∂exampleCondKernel true) = 3 / 4 from
        kernelCondExp_exampleObservable_true, exampleCondKernel_true, integral_two_dirac]
    simp only [exampleObservable_apply, Bool.false_eq_true, ↓reduceIte]; push_cast; norm_num
  have hint_var :
      ∫ y, kernelCondVar exampleCondKernel exampleObservable y
        ∂(exampleJointMeasure.map Prod.fst) = 7 / 32 := by
    rw [exampleJointMeasure_map_fst, integral_two_dirac, hvar_f, hvar_t]; push_cast; norm_num
  have hmean :
      ∫ y, kernelCondExp exampleCondKernel exampleObservable y
        ∂(exampleJointMeasure.map Prod.fst) = 5 / 8 := by
    rw [exampleJointMeasure_map_fst, integral_two_dirac,
      kernelCondExp_exampleObservable_false, kernelCondExp_exampleObservable_true]
    push_cast; norm_num
  have hvar_E :
      Var[kernelCondExp exampleCondKernel exampleObservable;
        exampleJointMeasure.map Prod.fst] = 1 / 64 := by
    rw [variance_eq_integral (by fun_prop), hmean, exampleJointMeasure_map_fst, integral_two_dirac,
      kernelCondExp_exampleObservable_false, kernelCondExp_exampleObservable_true]
    push_cast; norm_num
  rw [hint_var, hvar_E]; constructor <;> norm_num

/-- Strict conditional Jensen gap witness for the strictly convex square function `t ↦ t ^ 2`. -/
private theorem conditionalJensen_strict_gap_witness :
    (kernelCondExp exampleCondKernel exampleObservable false) ^ 2 <
        kernelCondExp exampleCondKernel (fun p ↦ exampleObservable p ^ 2) false ∧
      (kernelCondExp exampleCondKernel exampleObservable true) ^ 2 <
        kernelCondExp exampleCondKernel (fun p ↦ exampleObservable p ^ 2) true := by
  have hsq_f : kernelCondExp exampleCondKernel (fun p ↦ exampleObservable p ^ 2) false = 1 / 2 := by
    rw [kernelCondExp_apply, exampleCondKernel_false, integral_two_dirac]; simp [exampleObservable]
  have hsq_t : kernelCondExp exampleCondKernel (fun p ↦ exampleObservable p ^ 2) true = 3 / 4 := by
    rw [kernelCondExp_apply, exampleCondKernel_true, integral_two_dirac]; simp [exampleObservable]
  rw [kernelCondExp_exampleObservable_false, kernelCondExp_exampleObservable_true, hsq_f, hsq_t]
  constructor <;> norm_num

/-- Fair product probability measure on `Bool × Bool`, with mass `1/4` at each outcome. -/
private noncomputable def exampleProdMeasure : Measure (Bool × Bool) :=
  (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true).prod
    (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true)

/-- Positive conditional independence witness: under `exampleProdMeasure`, `Prod.fst` and
`Prod.snd` satisfy `KernelCondIndep` given `fun _ ↦ ()`. -/
private theorem kernelCondIndep_exampleProdMeasure :
    let μ : Measure Bool :=
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true
    KernelCondIndep exampleProdMeasure Prod.fst Prod.snd (fun _ : Bool × Bool ↦ ())
      (Kernel.const Unit μ) (Kernel.const Unit μ) := by
  intro μ
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]; norm_num
  have : IsProbabilityMeasure exampleProdMeasure := by dsimp [exampleProdMeasure]; infer_instance
  refine ⟨inferInstance, inferInstance, (measurable_const.prodMk measurable_id).aemeasurable, ?_⟩
  have hmapZ : exampleProdMeasure.map (fun _ : Bool × Bool ↦ ()) = Measure.dirac () := by
    rw [Measure.map_const, measure_univ, one_smul]
  rw [hmapZ, Kernel.prod_const, Measure.dirac_unit_compProd_const]; rfl

/-- Negative conditional independence witness: under `exampleJointMeasure`, `Prod.fst` and
`Prod.snd` are not conditionally independent given `fun _ ↦ ()` for any Markov kernels. -/
private theorem not_kernelCondIndep_exampleJointMeasure (κ₁ κ₂ : Kernel Unit Bool) :
    ¬ KernelCondIndep exampleJointMeasure Prod.fst Prod.snd (fun _ : Bool × Bool ↦ ()) κ₁ κ₂ := by
  intro h
  have := isProbabilityMeasure_exampleJointMeasure; have := h.1; have := h.2.1
  have hmapZ : exampleJointMeasure.map (fun _ : Bool × Bool ↦ ()) = Measure.dirac () := by
    rw [Measure.map_const, measure_univ, one_smul]
  have h1 : κ₁ () {true} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    have hpt := congr_arg (fun m ↦ m (Set.univ ×ˢ ({true} : Set Bool))) h.hasCondDistrib_left.map_eq
    rw [hmapZ, Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton true),
      Measure.restrict_univ, lintegral_dirac,
      Measure.map_apply (measurable_const.prodMk measurable_fst)
        (MeasurableSet.univ.prod (measurableSet_singleton true)),
      exampleJointMeasure_apply] at hpt
    simp only [Set.indicator, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, mul_zero, mul_one,
      zero_add] at hpt
    rw [← ENNReal.coe_add] at hpt
    exact hpt.symm.trans (by rw [ENNReal.coe_inj]; norm_num)
  have h2 : κ₂ () {true} = ((5 / 8 : ℝ≥0) : ℝ≥0∞) := by
    have hpt := congr_arg
      (fun m ↦ m (Set.univ ×ˢ ({true} : Set Bool))) h.hasCondDistrib_right.map_eq
    rw [hmapZ, Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton true),
      Measure.restrict_univ, lintegral_dirac,
      Measure.map_apply (measurable_const.prodMk measurable_snd)
        (MeasurableSet.univ.prod (measurableSet_singleton true)),
      exampleJointMeasure_apply] at hpt
    simp only [Set.indicator, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, mul_zero, mul_one,
      zero_add, add_zero] at hpt
    rw [← ENNReal.coe_add] at hpt
    exact hpt.symm.trans (by rw [ENNReal.coe_inj]; norm_num)
  have hjoint := congr_arg
    (fun m ↦ m (Set.univ ×ˢ (({true} : Set Bool) ×ˢ ({true} : Set Bool)))) h.2.2.map_eq
  rw [hmapZ, Measure.compProd_apply_prod MeasurableSet.univ
      ((measurableSet_singleton true).prod (measurableSet_singleton true)),
    Measure.restrict_univ, lintegral_dirac, Kernel.prod_apply_prod, h1, h2] at hjoint
  have hpair : Measurable (fun p : Bool × Bool ↦ ((), (p.1, p.2))) :=
    measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
  have hset : MeasurableSet
      ((Set.univ : Set Unit) ×ˢ (({true} : Set Bool) ×ˢ ({true} : Set Bool))) :=
    MeasurableSet.univ.prod ((measurableSet_singleton true).prod (measurableSet_singleton true))
  rw [Measure.map_apply hpair hset, exampleJointMeasure_apply] at hjoint
  simp only [Set.indicator, Set.mem_preimage, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff,
    Bool.false_eq_true, and_false, false_and, and_self, ↓reduceIte, Pi.one_apply, mul_zero,
    mul_one, zero_add] at hjoint
  rw [← ENNReal.coe_mul, ENNReal.coe_inj] at hjoint
  norm_num at hjoint

end ConcreteWitnesses

end PaperLib.Probability.RegularConditional
