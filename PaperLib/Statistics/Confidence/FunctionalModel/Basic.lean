module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Probability.Distributions.UniformSphere
public import PaperLib.Statistics.InferentialModel.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Functional Associations, Marginalization Consistency, and Confidence–Fiducial Duality

This module formalizes Dawid and Stone's theory of functional models (via `FunctionalAssoc`),
structural reductions, monotonic fiducial inversion, Fisher's confidence–fiducial duality, and
partitionability / functional ancillaries:

1. **Core functional associations (Dawid & Stone 1982)**:
   `PaperLib.ProbabilityTheory.FunctionalAssoc`
   bundling $\theta \circ e$ (`map`) and $P_0$ (`errorMeasure`), `samplingMeasure`, `compatibleSet`
   ($\mathcal{E}_x$), `paramFiber` ($\tau_{x,e}$) bridged to `assocFocalSet`, `IsInvertible`,
   `IsSimple`, `IsPivot`, `IsPivotal`, `invFun`, and `fiducialMeasure`.
2. **Reductions and marginalization consistency (Dawid 2020 §5; Dawid & Stone 1982)**:
   `IsReduction`, `IsReduction.samplingMeasure_map`, `IsReduction.invFun_eq`,
   `IsReduction.fiducialMeasure_map_eq`, and `IsReduction.fiducialMeasure_map_eq_of_eq`.
3. **Monotonic functional associations and Fisher's confidence–fiducial duality (Dawid 2020 §2 &
   §4.1.1)**: order-theoretic inversion equivalences, CDF identities for strictly antitone and
   strictly monotone associations, `isPivot_cdf_of_hasContinuousCDF`, `fisherConfidenceSet`,
   `fisherFiducialMeasure`, `cdf_fisherFiducialMeasure`, and confidence–fiducial coincidence.
4. **Partitionability and functional ancillaries (Dawid 2020 §7.3 & §8.3)**: `IsPartitionable`,
   `isPartitionable_iff_exists_ancillary`, `ancillary_map_eq`, `samplingMeasure_map_of_ancillary`,
   `ancillary_essential_uniqueness`, and `IsSimple.isPartitionable`.
5. **Concrete non-degenerate witnesses**: `locationFunctionalAssoc`, `posLocationFunctionalAssoc`
   (Dawid Example 7.5), `nonPivotalMonoAssoc`, and `uniformLocationFamily`.

## Main declarations

- `PaperLib.ProbabilityTheory.FunctionalAssoc`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.samplingMeasure`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.compatibleSet`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.paramFiber`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.IsInvertible`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.IsSimple`,
  `PaperLib.ProbabilityTheory.IsPivot`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.IsPivotal`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.invFun`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.fiducialMeasure`
- `PaperLib.ProbabilityTheory.FunctionalAssoc.IsReduction`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.IsReduction.samplingMeasure_map`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.IsReduction.invFun_eq`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.IsReduction.fiducialMeasure_map_eq`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.IsReduction.fiducialMeasure_map_eq_of_eq`
- `PaperLib.ProbabilityTheory.FunctionalAssoc.invFun_le_iff_of_strictAnti`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.le_invFun_iff_of_strictAnti`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.invFun_le_iff_of_strictMono`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.lt_invFun_iff_of_strictMono`, and the
  `PaperLib.ProbabilityTheory.FunctionalAssoc` CDF identities
  `cdf_fiducialMeasure_eq_cdf_samplingMeasure_of_strictAnti`,
  `cdf_fiducialMeasure_eq_one_sub_measureReal_Iio_of_strictMono`, and
  `PaperLib.ProbabilityTheory.FunctionalAssoc.cdf_fiducialMeasure_eq_one_sub_cdf_of_strictMono`
- `PaperLib.ProbabilityTheory.isPivot_cdf_of_hasContinuousCDF`,
  `PaperLib.ProbabilityTheory.fisherConfidenceSet`,
  `PaperLib.ProbabilityTheory.measureReal_mem_fisherConfidenceSet`,
  `PaperLib.ProbabilityTheory.fisherFiducialInv`,
  `PaperLib.ProbabilityTheory.fisherFiducialMeasure`,
  `PaperLib.ProbabilityTheory.cdf_fisherFiducialMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_fisherFiducialMeasure_inter_fisherConfidenceSet`,
  `PaperLib.ProbabilityTheory.surjOn_Ioo_zero_one_of_continuousOn`
- `PaperLib.ProbabilityTheory.FunctionalAssoc.IsPartitionable`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.isPartitionable_iff_exists_ancillary`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.ancillary_map_eq`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.samplingMeasure_map_of_ancillary`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.ancillary_essential_uniqueness`,
  `PaperLib.ProbabilityTheory.FunctionalAssoc.IsSimple.isPartitionable`
- `PaperLib.ProbabilityTheory.locationFunctionalAssoc`,
  `PaperLib.ProbabilityTheory.posLocationFunctionalAssoc`,
  `PaperLib.ProbabilityTheory.nonPivotalMonoAssoc`,
  `PaperLib.ProbabilityTheory.uniformLocationFamily`

## References

- A. P. Dawid and M. Stone, *The Functional-Model Basis of Fiducial Inference* (1982),
  The Annals of Statistics, `doi:10.1214/aos/1176345970`.
- J. Hannig, *On Generalized Fiducial Inference* (2009), Statistica Sinica.
- A. P. Dawid, *Fiducial Inference and Functional Models* (2020), Phil. Trans. R. Soc. A.
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Core Functional Associations (Dawid & Stone 1982) -/

section Core

/-- A Dawid–Stone functional model association with structural map $\theta \circ e$ (`map`) and
reference error distribution $P_0$ (`errorMeasure`). -/
@[ext] structure FunctionalAssoc (Param Error Sample : Type*) [MeasurableSpace Error] where
  /-- Structural data-generating map $(\theta, e) \mapsto \theta \circ e$. -/
  map : Param → Error → Sample
  /-- Reference measure $P_0$ on the error space. -/
  errorMeasure : Measure Error

/-- A statistic `f : Sample → Param → Error` is a pivot for sampling measures `P` with law `P₀`
if `(P θ).map (fun x ↦ f x θ) = P₀` for every `θ`. -/
@[expose] def IsPivot {Sample Param Error : Type*} [MeasurableSpace Sample] [MeasurableSpace Error]
    (P : Param → Measure Sample) (f : Sample → Param → Error) (P₀ : Measure Error) : Prop :=
  ∀ θ, (P θ).map (fun x ↦ f x θ) = P₀

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsPivot`. -/
lemma isPivot_def {Sample Param Error : Type*} [MeasurableSpace Sample] [MeasurableSpace Error]
    (P : Param → Measure Sample) (f : Sample → Param → Error) (P₀ : Measure Error) :
    IsPivot P f P₀ = (∀ θ, (P θ).map (fun x ↦ f x θ) = P₀) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsPivot`. -/
@[grind =] lemma isPivot_iff {Sample Param Error : Type*} [MeasurableSpace Sample]
    [MeasurableSpace Error] {P : Param → Measure Sample} {f : Sample → Param → Error}
    {P₀ : Measure Error} : IsPivot P f P₀ ↔ ∀ θ, (P θ).map (fun x ↦ f x θ) = P₀ := Iff.rfl

namespace FunctionalAssoc

variable {Param Error Sample : Type*} [MeasurableSpace Error]

/-- Sampling distribution $P_\theta = P_0 \circ (\theta \circ \cdot)^{-1}$ at parameter $\theta$. -/
noncomputable def samplingMeasure [MeasurableSpace Sample] (fm : FunctionalAssoc Param Error Sample)
    (θ : Param) : Measure Sample :=
  fm.errorMeasure.map (fm.map θ)

/-- Function-level unfolding of `FunctionalAssoc.samplingMeasure`. -/
lemma samplingMeasure_def [MeasurableSpace Sample] (fm : FunctionalAssoc Param Error Sample) :
    fm.samplingMeasure = fun θ ↦ fm.errorMeasure.map (fm.map θ) := by rfl

/-- Pointwise evaluation of `FunctionalAssoc.samplingMeasure`. -/
@[simp, grind =] lemma samplingMeasure_apply [MeasurableSpace Sample]
    (fm : FunctionalAssoc Param Error Sample) (θ : Param) :
    fm.samplingMeasure θ = fm.errorMeasure.map (fm.map θ) := by rfl

/-- If `fm.errorMeasure` is a probability measure and `fm.map θ` is a.e. measurable,
`fm.samplingMeasure θ` is a probability measure. -/
lemma isProbabilityMeasure_samplingMeasure [MeasurableSpace Sample]
    (fm : FunctionalAssoc Param Error Sample) [IsProbabilityMeasure fm.errorMeasure]
    {θ : Param} (hθ : AEMeasurable (fm.map θ) fm.errorMeasure) :
    IsProbabilityMeasure (fm.samplingMeasure θ) := by
  rw [samplingMeasure_apply]; exact (Measure.isProbabilityMeasure_map_iff hθ).mpr inferInstance

/-- Compatible error set $\mathcal{E}_x = \{e \mid \exists \theta,\; \theta \circ e = x\}$. -/
def compatibleSet (fm : FunctionalAssoc Param Error Sample) (x : Sample) : Set Error :=
  {e : Error | ∃ θ : Param, fm.map θ e = x}

/-- Definitional unfolding of `FunctionalAssoc.compatibleSet`. -/
lemma compatibleSet_def (fm : FunctionalAssoc Param Error Sample) (x : Sample) :
    fm.compatibleSet x = {e : Error | ∃ θ : Param, fm.map θ e = x} := by rfl

/-- Membership characterization for `FunctionalAssoc.compatibleSet`. -/
@[grind =] lemma mem_compatibleSet_iff {fm : FunctionalAssoc Param Error Sample}
    {x : Sample} {e : Error} : e ∈ fm.compatibleSet x ↔ ∃ θ : Param, fm.map θ e = x := Iff.rfl

/-- Parameter focal fiber $\tau_{x, e} = \{\theta \mid \theta \circ e = x\}$. -/
def paramFiber (fm : FunctionalAssoc Param Error Sample) (x : Sample) (e : Error) : Set Param :=
  {θ : Param | fm.map θ e = x}

/-- Definitional unfolding of `FunctionalAssoc.paramFiber`. -/
lemma paramFiber_def (fm : FunctionalAssoc Param Error Sample) (x : Sample) (e : Error) :
    fm.paramFiber x e = {θ : Param | fm.map θ e = x} := by rfl

/-- Membership characterization for `FunctionalAssoc.paramFiber`. -/
@[simp, grind =] lemma mem_paramFiber_iff {fm : FunctionalAssoc Param Error Sample}
    {x : Sample} {e : Error} {θ : Param} : θ ∈ fm.paramFiber x e ↔ fm.map θ e = x := Iff.rfl

/-- `fm.paramFiber` agrees with `ProbabilityTheory.assocFocalSet fm.map`. -/
lemma paramFiber_eq_assocFocalSet (fm : FunctionalAssoc Param Error Sample) :
    fm.paramFiber = assocFocalSet fm.map := by
  ext x e θ; rw [mem_paramFiber_iff, mem_assocFocalSet_iff]

/-- Compatibility with `x` is equivalent to nonemptiness of `fm.paramFiber x e`. -/
lemma mem_compatibleSet_iff_nonempty_paramFiber {fm : FunctionalAssoc Param Error Sample}
    {x : Sample} {e : Error} : e ∈ fm.compatibleSet x ↔ (fm.paramFiber x e).Nonempty := Iff.rfl

/-- A functional association is invertible if $\theta \mapsto \theta \circ e$ is injective for all
`e`. -/
@[expose] def IsInvertible (fm : FunctionalAssoc Param Error Sample) : Prop :=
  ∀ e : Error, Function.Injective (fun θ ↦ fm.map θ e)

/-- Definitional unfolding of `FunctionalAssoc.IsInvertible`. -/
lemma isInvertible_def (fm : FunctionalAssoc Param Error Sample) :
    fm.IsInvertible = (∀ e : Error, Function.Injective (fun θ ↦ fm.map θ e)) := by rfl

/-- Characterization of `FunctionalAssoc.IsInvertible`. -/
@[grind =] lemma isInvertible_iff {fm : FunctionalAssoc Param Error Sample} :
    fm.IsInvertible ↔ ∀ e : Error, Function.Injective (fun θ ↦ fm.map θ e) := Iff.rfl

/-- Invertibility makes every parameter focal fiber `fm.paramFiber x e` subsingleton. -/
lemma isSubsingletonFocal_paramFiber {fm : FunctionalAssoc Param Error Sample}
    (h : fm.IsInvertible) : IsSubsingletonFocal fm.paramFiber := by
  rw [isSubsingletonFocal_iff]; exact fun _ e _ h₁ _ h₂ ↦ h e (h₁.trans h₂.symm)

/-- A functional association is simple if `∃! θ, fm.map θ e = x` for every `x` and `e`. -/
@[expose] def IsSimple (fm : FunctionalAssoc Param Error Sample) : Prop :=
  ∀ (x : Sample) (e : Error), ∃! θ : Param, fm.map θ e = x

/-- Definitional unfolding of `FunctionalAssoc.IsSimple`. -/
lemma isSimple_def (fm : FunctionalAssoc Param Error Sample) :
    fm.IsSimple = (∀ (x : Sample) (e : Error), ∃! θ : Param, fm.map θ e = x) := by rfl

/-- Characterization of `FunctionalAssoc.IsSimple`. -/
@[grind =] lemma isSimple_iff {fm : FunctionalAssoc Param Error Sample} :
    fm.IsSimple ↔ ∀ (x : Sample) (e : Error), ∃! θ : Param, fm.map θ e = x := Iff.rfl

/-- Every simple functional association is invertible. -/
lemma IsSimple.isInvertible {fm : FunctionalAssoc Param Error Sample} (h : fm.IsSimple) :
    fm.IsInvertible := fun e θ₁ θ₂ h₁₂ ↦ by
  obtain ⟨_, _, huniq⟩ := h (fm.map θ₁ e) e
  exact (huniq θ₁ rfl).trans (huniq θ₂ h₁₂.symm).symm

/-- In a simple functional association, every error is compatible with every observation. -/
lemma IsSimple.compatibleSet_eq_univ {fm : FunctionalAssoc Param Error Sample} (h : fm.IsSimple)
    (x : Sample) : fm.compatibleSet x = univ :=
  eq_univ_of_forall fun e ↦ ⟨(h x e).choose, (h x e).choose_spec.1⟩

/-- In a simple functional association, $\theta \mapsto \theta \circ e$ is bijective for every `e`.
-/
lemma IsSimple.bijective_map {fm : FunctionalAssoc Param Error Sample} (h : fm.IsSimple)
    (e : Error) : Function.Bijective (fun θ ↦ fm.map θ e) :=
  ⟨h.isInvertible e, fun x ↦ ⟨(h x e).choose, (h x e).choose_spec.1⟩⟩

/-- Every simple functional association has nonempty parameter focal fibers (`IsNonemptyFocal`). -/
lemma IsSimple.isNonemptyFocal_paramFiber {fm : FunctionalAssoc Param Error Sample}
    (h : fm.IsSimple) : IsNonemptyFocal fm.paramFiber := by
  rw [isNonemptyFocal_iff]; exact fun x e ↦ ⟨(h x e).choose, (h x e).choose_spec.1⟩

/-- A functional association is pivotal if `∃ g, ∀ θ e, g (fm.map θ e) θ = e`. -/
@[expose] def IsPivotal (fm : FunctionalAssoc Param Error Sample) : Prop :=
  ∃ g : Sample → Param → Error, ∀ θ e, g (fm.map θ e) θ = e

/-- Definitional unfolding of `FunctionalAssoc.IsPivotal`. -/
lemma isPivotal_def (fm : FunctionalAssoc Param Error Sample) :
    fm.IsPivotal = (∃ g : Sample → Param → Error, ∀ θ e, g (fm.map θ e) θ = e) := by rfl

/-- Characterization of `FunctionalAssoc.IsPivotal`. -/
@[grind =] lemma isPivotal_iff {fm : FunctionalAssoc Param Error Sample} :
    fm.IsPivotal ↔ ∃ g : Sample → Param → Error, ∀ θ e, g (fm.map θ e) θ = e := Iff.rfl

/-- Any measurable left-inverse `g` of `fm.map` is a pivot for `fm.samplingMeasure` with law
`fm.errorMeasure`. -/
theorem isPivot_samplingMeasure_of_left_inv [MeasurableSpace Sample]
    (fm : FunctionalAssoc Param Error Sample) {g : Sample → Param → Error}
    (hg : ∀ θ e, g (fm.map θ e) θ = e) (hm : ∀ θ, AEMeasurable (fm.map θ) fm.errorMeasure)
    (hg_meas : ∀ θ, AEMeasurable (fun x ↦ g x θ) (fm.samplingMeasure θ)) :
    IsPivot fm.samplingMeasure g fm.errorMeasure := fun θ ↦ by
  rw [samplingMeasure_apply, AEMeasurable.map_map_of_aemeasurable
    (by simpa [samplingMeasure_apply] using hg_meas θ) (hm θ)]
  have hcomp : (fun x ↦ g x θ) ∘ fm.map θ = id := funext (hg θ)
  rw [hcomp, Measure.map_id]

/-- Unique inverse parameter recovery map $e^{-1}(x) = \theta$ for a simple functional association.
-/
noncomputable def invFun (fm : FunctionalAssoc Param Error Sample) (h : fm.IsSimple)
    (x : Sample) (e : Error) : Param := (h x e).choose

/-- Definitional unfolding of `FunctionalAssoc.invFun`. -/
lemma invFun_def (fm : FunctionalAssoc Param Error Sample) (h : fm.IsSimple) (x : Sample)
    (e : Error) : fm.invFun h x e = (h x e).choose := by rfl

/-- Applying `fm.map · e` to `fm.invFun h x e` recovers `x`. -/
@[simp, grind =] lemma map_invFun (fm : FunctionalAssoc Param Error Sample) (h : fm.IsSimple)
    (x : Sample) (e : Error) : fm.map (fm.invFun h x e) e = x := by
  exact (h x e).choose_spec.1

/-- Applying `fm.invFun h · e` to `fm.map θ e` recovers `θ`. -/
@[simp, grind =] lemma invFun_map (fm : FunctionalAssoc Param Error Sample) (h : fm.IsSimple)
    (θ : Param) (e : Error) : fm.invFun h (fm.map θ e) e = θ := by
  exact ((h (fm.map θ e) e).choose_spec.2 θ rfl).symm

/-- Equivalence characterization of `fm.invFun h x e = θ`. -/
lemma invFun_eq_iff {fm : FunctionalAssoc Param Error Sample} (h : fm.IsSimple)
    {x : Sample} {e : Error} {θ : Param} : fm.invFun h x e = θ ↔ fm.map θ e = x := by
  exact ⟨fun hθ ↦ hθ ▸ fm.map_invFun h x e, fun hmap ↦ ((h x e).choose_spec.2 θ hmap).symm⟩

/-- In a simple functional association, `fm.paramFiber x e = {fm.invFun h x e}`. -/
lemma paramFiber_eq_singleton_invFun (fm : FunctionalAssoc Param Error Sample) (h : fm.IsSimple)
    (x : Sample) (e : Error) : fm.paramFiber x e = {fm.invFun h x e} := by
  ext θ; rw [mem_paramFiber_iff, mem_singleton_iff, ← invFun_eq_iff h, eq_comm]

/-- Fiducial measure $P_x = P_0 \circ (\mathrm{invFun}(x, \cdot))^{-1}$ on `Param` for a simple
functional association. -/
noncomputable def fiducialMeasure [MeasurableSpace Param]
    (fm : FunctionalAssoc Param Error Sample) (h : fm.IsSimple) (x : Sample) : Measure Param :=
  fm.errorMeasure.map (fm.invFun h x)

/-- Function-level unfolding of `FunctionalAssoc.fiducialMeasure`. -/
lemma fiducialMeasure_def [MeasurableSpace Param] (fm : FunctionalAssoc Param Error Sample)
    (h : fm.IsSimple) :
    fm.fiducialMeasure h = fun x ↦ fm.errorMeasure.map (fm.invFun h x) := by rfl

/-- Pointwise evaluation of `FunctionalAssoc.fiducialMeasure`. -/
@[simp, grind =] lemma fiducialMeasure_apply [MeasurableSpace Param]
    (fm : FunctionalAssoc Param Error Sample) (h : fm.IsSimple) (x : Sample) :
    fm.fiducialMeasure h x = fm.errorMeasure.map (fm.invFun h x) := by rfl

/-- When `fm.errorMeasure` is a probability measure and `fm.invFun h x` is a.e. measurable,
`fm.fiducialMeasure h x` is a probability measure. -/
lemma isProbabilityMeasure_fiducialMeasure [MeasurableSpace Param]
    (fm : FunctionalAssoc Param Error Sample) [IsProbabilityMeasure fm.errorMeasure]
    (h : fm.IsSimple) {x : Sample} (hx : AEMeasurable (fm.invFun h x) fm.errorMeasure) :
    IsProbabilityMeasure (fm.fiducialMeasure h x) := by
  rw [fiducialMeasure_apply]; exact (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance

end FunctionalAssoc

end Core

/-! ### 2. Reductions and Marginalization Consistency (Dawid 2020 §5; Dawid & Stone 1982) -/

section Reductions

namespace FunctionalAssoc

variable {Param Error Sample RedParam RedSample : Type*} [MeasurableSpace Error]

/-- A pair `(w, ω)` is a structural reduction from `fm` to `fm'` (sharing `Error` and `P₀`) if
`w (fm.map θ e) = fm'.map (ω θ) e` for all `θ` and `e`. -/
@[expose] def IsReduction (fm : FunctionalAssoc Param Error Sample)
    (fm' : FunctionalAssoc RedParam Error RedSample) (w : Sample → RedSample)
    (ω : Param → RedParam) : Prop :=
  fm'.errorMeasure = fm.errorMeasure ∧ ∀ θ e, w (fm.map θ e) = fm'.map (ω θ) e

/-- Definitional unfolding of `FunctionalAssoc.IsReduction`. -/
lemma isReduction_def (fm : FunctionalAssoc Param Error Sample)
    (fm' : FunctionalAssoc RedParam Error RedSample) (w : Sample → RedSample)
    (ω : Param → RedParam) : fm.IsReduction fm' w ω =
      (fm'.errorMeasure = fm.errorMeasure ∧ ∀ θ e, w (fm.map θ e) = fm'.map (ω θ) e) := by
  rfl

/-- Characterization of `FunctionalAssoc.IsReduction`. -/
@[grind =] lemma isReduction_iff {fm : FunctionalAssoc Param Error Sample}
    {fm' : FunctionalAssoc RedParam Error RedSample} {w : Sample → RedSample}
    {ω : Param → RedParam} : fm.IsReduction fm' w ω ↔
      fm'.errorMeasure = fm.errorMeasure ∧ ∀ θ e, w (fm.map θ e) = fm'.map (ω θ) e := Iff.rfl

/-- Pushforward of `fm.samplingMeasure θ` along `w` equals `fm'.samplingMeasure (ω θ)`. -/
theorem IsReduction.samplingMeasure_map [MeasurableSpace Sample] [MeasurableSpace RedSample]
    {fm : FunctionalAssoc Param Error Sample} {fm' : FunctionalAssoc RedParam Error RedSample}
    {w : Sample → RedSample} {ω : Param → RedParam} (hred : fm.IsReduction fm' w ω)
    {θ : Param} (hmap : AEMeasurable (fm.map θ) fm.errorMeasure)
    (hw : AEMeasurable w (fm.samplingMeasure θ)) :
    (fm.samplingMeasure θ).map w = fm'.samplingMeasure (ω θ) := by
  rw [samplingMeasure_apply, samplingMeasure_apply,
    AEMeasurable.map_map_of_aemeasurable (by simpa [samplingMeasure_apply] using hw) hmap, hred.1]
  congr 1; funext e; exact hred.2 θ e

/-- Reduced inversion commutativity: `ω (fm.invFun h x e) = fm'.invFun h' (w x) e`. -/
theorem IsReduction.invFun_eq {fm : FunctionalAssoc Param Error Sample}
    {fm' : FunctionalAssoc RedParam Error RedSample} {w : Sample → RedSample}
    {ω : Param → RedParam} (hred : fm.IsReduction fm' w ω) (h : fm.IsSimple) (h' : fm'.IsSimple)
    (x : Sample) (e : Error) : ω (fm.invFun h x e) = fm'.invFun h' (w x) e := by
  rw [eq_comm, invFun_eq_iff h', ← hred.2, map_invFun]

/-- **Marginalization consistency**: under a reduction `(w, ω)` between simple associations,
`(fm.fiducialMeasure h x).map ω = fm'.fiducialMeasure h' (w x)`. -/
theorem IsReduction.fiducialMeasure_map_eq [MeasurableSpace Param] [MeasurableSpace RedParam]
    {fm : FunctionalAssoc Param Error Sample} {fm' : FunctionalAssoc RedParam Error RedSample}
    {w : Sample → RedSample} {ω : Param → RedParam} (hred : fm.IsReduction fm' w ω)
    (h : fm.IsSimple) (h' : fm'.IsSimple) (x : Sample)
    (hinv : AEMeasurable (fm.invFun h x) fm.errorMeasure)
    (hω : AEMeasurable ω (fm.fiducialMeasure h x)) :
    (fm.fiducialMeasure h x).map ω = fm'.fiducialMeasure h' (w x) := by
  rw [fiducialMeasure_apply, fiducialMeasure_apply,
    AEMeasurable.map_map_of_aemeasurable (by simpa [fiducialMeasure_apply] using hω) hinv, hred.1]
  congr 1; funext e; exact hred.invFun_eq h h' x e

/-- Under a reduction `(w, ω)` between simple associations, the marginal fiducial distribution along
`ω` depends on `x` only through `w x`. -/
theorem IsReduction.fiducialMeasure_map_eq_of_eq [MeasurableSpace Param]
    [MeasurableSpace RedParam] {fm : FunctionalAssoc Param Error Sample}
    {fm' : FunctionalAssoc RedParam Error RedSample} {w : Sample → RedSample}
    {ω : Param → RedParam} (hred : fm.IsReduction fm' w ω) (h : fm.IsSimple) (h' : fm'.IsSimple)
    {x₁ x₂ : Sample} (hx : w x₁ = w x₂)
    (hinv₁ : AEMeasurable (fm.invFun h x₁) fm.errorMeasure)
    (hω₁ : AEMeasurable ω (fm.fiducialMeasure h x₁))
    (hinv₂ : AEMeasurable (fm.invFun h x₂) fm.errorMeasure)
    (hω₂ : AEMeasurable ω (fm.fiducialMeasure h x₂)) :
    (fm.fiducialMeasure h x₁).map ω = (fm.fiducialMeasure h x₂).map ω := by
  rw [hred.fiducialMeasure_map_eq h h' x₁ hinv₁ hω₁,
    hred.fiducialMeasure_map_eq h h' x₂ hinv₂ hω₂, hx]

end FunctionalAssoc

end Reductions

/-! ### 3. Monotonic Functional Associations & Fisher's Confidence–Fiducial Duality -/

section MonotonicModels

namespace FunctionalAssoc

section LinearOrder

variable {Param Error Sample : Type*} [MeasurableSpace Error]
  [LinearOrder Param] [LinearOrder Sample]

/-- When `θ ↦ fm.map θ e` is strictly antitone, `fm.invFun h x e ≤ θ ↔ fm.map θ e ≤ x`. -/
theorem invFun_le_iff_of_strictAnti {fm : FunctionalAssoc Param Error Sample} (h : fm.IsSimple)
    {x : Sample} {e : Error} {θ : Param} (he : StrictAnti (fun θ' ↦ fm.map θ' e)) :
    fm.invFun h x e ≤ θ ↔ fm.map θ e ≤ x := by
  simpa only [map_invFun] using (he.le_iff_ge (a := θ) (b := fm.invFun h x e)).symm

/-- When `θ ↦ fm.map θ e` is strictly antitone, `θ ≤ fm.invFun h x e ↔ x ≤ fm.map θ e`. -/
theorem le_invFun_iff_of_strictAnti {fm : FunctionalAssoc Param Error Sample} (h : fm.IsSimple)
    {x : Sample} {e : Error} {θ : Param} (he : StrictAnti (fun θ' ↦ fm.map θ' e)) :
    θ ≤ fm.invFun h x e ↔ x ≤ fm.map θ e := by
  simpa only [map_invFun] using (he.le_iff_ge (a := fm.invFun h x e) (b := θ)).symm

/-- When `θ ↦ fm.map θ e` is strictly monotone, `fm.invFun h x e ≤ θ ↔ x ≤ fm.map θ e`. -/
theorem invFun_le_iff_of_strictMono {fm : FunctionalAssoc Param Error Sample} (h : fm.IsSimple)
    {x : Sample} {e : Error} {θ : Param} (he : StrictMono (fun θ' ↦ fm.map θ' e)) :
    fm.invFun h x e ≤ θ ↔ x ≤ fm.map θ e := by
  simpa only [map_invFun] using (he.le_iff_le (a := fm.invFun h x e) (b := θ)).symm

/-- When `θ ↦ fm.map θ e` is strictly monotone, `θ < fm.invFun h x e ↔ fm.map θ e < x`. -/
theorem lt_invFun_iff_of_strictMono {fm : FunctionalAssoc Param Error Sample} (h : fm.IsSimple)
    {x : Sample} {e : Error} {θ : Param} (he : StrictMono (fun θ' ↦ fm.map θ' e)) :
    θ < fm.invFun h x e ↔ fm.map θ e < x := by
  simpa only [map_invFun] using (he.lt_iff_lt (a := θ) (b := fm.invFun h x e)).symm

end LinearOrder

section RealCDF

variable {Error : Type*} [MeasurableSpace Error]

/-- Automatic a.e. measurability of `fm.invFun h x` for strictly antitone real associations. -/
lemma aemeasurable_invFun_of_strictAnti {fm : FunctionalAssoc ℝ Error ℝ} (h : fm.IsSimple)
    (hanti : ∀ e, StrictAnti (fun θ ↦ fm.map θ e))
    (hm : ∀ θ, AEMeasurable (fm.map θ) fm.errorMeasure) (x : ℝ) :
    AEMeasurable (fm.invFun h x) fm.errorMeasure := by
  refine NullMeasurable.aemeasurable (nullMeasurable_of_Iic fun θ ↦ ?_)
  have hpre : fm.invFun h x ⁻¹' Iic θ = fm.map θ ⁻¹' Iic x := by
    ext e; exact fm.invFun_le_iff_of_strictAnti h (hanti e)
  rw [hpre]; exact (hm θ).nullMeasurable measurableSet_Iic

/-- Automatic a.e. measurability of `fm.invFun h x` for strictly monotone real associations. -/
lemma aemeasurable_invFun_of_strictMono {fm : FunctionalAssoc ℝ Error ℝ} (h : fm.IsSimple)
    (hmono : ∀ e, StrictMono (fun θ ↦ fm.map θ e))
    (hm : ∀ θ, AEMeasurable (fm.map θ) fm.errorMeasure) (x : ℝ) :
    AEMeasurable (fm.invFun h x) fm.errorMeasure := by
  refine NullMeasurable.aemeasurable (nullMeasurable_of_Iic fun θ ↦ ?_)
  have hpre : fm.invFun h x ⁻¹' Iic θ = fm.map θ ⁻¹' Ici x := by
    ext e; exact fm.invFun_le_iff_of_strictMono h (hmono e)
  rw [hpre]; exact (hm θ).nullMeasurable measurableSet_Ici

/-- **Monotonic fiducial CDF identity (strictly antitone case)**: when `θ ↦ fm.map θ e` is
strictly decreasing, `cdf (fm.fiducialMeasure h x) θ = cdf (fm.samplingMeasure θ) x`. -/
theorem cdf_fiducialMeasure_eq_cdf_samplingMeasure_of_strictAnti
    {fm : FunctionalAssoc ℝ Error ℝ} [IsProbabilityMeasure fm.errorMeasure] (h : fm.IsSimple)
    (hanti : ∀ e, StrictAnti (fun θ ↦ fm.map θ e))
    (hm : ∀ θ, AEMeasurable (fm.map θ) fm.errorMeasure) (x θ : ℝ) :
    cdf (fm.fiducialMeasure h x) θ = cdf (fm.samplingMeasure θ) x := by
  have hinv := fm.aemeasurable_invFun_of_strictAnti h hanti hm x
  have hpre : fm.invFun h x ⁻¹' Iic θ = fm.map θ ⁻¹' Iic x := by
    ext e; exact fm.invFun_le_iff_of_strictAnti h (hanti e)
  rw [fiducialMeasure_apply, Measure.cdf_map fm.errorMeasure (fm.invFun h x) hinv θ, hpre,
    samplingMeasure_apply, Measure.cdf_map fm.errorMeasure (fm.map θ) (hm θ) x]

/-- **Monotonic fiducial CDF identity (strictly monotone case, open lower ray)**: when
`θ ↦ fm.map θ e` is strictly increasing, `cdf (fm.fiducialMeasure h x) θ` equals
`1 - (fm.samplingMeasure θ).real (Set.Iio x)`. -/
theorem cdf_fiducialMeasure_eq_one_sub_measureReal_Iio_of_strictMono
    {fm : FunctionalAssoc ℝ Error ℝ} [IsProbabilityMeasure fm.errorMeasure] (h : fm.IsSimple)
    (hmono : ∀ e, StrictMono (fun θ ↦ fm.map θ e))
    (hm : ∀ θ, AEMeasurable (fm.map θ) fm.errorMeasure) (x θ : ℝ) :
    cdf (fm.fiducialMeasure h x) θ = 1 - (fm.samplingMeasure θ).real (Iio x) := by
  have hinv := fm.aemeasurable_invFun_of_strictMono h hmono hm x
  have hpre : fm.invFun h x ⁻¹' Iic θ = fm.map θ ⁻¹' (Iio x)ᶜ := by
    ext e; simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_Iio, not_lt]
    exact fm.invFun_le_iff_of_strictMono h (hmono e)
  have hprob := fm.isProbabilityMeasure_samplingMeasure (hm θ)
  rw [fiducialMeasure_apply, Measure.cdf_map fm.errorMeasure (fm.invFun h x) hinv θ, hpre,
    ← map_measureReal_apply_of_aemeasurable (hm θ) measurableSet_Iio.compl,
    ← samplingMeasure_apply, probReal_compl_eq_one_sub measurableSet_Iio]

/-- **Monotonic fiducial CDF identity (strictly monotone atomless case)**: when `θ ↦ fm.map θ e`
is strictly increasing and `fm.samplingMeasure θ` vanishes on singletons,
`cdf (fm.fiducialMeasure h x) θ = 1 - cdf (fm.samplingMeasure θ) x`. -/
theorem cdf_fiducialMeasure_eq_one_sub_cdf_of_strictMono
    {fm : FunctionalAssoc ℝ Error ℝ} [IsProbabilityMeasure fm.errorMeasure] (h : fm.IsSimple)
    (hmono : ∀ e, StrictMono (fun θ ↦ fm.map θ e))
    (hm : ∀ θ, AEMeasurable (fm.map θ) fm.errorMeasure) (x θ : ℝ)
    [NullSingletonClass (fm.samplingMeasure θ)] :
    cdf (fm.fiducialMeasure h x) θ = 1 - cdf (fm.samplingMeasure θ) x := by
  have hprob := fm.isProbabilityMeasure_samplingMeasure (hm θ)
  rw [fm.cdf_fiducialMeasure_eq_one_sub_measureReal_Iio_of_strictMono h hmono hm x θ,
    measureReal_congr (Iio_ae_eq_Iic (μ := fm.samplingMeasure θ)), cdf_eq_real]

end RealCDF

end FunctionalAssoc

section FisherDuality

/-- **Probability integral pivot**: for any continuous-CDF family `P : Param → Measure ℝ`,
`(r, φ) ↦ cdf (P φ) r` is a pivot with law `cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1)`
(the uniform distribution on `[0, 1]`). -/
theorem isPivot_cdf_of_hasContinuousCDF {Param : Type*} (P : Param → Measure ℝ)
    [∀ φ, IsProbabilityMeasure (P φ)] [∀ φ, HasContinuousCDF id (P φ)] :
    IsPivot P (fun r φ ↦ cdf (P φ) r) (cond (volume : Measure ℝ) (Icc (0 : ℝ) 1)) := fun φ ↦ by
  have hunif : pdf.IsUniform (fun r ↦ cdf (P φ) r) (Icc (0 : ℝ) 1) (P φ) := by
    simpa only [Measure.map_id, id_eq] using
      (inferInstance : HasContinuousCDF id (P φ)).isUniform_cdf_comp
  exact hunif.map_eq

/-- Fisher's lower confidence set $\{φ \mid F_φ(r) \le γ\}$ at observation `r` and level `γ`. -/
@[expose] def fisherConfidenceSet {Param : Type*} (P : Param → Measure ℝ) (r γ : ℝ) :
    Set Param :=
  {φ : Param | cdf (P φ) r ≤ γ}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fisherConfidenceSet`. -/
lemma fisherConfidenceSet_def {Param : Type*} (P : Param → Measure ℝ) (r γ : ℝ) :
    fisherConfidenceSet P r γ = {φ : Param | cdf (P φ) r ≤ γ} := rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.fisherConfidenceSet`. -/
@[simp, grind =] lemma mem_fisherConfidenceSet_iff {Param : Type*} {P : Param → Measure ℝ}
    {r γ : ℝ} {φ : Param} : φ ∈ fisherConfidenceSet P r γ ↔ cdf (P φ) r ≤ γ := Iff.rfl

/-- **Exact frequentist coverage of Fisher's confidence set**: for every continuous-CDF family `P`,
parameter `φ`, and `γ ∈ [0, 1]`, `(P φ).real {r | φ ∈ fisherConfidenceSet P r γ} = γ`. -/
theorem measureReal_mem_fisherConfidenceSet {Param : Type*} (P : Param → Measure ℝ)
    [∀ φ, IsProbabilityMeasure (P φ)] [∀ φ, HasContinuousCDF id (P φ)] (φ : Param)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    (P φ).real {r : ℝ | φ ∈ fisherConfidenceSet P r γ} = γ := by
  have hpiv := isPivot_cdf_of_hasContinuousCDF P φ
  have hpre : {r : ℝ | φ ∈ fisherConfidenceSet P r γ} = (fun r ↦ cdf (P φ) r) ⁻¹' Iic γ := rfl
  have hprob01 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  rw [hpre, ← map_measureReal_apply (monotone_cdf (P φ)).measurable measurableSet_Iic, hpiv,
    ← uniformMeasure_eq_cond_Icc, ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  rcases eq_or_lt_of_le hγ.1 with rfl | h0
  · simp
  · rw [ite_eq_right (not_le.mpr h0)]
    rcases eq_or_lt_of_le hγ.2 with rfl | h1
    · simp
    · rw [ite_eq_right (not_le.mpr h1)]; ring

/-- Generalized inverse of `φ ↦ cdf (P φ) r` on `IΦ` for levels `u ∈ (0, 1)`. -/
@[expose] noncomputable def fisherFiducialInv (P : ℝ → Measure ℝ) (IΦ : Set ℝ) (r u : ℝ) : ℝ :=
  @dite _ (u ∈ Ioo (0 : ℝ) 1 ∧ ∃ φ ∈ IΦ, cdf (P φ) r = u) (Classical.propDecidable _)
    (fun hu ↦ hu.2.choose) (fun _ ↦ 0)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.fisherFiducialInv`. -/
lemma fisherFiducialInv_def (P : ℝ → Measure ℝ) (IΦ : Set ℝ) (r : ℝ) :
    fisherFiducialInv P IΦ r = fun u ↦
      @dite _ (u ∈ Ioo (0 : ℝ) 1 ∧ ∃ φ ∈ IΦ, cdf (P φ) r = u) (Classical.propDecidable _)
        (fun hu ↦ hu.2.choose) (fun _ ↦ 0) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.fisherFiducialInv`. -/
@[simp, grind =] lemma fisherFiducialInv_apply (P : ℝ → Measure ℝ) (IΦ : Set ℝ) (r u : ℝ) :
    fisherFiducialInv P IΦ r u =
      @dite _ (u ∈ Ioo (0 : ℝ) 1 ∧ ∃ φ ∈ IΦ, cdf (P φ) r = u) (Classical.propDecidable _)
        (fun hu ↦ hu.2.choose) (fun _ ↦ 0) := rfl

/-- For `u ∈ (0, 1)` in the image of `IΦ`, `fisherFiducialInv P IΦ r u ∈ IΦ`. -/
lemma fisherFiducialInv_mem (P : ℝ → Measure ℝ) {IΦ : Set ℝ} {r u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hsurj : SurjOn (fun φ ↦ cdf (P φ) r) IΦ (Ioo (0 : ℝ) 1)) :
    fisherFiducialInv P IΦ r u ∈ IΦ := by
  have hcond : u ∈ Ioo (0 : ℝ) 1 ∧ ∃ φ ∈ IΦ, cdf (P φ) r = u := ⟨hu, hsurj hu⟩
  rw [fisherFiducialInv_apply, dite_eq_left hcond]; exact hcond.2.choose_spec.1

/-- For `u ∈ (0, 1)` in the image of `IΦ`, `cdf (P (fisherFiducialInv P IΦ r u)) r = u`. -/
lemma cdf_fisherFiducialInv (P : ℝ → Measure ℝ) {IΦ : Set ℝ} {r u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hsurj : SurjOn (fun φ ↦ cdf (P φ) r) IΦ (Ioo (0 : ℝ) 1)) :
    cdf (P (fisherFiducialInv P IΦ r u)) r = u := by
  have hcond : u ∈ Ioo (0 : ℝ) 1 ∧ ∃ φ ∈ IΦ, cdf (P φ) r = u := ⟨hu, hsurj hu⟩
  rw [fisherFiducialInv_apply, dite_eq_left hcond]; exact hcond.2.choose_spec.2

/-- Left-inverse property of `fisherFiducialInv` under strict antitonicity on `IΦ`. -/
lemma fisherFiducialInv_cdf {P : ℝ → Measure ℝ} {IΦ : Set ℝ} {r φ : ℝ}
    (hanti : StrictAntiOn (fun ψ ↦ cdf (P ψ) r) IΦ) (hφ : φ ∈ IΦ)
    (hcdf : cdf (P φ) r ∈ Ioo (0 : ℝ) 1) : fisherFiducialInv P IΦ r (cdf (P φ) r) = φ := by
  have hcond : cdf (P φ) r ∈ Ioo (0 : ℝ) 1 ∧ ∃ ψ ∈ IΦ, cdf (P ψ) r = cdf (P φ) r :=
    ⟨hcdf, φ, hφ, rfl⟩
  rw [fisherFiducialInv_apply, dite_eq_left hcond]
  exact hanti.injOn hcond.2.choose_spec.1 hφ hcond.2.choose_spec.2

/-- Order equivalence for `fisherFiducialInv`:
`fisherFiducialInv P IΦ r u ≤ φ ↔ cdf (P φ) r ≤ u`. -/
lemma fisherFiducialInv_le_iff {P : ℝ → Measure ℝ} {IΦ : Set ℝ} {r u φ : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hanti : StrictAntiOn (fun ψ ↦ cdf (P ψ) r) IΦ)
    (hsurj : SurjOn (fun ψ ↦ cdf (P ψ) r) IΦ (Ioo (0 : ℝ) 1)) (hφ : φ ∈ IΦ) :
    fisherFiducialInv P IΦ r u ≤ φ ↔ cdf (P φ) r ≤ u := by
  have hmem := fisherFiducialInv_mem P hu hsurj
  have hval := cdf_fisherFiducialInv P hu hsurj
  simpa only [hval] using (hanti.le_iff_ge hφ hmem).symm

private lemma not_mem_ordConnected_dichotomy {IΦ : Set ℝ} (hIΦ : IΦ.OrdConnected) {φ : ℝ}
    (hφ : φ ∉ IΦ) : (∀ ψ ∈ IΦ, φ < ψ) ∨ (∀ ψ ∈ IΦ, ψ < φ) := by
  by_contra h; push Not at h; obtain ⟨⟨ψ₁, h₁, hle₁⟩, ⟨ψ₂, h₂, hle₂⟩⟩ := h
  exact hφ (hIΦ.out h₁ h₂ ⟨hle₁, hle₂⟩)

/-- Measurability of `fisherFiducialInv P IΦ r` under order-connectedness, strict antitonicity,
and surjectivity onto `(0, 1)`. -/
lemma measurable_fisherFiducialInv {P : ℝ → Measure ℝ} {IΦ : Set ℝ} {r : ℝ}
    (hIΦ : IΦ.OrdConnected) (hanti : StrictAntiOn (fun ψ ↦ cdf (P ψ) r) IΦ)
    (hsurj : SurjOn (fun ψ ↦ cdf (P ψ) r) IΦ (Ioo (0 : ℝ) 1)) :
    Measurable (fisherFiducialInv P IΦ r) := by
  refine measurable_of_Iic fun φ ↦ ?_
  have hsplit : fisherFiducialInv P IΦ r ⁻¹' Iic φ =
      (fisherFiducialInv P IΦ r ⁻¹' Iic φ ∩ Ioo 0 1) ∪
        (fisherFiducialInv P IΦ r ⁻¹' Iic φ ∩ (Ioo 0 1)ᶜ) := by
    ext u; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
  rw [hsplit]
  have hm_compl : MeasurableSet (fisherFiducialInv P IΦ r ⁻¹' Iic φ ∩ (Ioo 0 1)ᶜ) := by
    have hsub : ∀ u ∈ (Ioo (0 : ℝ) 1)ᶜ, fisherFiducialInv P IΦ r u = 0 := fun u hu ↦ by
      rw [fisherFiducialInv_apply, dite_eq_right (fun h ↦ hu h.1)]
    by_cases hφ0 : 0 ≤ φ
    · have heq : fisherFiducialInv P IΦ r ⁻¹' Iic φ ∩ (Ioo 0 1)ᶜ = (Ioo (0 : ℝ) 1)ᶜ :=
        inter_eq_right.mpr fun u hu ↦ by simp only [mem_preimage, mem_Iic, hsub u hu, hφ0]
      rw [heq]; exact measurableSet_Ioo.compl
    · have heq : fisherFiducialInv P IΦ r ⁻¹' Iic φ ∩ (Ioo 0 1)ᶜ = ∅ :=
        eq_empty_of_forall_notMem fun u ⟨hle, hu⟩ ↦ hφ0 ((hsub u hu).symm.trans_le hle)
      rw [heq]; exact MeasurableSet.empty
  refine MeasurableSet.union ?_ hm_compl
  by_cases hφ : φ ∈ IΦ
  · have heq : fisherFiducialInv P IΦ r ⁻¹' Iic φ ∩ Ioo 0 1 = Ici (cdf (P φ) r) ∩ Ioo 0 1 := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, and_congr_left_iff]
      intro hu; exact fisherFiducialInv_le_iff hu hanti hsurj hφ
    rw [heq]; exact measurableSet_Ici.inter measurableSet_Ioo
  · rcases not_mem_ordConnected_dichotomy hIΦ hφ with hbelow | habove
    · have heq : fisherFiducialInv P IΦ r ⁻¹' Iic φ ∩ Ioo 0 1 = ∅ :=
        eq_empty_of_forall_notMem fun u ⟨hle, hu⟩ ↦
          not_lt_of_ge hle (hbelow _ (fisherFiducialInv_mem P hu hsurj))
      rw [heq]; exact MeasurableSet.empty
    · have heq : fisherFiducialInv P IΦ r ⁻¹' Iic φ ∩ Ioo 0 1 = Ioo 0 1 :=
        inter_eq_right.mpr fun u hu ↦ (habove _ (fisherFiducialInv_mem P hu hsurj)).le
      rw [heq]; exact measurableSet_Ioo

/-- Fisher's fiducial distribution pushing `cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1)` forward
along `fisherFiducialInv P IΦ r`. -/
@[expose] noncomputable def fisherFiducialMeasure (P : ℝ → Measure ℝ) (IΦ : Set ℝ) (r : ℝ) :
    Measure ℝ :=
  (cond (volume : Measure ℝ) (Icc (0 : ℝ) 1)).map (fisherFiducialInv P IΦ r)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.fisherFiducialMeasure`. -/
lemma fisherFiducialMeasure_def (P : ℝ → Measure ℝ) (IΦ : Set ℝ) : fisherFiducialMeasure P IΦ =
    fun r ↦ (cond (volume : Measure ℝ) (Icc (0 : ℝ) 1)).map (fisherFiducialInv P IΦ r) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.fisherFiducialMeasure`. -/
@[simp, grind =] lemma fisherFiducialMeasure_apply (P : ℝ → Measure ℝ) (IΦ : Set ℝ) (r : ℝ) :
    fisherFiducialMeasure P IΦ r =
      (cond (volume : Measure ℝ) (Icc (0 : ℝ) 1)).map (fisherFiducialInv P IΦ r) := rfl

private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ u ∂(TauCeti.Probability.uniformMeasure 0 1), u ∈ Ioo (0 : ℝ) 1 := by
  have hatom := isAtomless_uniformMeasure zero_lt_one
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure,
    (TauCeti.Probability.uniformMeasure 0 1).ae_ne 1] with u hu hne1
  exact ⟨hu.1, lt_of_le_of_ne hu.2 hne1⟩

/-- `fisherFiducialMeasure P IΦ r` is a probability measure. -/
lemma isProbabilityMeasure_fisherFiducialMeasure {P : ℝ → Measure ℝ} {IΦ : Set ℝ} {r : ℝ}
    (hIΦ : IΦ.OrdConnected) (hanti : StrictAntiOn (fun ψ ↦ cdf (P ψ) r) IΦ)
    (hsurj : SurjOn (fun ψ ↦ cdf (P ψ) r) IΦ (Ioo (0 : ℝ) 1)) :
    IsProbabilityMeasure (fisherFiducialMeasure P IΦ r) := by
  have hprob01 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  rw [fisherFiducialMeasure_apply, ← uniformMeasure_eq_cond_Icc]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fisherFiducialInv hIΦ hanti hsurj).aemeasurable).mpr inferInstance

/-- `fisherFiducialMeasure P IΦ r` vanishes on singletons. -/
lemma nullSingletonClass_fisherFiducialMeasure {P : ℝ → Measure ℝ} {IΦ : Set ℝ} {r : ℝ}
    (hIΦ : IΦ.OrdConnected) (hanti : StrictAntiOn (fun ψ ↦ cdf (P ψ) r) IΦ)
    (hsurj : SurjOn (fun ψ ↦ cdf (P ψ) r) IΦ (Ioo (0 : ℝ) 1)) :
    NullSingletonClass (fisherFiducialMeasure P IΦ r) := by
  have hatom01 := isAtomless_uniformMeasure zero_lt_one
  refine ⟨fun φ₀ ↦ ?_⟩
  rw [fisherFiducialMeasure_apply, ← uniformMeasure_eq_cond_Icc,
    Measure.map_apply (measurable_fisherFiducialInv hIΦ hanti hsurj) (measurableSet_singleton φ₀)]
  have hsub : fisherFiducialInv P IΦ r ⁻¹' {φ₀} ⊆ {cdf (P φ₀) r} ∪ (Ioo (0 : ℝ) 1)ᶜ := by
    intro u hu
    by_cases hu01 : u ∈ Ioo (0 : ℝ) 1
    · left; have heq : fisherFiducialInv P IΦ r u = φ₀ := hu
      rw [mem_singleton_iff, ← cdf_fisherFiducialInv P hu01 hsurj, heq]
    · exact Or.inr hu01
  exact measure_mono_null hsub
    (measure_union_null (measure_singleton _) (mem_ae_iff.mp ae_mem_Ioo_uniformMeasure_zero_one))

/-- **Fisher's fiducial CDF identity**: for `φ ∈ IΦ`,
`cdf (fisherFiducialMeasure P IΦ r) φ = 1 - cdf (P φ) r`. -/
theorem cdf_fisherFiducialMeasure {P : ℝ → Measure ℝ} {IΦ : Set ℝ} {r φ : ℝ}
    (hIΦ : IΦ.OrdConnected) (hanti : StrictAntiOn (fun ψ ↦ cdf (P ψ) r) IΦ)
    (hsurj : SurjOn (fun ψ ↦ cdf (P ψ) r) IΦ (Ioo (0 : ℝ) 1)) (hφ : φ ∈ IΦ) :
    cdf (fisherFiducialMeasure P IΦ r) φ = 1 - cdf (P φ) r := by
  have hprob01 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hmeas := measurable_fisherFiducialInv hIΦ hanti hsurj
  rw [fisherFiducialMeasure_apply, ← uniformMeasure_eq_cond_Icc,
    Measure.cdf_map (TauCeti.Probability.uniformMeasure 0 1) _ hmeas.aemeasurable φ]
  have hae : (fisherFiducialInv P IΦ r ⁻¹' Iic φ : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      Ici (cdf (P φ) r) := by
    filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
    simp only [mem_preimage, mem_Iic, mem_Ici]
    exact fisherFiducialInv_le_iff hu hanti hsurj hφ
  rw [measureReal_congr hae, measureReal_def,
    TauCeti.Probability.uniformMeasure_Ici zero_lt_one (cdf_nonneg (P φ) r), sub_zero, div_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (cdf_le_one (P φ) r))]

/-- On `IΦ`, `IΦ ∩ fisherConfidenceSet P r γ = {φ ∈ IΦ | φ₀ ≤ φ}` where
`φ₀ = fisherFiducialInv P IΦ r γ` satisfies `cdf (P φ₀) r = γ`. -/
theorem inter_fisherConfidenceSet_eq {P : ℝ → Measure ℝ} {IΦ : Set ℝ} {r γ : ℝ}
    (hanti : StrictAntiOn (fun ψ ↦ cdf (P ψ) r) IΦ)
    (hsurj : SurjOn (fun ψ ↦ cdf (P ψ) r) IΦ (Ioo (0 : ℝ) 1)) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    let φ₀ := fisherFiducialInv P IΦ r γ
    φ₀ ∈ IΦ ∧ cdf (P φ₀) r = γ ∧ IΦ ∩ fisherConfidenceSet P r γ = {φ ∈ IΦ | φ₀ ≤ φ} := by
  refine ⟨fisherFiducialInv_mem P hγ hsurj, cdf_fisherFiducialInv P hγ hsurj, ?_⟩
  ext φ; simp only [mem_inter_iff, mem_fisherConfidenceSet_iff, mem_ofPred_eq, and_congr_right_iff]
  intro hφ
  have hle := hanti.le_iff_ge hφ (fisherFiducialInv_mem P hγ hsurj)
  rwa [cdf_fisherFiducialInv P hγ hsurj] at hle

/-- **Fisher's confidence–fiducial coincidence**: for `γ ∈ (0, 1)`, the fiducial probability of
`IΦ ∩ fisherConfidenceSet P r γ` equals `γ` (matching its exact frequentist coverage). -/
theorem measureReal_fisherFiducialMeasure_inter_fisherConfidenceSet {P : ℝ → Measure ℝ}
    {IΦ : Set ℝ} {r γ : ℝ} (hIΦ : IΦ.OrdConnected)
    (hanti : StrictAntiOn (fun ψ ↦ cdf (P ψ) r) IΦ)
    (hsurj : SurjOn (fun ψ ↦ cdf (P ψ) r) IΦ (Ioo (0 : ℝ) 1)) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    (fisherFiducialMeasure P IΦ r).real (IΦ ∩ fisherConfidenceSet P r γ) = γ := by
  have hprob := isProbabilityMeasure_fisherFiducialMeasure hIΦ hanti hsurj
  have hns := nullSingletonClass_fisherFiducialMeasure hIΦ hanti hsurj
  obtain ⟨hφ₀, hcdf, hset⟩ := inter_fisherConfidenceSet_eq hanti hsurj hγ
  rw [hset]
  have hae_IΦ : ∀ᵐ φ ∂(fisherFiducialMeasure P IΦ r), φ ∈ IΦ := by
    rw [ae_iff, fisherFiducialMeasure_apply, ← uniformMeasure_eq_cond_Icc,
      show {a : ℝ | a ∉ IΦ} = IΦᶜ from rfl,
      Measure.map_apply (measurable_fisherFiducialInv hIΦ hanti hsurj) hIΦ.measurableSet.compl]
    exact measure_mono_null (t := (Ioo (0 : ℝ) 1)ᶜ)
      (fun u hu hmem ↦ hu (fisherFiducialInv_mem P hmem hsurj))
      (mem_ae_iff.mp ae_mem_Ioo_uniformMeasure_zero_one)
  have hae_set : ({φ ∈ IΦ | fisherFiducialInv P IΦ r γ ≤ φ} : Set ℝ)
      =ᵐ[fisherFiducialMeasure P IΦ r] Ici (fisherFiducialInv P IΦ r γ) := by
    filter_upwards [hae_IΦ] with φ hφ; simp only [mem_Ici, hφ, true_and]
  rw [measureReal_congr hae_set, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic (μ := fisherFiducialMeasure P IΦ r)), ← cdf_eq_real,
    cdf_fisherFiducialMeasure hIΦ hanti hsurj hφ₀, hcdf, sub_sub_cancel]

/-- **Intermediate-value surjectivity on `IΦ`**: if `IΦ` is preconnected and `φ ↦ cdf (P φ) r` is
continuous on `IΦ` with limits `1` and `0` along two filters supported in `IΦ`, then `IΦ` surjects
onto `(0, 1)`. -/
theorem surjOn_Ioo_zero_one_of_continuousOn {P : ℝ → Measure ℝ} {IΦ : Set ℝ} {r : ℝ}
    {l₁ l₂ : Filter ℝ} [NeBot l₁] [NeBot l₂] (hIΦ : IsPreconnected IΦ) (hl₁ : l₁ ≤ 𝓟 IΦ)
    (hl₂ : l₂ ≤ 𝓟 IΦ) (hcont : ContinuousOn (fun φ ↦ cdf (P φ) r) IΦ)
    (ht₁ : Tendsto (fun φ ↦ cdf (P φ) r) l₁ (𝓝 1))
    (ht₂ : Tendsto (fun φ ↦ cdf (P φ) r) l₂ (𝓝 0)) :
    SurjOn (fun φ ↦ cdf (P φ) r) IΦ (Ioo (0 : ℝ) 1) :=
  hIΦ.intermediate_value_Ioo hl₂ hl₁ hcont ht₂ ht₁

/-- Intermediate-value surjectivity specialized to an open interval `Set.Ioo a b`. -/
theorem surjOn_Ioo_zero_one_of_continuousOn_Ioo {P : ℝ → Measure ℝ} {a b r : ℝ} (hab : a < b)
    (hcont : ContinuousOn (fun φ ↦ cdf (P φ) r) (Ioo a b))
    (ha : Tendsto (fun φ ↦ cdf (P φ) r) (𝓝[>] a) (𝓝 1))
    (hb : Tendsto (fun φ ↦ cdf (P φ) r) (𝓝[<] b) (𝓝 0)) :
    SurjOn (fun φ ↦ cdf (P φ) r) (Ioo a b) (Ioo (0 : ℝ) 1) :=
  surjOn_Ioo_zero_one_of_continuousOn isPreconnected_Ioo
    (le_principal_iff.mpr (Ioo_mem_nhdsGT hab)) (le_principal_iff.mpr (Ioo_mem_nhdsLT hab))
    hcont ha hb

/-- Intermediate-value surjectivity specialized to `Set.univ : Set ℝ`. -/
theorem surjOn_univ_Ioo_zero_one_of_continuous {P : ℝ → Measure ℝ} {r : ℝ}
    (hcont : Continuous (fun φ ↦ cdf (P φ) r))
    (hbot : Tendsto (fun φ ↦ cdf (P φ) r) atBot (𝓝 1))
    (htop : Tendsto (fun φ ↦ cdf (P φ) r) atTop (𝓝 0)) :
    SurjOn (fun φ ↦ cdf (P φ) r) univ (Ioo (0 : ℝ) 1) :=
  surjOn_Ioo_zero_one_of_continuousOn isPreconnected_univ (by simp) (by simp)
    hcont.continuousOn hbot htop

end FisherDuality

end MonotonicModels

/-! ### 4. Partitionability and Functional Ancillaries -/

section Partitionability

namespace FunctionalAssoc

/-- A functional association is partitionable if any two compatible error sets `fm.compatibleSet x`
and `fm.compatibleSet y` are either equal or disjoint. -/
@[expose] def IsPartitionable {Param Error Sample : Type*} [MeasurableSpace Error]
    (fm : FunctionalAssoc Param Error Sample) : Prop :=
  ∀ x y : Sample, fm.compatibleSet x = fm.compatibleSet y ∨
    Disjoint (fm.compatibleSet x) (fm.compatibleSet y)

/-- Definitional unfolding of `FunctionalAssoc.IsPartitionable`. -/
lemma isPartitionable_def {Param Error Sample : Type*} [MeasurableSpace Error]
    (fm : FunctionalAssoc Param Error Sample) : fm.IsPartitionable =
      (∀ x y : Sample, fm.compatibleSet x = fm.compatibleSet y ∨
        Disjoint (fm.compatibleSet x) (fm.compatibleSet y)) := by rfl

/-- Characterization of `FunctionalAssoc.IsPartitionable`. -/
@[grind =] lemma isPartitionable_iff {Param Error Sample : Type*} [MeasurableSpace Error]
    {fm : FunctionalAssoc Param Error Sample} : fm.IsPartitionable ↔
      ∀ x y : Sample, fm.compatibleSet x = fm.compatibleSet y ∨
        Disjoint (fm.compatibleSet x) (fm.compatibleSet y) := Iff.rfl

/-- Existence of a separating functional ancillary pair `(a, u)` implies partitionability. -/
lemma isPartitionable_of_exists_ancillary {Param Error Sample A : Type*} [MeasurableSpace Error]
    {fm : FunctionalAssoc Param Error Sample} {a : Sample → A} {u : Error → A}
    (h : ∀ x e, e ∈ fm.compatibleSet x ↔ a x = u e) : fm.IsPartitionable := by
  intro x y
  by_cases hxy : a x = a y
  · left; ext e; rw [h x e, h y e, hxy]
  · right; rw [disjoint_left]; exact fun e hx hy ↦ hxy (((h x e).mp hx).trans ((h y e).mp hy).symm)

universe u in
/-- **Partitionability–ancillary equivalence**: `fm.IsPartitionable` holds iff there exist
`A : Type u`, `a : Sample → A`, and `u : Error → A` with `e ∈ fm.compatibleSet x ↔ a x = u e`
(constructed via `Set Error ⊕ Bool` without nonemptiness assumptions). -/
theorem isPartitionable_iff_exists_ancillary {Param : Type*} {Error : Type u} {Sample : Type*}
    [MeasurableSpace Error] {fm : FunctionalAssoc Param Error Sample} :
    fm.IsPartitionable ↔
      ∃ (A : Type u) (a : Sample → A) (u : Error → A),
        ∀ x e, e ∈ fm.compatibleSet x ↔ a x = u e := by
  classical
  refine ⟨fun hp ↦ ?_, fun ⟨_, a, u, h⟩ ↦ isPartitionable_of_exists_ancillary h⟩
  refine ⟨Set Error ⊕ Bool,
    fun x ↦ if (fm.compatibleSet x).Nonempty then Sum.inl (fm.compatibleSet x) else Sum.inr true,
    fun e ↦ if he : ∃ x, e ∈ fm.compatibleSet x
      then Sum.inl (fm.compatibleSet he.choose) else Sum.inr false,
    fun x e ↦ ⟨fun hxe ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hx : (fm.compatibleSet x).Nonempty := ⟨e, hxe⟩
    have he : ∃ y, e ∈ fm.compatibleSet y := ⟨x, hxe⟩
    dsimp only; rw [ite_eq_left hx, dite_eq_left he]; congr 1
    exact (hp x he.choose).resolve_right fun hdisj ↦ disjoint_left.mp hdisj hxe he.choose_spec
  · dsimp only at heq
    by_cases hx : (fm.compatibleSet x).Nonempty
    · rw [ite_eq_left hx] at heq
      by_cases he : ∃ y, e ∈ fm.compatibleSet y
      · rw [dite_eq_left he] at heq; rw [Sum.inl.inj heq]; exact he.choose_spec
      · rw [dite_eq_right he] at heq; cases heq
    · rw [ite_eq_right hx] at heq
      by_cases he : ∃ y, e ∈ fm.compatibleSet y
      · rw [dite_eq_left he] at heq; cases heq
      · rw [dite_eq_right he] at heq; cases heq

/-- Any pair `(a, u)` satisfying `e ∈ fm.compatibleSet x ↔ a x = u e` satisfies
`a (fm.map θ e) = u e`. -/
theorem ancillary_map_eq {Param Error Sample A : Type*} [MeasurableSpace Error]
    {fm : FunctionalAssoc Param Error Sample} {a : Sample → A} {u : Error → A}
    (h : ∀ x e, e ∈ fm.compatibleSet x ↔ a x = u e) (θ : Param) (e : Error) :
    a (fm.map θ e) = u e := (h (fm.map θ e) e).mp ⟨θ, rfl⟩

/-- **Genuine ancillarity**: if `(a, u)` characterizes compatibility, then
`(fm.samplingMeasure θ).map a = fm.errorMeasure.map u`, independent of `θ`. -/
theorem samplingMeasure_map_of_ancillary {Param Error Sample A : Type*} [MeasurableSpace Error]
    [MeasurableSpace Sample] [MeasurableSpace A] {fm : FunctionalAssoc Param Error Sample}
    {a : Sample → A} {u : Error → A} (h : ∀ x e, e ∈ fm.compatibleSet x ↔ a x = u e)
    (θ : Param) (hm : AEMeasurable (fm.map θ) fm.errorMeasure)
    (ha : AEMeasurable a (fm.samplingMeasure θ)) :
    (fm.samplingMeasure θ).map a = fm.errorMeasure.map u := by
  rw [samplingMeasure_apply,
    AEMeasurable.map_map_of_aemeasurable (by simpa [samplingMeasure_apply] using ha) hm]
  congr 1; funext e; exact fm.ancillary_map_eq h θ e

/-- **Essential uniqueness of functional ancillaries**: any two ancillary pairs `(a₁, u₁)` and
`(a₂, u₂)` induce the same equality relation on observations with nonempty compatible sets. -/
theorem ancillary_essential_uniqueness {Param Error Sample A₁ A₂ : Type*} [MeasurableSpace Error]
    {fm : FunctionalAssoc Param Error Sample} {a₁ : Sample → A₁} {u₁ : Error → A₁}
    {a₂ : Sample → A₂} {u₂ : Error → A₂}
    (h₁ : ∀ x e, e ∈ fm.compatibleSet x ↔ a₁ x = u₁ e)
    (h₂ : ∀ x e, e ∈ fm.compatibleSet x ↔ a₂ x = u₂ e)
    {x₁ x₂ : Sample} (hx₁ : (fm.compatibleSet x₁).Nonempty)
    (hx₂ : (fm.compatibleSet x₂).Nonempty) : a₁ x₁ = a₁ x₂ ↔ a₂ x₁ = a₂ x₂ := by
  constructor
  · intro ha₁; obtain ⟨e₁, he₁⟩ := hx₁
    have he₁₂ : e₁ ∈ fm.compatibleSet x₂ := (h₁ x₂ e₁).mpr (ha₁.symm.trans ((h₁ x₁ e₁).mp he₁))
    exact ((h₂ x₁ e₁).mp he₁).trans ((h₂ x₂ e₁).mp he₁₂).symm
  · intro ha₂; obtain ⟨e₂, he₂⟩ := hx₂
    have he₂₁ : e₂ ∈ fm.compatibleSet x₁ := (h₂ x₁ e₂).mpr (ha₂.trans ((h₂ x₂ e₂).mp he₂))
    exact ((h₁ x₁ e₂).mp he₂₁).trans ((h₁ x₂ e₂).mp he₂).symm

/-- Every simple functional association is partitionable. -/
lemma IsSimple.isPartitionable {Param Error Sample : Type*} [MeasurableSpace Error]
    {fm : FunctionalAssoc Param Error Sample} (h : fm.IsSimple) : fm.IsPartitionable :=
  fun x y ↦ Or.inl (by rw [h.compatibleSet_eq_univ x, h.compatibleSet_eq_univ y])

end FunctionalAssoc

end Partitionability

/-! ### 5. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Real location functional association `map θ e = θ + e` with error measure `P₀`. -/
def locationFunctionalAssoc (P₀ : Measure ℝ) : FunctionalAssoc ℝ ℝ ℝ where
  map θ e := θ + e
  errorMeasure := P₀

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.locationFunctionalAssoc`. -/
lemma locationFunctionalAssoc_def (P₀ : Measure ℝ) :
    locationFunctionalAssoc P₀ = ⟨fun θ e ↦ θ + e, P₀⟩ := by rfl

/-- Structural map evaluation of `PaperLib.ProbabilityTheory.locationFunctionalAssoc`. -/
@[simp, grind =] lemma locationFunctionalAssoc_map (P₀ : Measure ℝ) (θ e : ℝ) :
    (locationFunctionalAssoc P₀).map θ e = θ + e := by rfl

/-- Error measure projection of `PaperLib.ProbabilityTheory.locationFunctionalAssoc`. -/
@[simp, grind =] lemma locationFunctionalAssoc_errorMeasure (P₀ : Measure ℝ) :
    (locationFunctionalAssoc P₀).errorMeasure = P₀ := by rfl

/-- The real location functional association is simple. -/
theorem isSimple_locationFunctionalAssoc (P₀ : Measure ℝ) :
    (locationFunctionalAssoc P₀).IsSimple := fun x e ↦
  ⟨x - e, by simp, fun θ hθ ↦ by dsimp only at hθ; rw [locationFunctionalAssoc_map] at hθ; linarith⟩

/-- The real location functional association is pivotal via `g x θ = x - θ`. -/
theorem isPivotal_locationFunctionalAssoc (P₀ : Measure ℝ) :
    (locationFunctionalAssoc P₀).IsPivotal := ⟨fun x θ ↦ x - θ, fun θ e ↦ by simp⟩

/-- The real location functional association is partitionable. -/
theorem isPartitionable_locationFunctionalAssoc (P₀ : Measure ℝ) :
    (locationFunctionalAssoc P₀).IsPartitionable :=
  (isSimple_locationFunctionalAssoc P₀).isPartitionable

/-- For every `e`, `θ ↦ (locationFunctionalAssoc P₀).map θ e` is strictly increasing. -/
theorem strictMono_locationFunctionalAssoc (P₀ : Measure ℝ) (e : ℝ) :
    StrictMono (fun θ ↦ (locationFunctionalAssoc P₀).map θ e) :=
  fun _ _ h ↦ by simp only [locationFunctionalAssoc_map]; linarith

/-- In `locationFunctionalAssoc (cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1))`, the fiducial and
sampling CDFs satisfy `cdf (fm.fiducialMeasure h x) θ = 1 - cdf (fm.samplingMeasure θ) x`. -/
theorem cdf_fiducialMeasure_locationFunctionalAssoc_uniform (x θ : ℝ) :
    let fm := locationFunctionalAssoc (cond (volume : Measure ℝ) (Icc (0 : ℝ) 1))
    cdf (fm.fiducialMeasure (isSimple_locationFunctionalAssoc _) x) θ =
      1 - cdf (fm.samplingMeasure θ) x := by
  intro fm
  have hprob01 : IsProbabilityMeasure (cond (volume : Measure ℝ) (Icc (0 : ℝ) 1)) := by
    rw [← uniformMeasure_eq_cond_Icc]
    exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have : IsProbabilityMeasure fm.errorMeasure := hprob01
  have hm : ∀ φ : ℝ, AEMeasurable (fm.map φ) fm.errorMeasure := fun φ ↦
    (measurable_id.const_add φ).aemeasurable
  have hns : NullSingletonClass (fm.samplingMeasure θ) := by
    have hatom := isAtomless_uniformMeasure zero_lt_one
    refine ⟨fun y ↦ ?_⟩
    rw [FunctionalAssoc.samplingMeasure_apply, locationFunctionalAssoc_errorMeasure,
      ← uniformMeasure_eq_cond_Icc, show fm.map θ = fun e ↦ θ + e from rfl,
      Measure.map_apply (measurable_const_add θ) (measurableSet_singleton y)]
    have hpre : (fun e : ℝ ↦ θ + e) ⁻¹' {y} = {y - θ} := by
      ext e; simp only [mem_preimage, mem_singleton_iff]; constructor <;> intro h <;> linarith
    rw [hpre]; exact measure_singleton (y - θ)
  exact fm.cdf_fiducialMeasure_eq_one_sub_cdf_of_strictMono
    (isSimple_locationFunctionalAssoc _) (strictMono_locationFunctionalAssoc _) hm x θ

/-- Dawid's positive-parameter location association `map θ e = θ + e` with
`Param = {θ : ℝ // 0 < θ}`. -/
def posLocationFunctionalAssoc (P₀ : Measure ℝ) :
    FunctionalAssoc {θ : ℝ // 0 < θ} ℝ ℝ where
  map θ e := (θ : ℝ) + e
  errorMeasure := P₀

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.posLocationFunctionalAssoc`. -/
lemma posLocationFunctionalAssoc_def (P₀ : Measure ℝ) :
    posLocationFunctionalAssoc P₀ = ⟨fun θ e ↦ (θ : ℝ) + e, P₀⟩ := by rfl

/-- Structural map evaluation of `PaperLib.ProbabilityTheory.posLocationFunctionalAssoc`. -/
@[simp, grind =] lemma posLocationFunctionalAssoc_map (P₀ : Measure ℝ) (θ : {θ : ℝ // 0 < θ})
    (e : ℝ) : (posLocationFunctionalAssoc P₀).map θ e = (θ : ℝ) + e := by rfl

/-- Error measure projection of `PaperLib.ProbabilityTheory.posLocationFunctionalAssoc`. -/
@[simp, grind =] lemma posLocationFunctionalAssoc_errorMeasure (P₀ : Measure ℝ) :
    (posLocationFunctionalAssoc P₀).errorMeasure = P₀ := by rfl

/-- In `posLocationFunctionalAssoc P₀`, `compatibleSet x = Set.Iio x`. -/
lemma compatibleSet_posLocationFunctionalAssoc (P₀ : Measure ℝ) (x : ℝ) :
    (posLocationFunctionalAssoc P₀).compatibleSet x = Iio x := by
  ext e; simp only [FunctionalAssoc.mem_compatibleSet_iff, posLocationFunctionalAssoc_map, mem_Iio]
  exact ⟨fun ⟨θ, hθ⟩ ↦ by linarith [θ.2], fun hex ↦ ⟨⟨x - e, sub_pos.mpr hex⟩, by ring⟩⟩

/-- Dawid's positive-parameter location association is invertible and pivotal, yet NOT partitionable
(Dawid Example 7.5). -/
theorem not_isPartitionable_posLocationFunctionalAssoc (P₀ : Measure ℝ) :
    (posLocationFunctionalAssoc P₀).IsInvertible ∧
      (posLocationFunctionalAssoc P₀).IsPivotal ∧
      ¬ (posLocationFunctionalAssoc P₀).IsPartitionable := by
  refine ⟨fun e θ₁ θ₂ h ↦ Subtype.ext (by simpa using h),
    ⟨fun x θ ↦ x - (θ : ℝ), fun θ e ↦ by simp⟩, fun hp ↦ ?_⟩
  rcases hp 1 2 with heq | hdisj
  · rw [compatibleSet_posLocationFunctionalAssoc, compatibleSet_posLocationFunctionalAssoc] at heq
    have h1 : (1 : ℝ) ∈ Iio (2 : ℝ) := by norm_num
    rw [← heq] at h1; exact lt_irrefl (1 : ℝ) h1
  · rw [compatibleSet_posLocationFunctionalAssoc, compatibleSet_posLocationFunctionalAssoc] at hdisj
    exact disjoint_left.mp hdisj (by norm_num : (0 : ℝ) ∈ Iio 1) (by norm_num : (0 : ℝ) ∈ Iio 2)

/-- Non-pivotal strictly increasing simple association `map θ (e₁, e₂, e₃) = (θ * e₁ + e₃) / e₂`
on positive `(e₁, e₂)` and `e₃ : ℝ`. -/
noncomputable def nonPivotalMonoAssoc
    (P₀ : Measure ({e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ)) :
    FunctionalAssoc ℝ ({e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ) ℝ where
  map θ e := (θ * e.1.1 + e.2.2) / e.2.1.1
  errorMeasure := P₀

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.nonPivotalMonoAssoc`. -/
lemma nonPivotalMonoAssoc_def (P₀ : Measure ({e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ)) :
    nonPivotalMonoAssoc P₀ = ⟨fun θ e ↦ (θ * e.1.1 + e.2.2) / e.2.1.1, P₀⟩ := by rfl

/-- Structural map evaluation of `PaperLib.ProbabilityTheory.nonPivotalMonoAssoc`. -/
@[simp, grind =] lemma nonPivotalMonoAssoc_map
    (P₀ : Measure ({e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ)) (θ : ℝ)
    (e : {e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ) :
    (nonPivotalMonoAssoc P₀).map θ e = (θ * e.1.1 + e.2.2) / e.2.1.1 := by rfl

/-- Error measure projection of `PaperLib.ProbabilityTheory.nonPivotalMonoAssoc`. -/
@[simp, grind =] lemma nonPivotalMonoAssoc_errorMeasure
    (P₀ : Measure ({e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ)) :
    (nonPivotalMonoAssoc P₀).errorMeasure = P₀ := by rfl

/-- `nonPivotalMonoAssoc P₀` is strictly increasing in `θ` for every error triple. -/
theorem strictMono_nonPivotalMonoAssoc
    (P₀ : Measure ({e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ))
    (e : {e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ) :
    StrictMono (fun θ ↦ (nonPivotalMonoAssoc P₀).map θ e) := fun _ _ hlt ↦ by
  simp only [nonPivotalMonoAssoc_map]
  exact div_lt_div_of_pos_right (by linarith [mul_lt_mul_of_pos_right hlt e.1.2]) e.2.1.2

/-- `nonPivotalMonoAssoc P₀` is simple. -/
theorem isSimple_nonPivotalMonoAssoc
    (P₀ : Measure ({e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ)) :
    (nonPivotalMonoAssoc P₀).IsSimple := fun x e ↦ by
  have he₁ : e.1.1 ≠ 0 := e.1.2.ne'
  have he₂ : e.2.1.1 ≠ 0 := e.2.1.2.ne'
  refine ⟨(x * e.2.1.1 - e.2.2) / e.1.1, ?_, fun θ hθ ↦ ?_⟩
  · simp only [nonPivotalMonoAssoc_map]; field_simp [he₁, he₂]; ring
  · dsimp only at hθ; rw [nonPivotalMonoAssoc_map, div_eq_iff he₂] at hθ
    field_simp [he₁]; linarith

/-- `nonPivotalMonoAssoc P₀` is NOT pivotal. -/
theorem not_isPivotal_nonPivotalMonoAssoc
    (P₀ : Measure ({e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ)) :
    ¬ (nonPivotalMonoAssoc P₀).IsPivotal := by
  rintro ⟨g, hg⟩
  let e₁ : {e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ :=
    (⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩, 0)
  let e₂ : {e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ :=
    (⟨2, zero_lt_two⟩, ⟨1, zero_lt_one⟩, 0)
  have hm₁ : (nonPivotalMonoAssoc P₀).map 0 e₁ = 0 := by simp [e₁]
  have hm₂ : (nonPivotalMonoAssoc P₀).map 0 e₂ = 0 := by simp [e₂]
  have heq : e₁ = e₂ := calc
    e₁ = g ((nonPivotalMonoAssoc P₀).map 0 e₁) 0 := (hg 0 e₁).symm
    _ = g ((nonPivotalMonoAssoc P₀).map 0 e₂) 0 := by rw [hm₁, hm₂]
    _ = e₂ := hg 0 e₂
  have h12 : (1 : ℝ) = 2 := congrArg (fun e ↦ e.1.1) heq
  norm_num at h12

/-- Existence of a genuine continuous-error probability functional association that is simple and
strictly increasing in `θ`, yet not pivotal. -/
theorem exists_simple_strictMono_not_isPivotal :
    ∃ fm : FunctionalAssoc ℝ ({e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ) ℝ,
      IsProbabilityMeasure fm.errorMeasure ∧ fm.IsSimple ∧ ¬ fm.IsPivotal ∧
        ∀ e, StrictMono (fun θ ↦ fm.map θ e) := by
  let pushPos : ℝ → {x : ℝ // 0 < x} :=
    fun x ↦ ⟨max 1 x, lt_of_lt_of_le zero_lt_one (le_max_left 1 x)⟩
  have hmeas : Measurable pushPos := (measurable_const.max measurable_id).subtype_mk
  let μpos : Measure {x : ℝ // 0 < x} := (TauCeti.Probability.uniformMeasure 1 2).map pushPos
  have hprob_12 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := 1) (b := 2)
    (by norm_num)
  have hprob_01 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hprob_pos : IsProbabilityMeasure μpos :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  let P₀ : Measure ({e₁ : ℝ // 0 < e₁} × {e₂ : ℝ // 0 < e₂} × ℝ) :=
    μpos.prod (μpos.prod (TauCeti.Probability.uniformMeasure 0 1))
  have hprob_P₀ : IsProbabilityMeasure P₀ := inferInstance
  exact ⟨nonPivotalMonoAssoc P₀, hprob_P₀, isSimple_nonPivotalMonoAssoc P₀,
    not_isPivotal_nonPivotalMonoAssoc P₀, strictMono_nonPivotalMonoAssoc P₀⟩

/-- Uniform location sampling family
`uniformLocationFamily φ = cond (volume : Measure ℝ) (Set.Icc φ (φ + 1))`. -/
noncomputable def uniformLocationFamily (φ : ℝ) : Measure ℝ :=
  cond (volume : Measure ℝ) (Icc φ (φ + 1))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.uniformLocationFamily`. -/
lemma uniformLocationFamily_def :
    uniformLocationFamily = fun φ ↦ cond (volume : Measure ℝ) (Icc φ (φ + 1)) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.uniformLocationFamily`. -/
@[simp, grind =] lemma uniformLocationFamily_apply (φ : ℝ) :
    uniformLocationFamily φ = cond (volume : Measure ℝ) (Icc φ (φ + 1)) := by rfl

/-- Each member of `uniformLocationFamily` is a probability measure. -/
instance isProbabilityMeasure_uniformLocationFamily (φ : ℝ) :
    IsProbabilityMeasure (uniformLocationFamily φ) := by
  rw [uniformLocationFamily_apply, ← uniformMeasure_eq_cond_Icc]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (lt_add_one φ)

/-- Each member of `uniformLocationFamily` has a continuous CDF. -/
instance hasContinuousCDF_uniformLocationFamily (φ : ℝ) :
    HasContinuousCDF id (uniformLocationFamily φ) := by
  have hlaw : pdf.IsUniform (id : ℝ → ℝ) (Icc φ (φ + 1)) (uniformLocationFamily φ) :=
    ⟨measurable_id.aemeasurable, by simp⟩
  exact hlaw.hasContinuousCDF_of_Icc (lt_add_one φ)

private lemma cdf_uniformLocationFamily_of_mem {r φ : ℝ} (hφ : φ ∈ Ioo (r - 1) r) :
    cdf (uniformLocationFamily φ) r = r - φ := by
  rw [uniformLocationFamily_apply, ← uniformMeasure_eq_cond_Icc,
    TauCeti.Probability.cdf_uniformMeasure (lt_add_one φ) r,
    ite_eq_right (not_le.mpr hφ.2), ite_eq_right (not_le.mpr (by linarith [hφ.1]))]
  ring

private lemma strictAntiOn_uniformLocationFamily (r : ℝ) :
    StrictAntiOn (fun φ ↦ cdf (uniformLocationFamily φ) r) (Ioo (r - 1) r) := fun _ h₁ _ h₂ hlt ↦ by
  dsimp only; rw [cdf_uniformLocationFamily_of_mem h₁, cdf_uniformLocationFamily_of_mem h₂]
  linarith

private lemma surjOn_uniformLocationFamily (r : ℝ) :
    SurjOn (fun φ ↦ cdf (uniformLocationFamily φ) r) (Ioo (r - 1) r) (Ioo (0 : ℝ) 1) := by
  intro u hu; refine ⟨r - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩; dsimp only
  rw [cdf_uniformLocationFamily_of_mem ⟨by linarith [hu.2], by linarith [hu.1]⟩]; ring

/-- In the uniform location family, Fisher's fiducial CDF on `(r - 1, r)` equals `1 - (r - φ)`. -/
theorem cdf_fisherFiducialMeasure_uniformLocationFamily {r φ : ℝ} (hφ : φ ∈ Ioo (r - 1) r) :
    cdf (fisherFiducialMeasure uniformLocationFamily (Ioo (r - 1) r) r) φ = 1 - (r - φ) := by
  rw [cdf_fisherFiducialMeasure ordConnected_Ioo (strictAntiOn_uniformLocationFamily r)
    (surjOn_uniformLocationFamily r) hφ, cdf_uniformLocationFamily_of_mem hφ]

/-- In the uniform location family, for `γ ∈ (0, 1)`, Fisher's confidence set on `(r - 1, r)` has
both fiducial probability `γ` and exact frequentist coverage `γ`. -/
theorem measureReal_fisherFiducialMeasure_uniformLocationFamily (r : ℝ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    (fisherFiducialMeasure uniformLocationFamily (Ioo (r - 1) r) r).real
      (Ioo (r - 1) r ∩ fisherConfidenceSet uniformLocationFamily r γ) = γ ∧
    ∀ φ, (uniformLocationFamily φ).real
      {x : ℝ | φ ∈ fisherConfidenceSet uniformLocationFamily x γ} = γ :=
  ⟨measureReal_fisherFiducialMeasure_inter_fisherConfidenceSet ordConnected_Ioo
    (strictAntiOn_uniformLocationFamily r) (surjOn_uniformLocationFamily r) hγ,
   fun φ ↦ measureReal_mem_fisherConfidenceSet uniformLocationFamily φ (Ioo_subset_Icc_self hγ)⟩

end Witnesses

end PaperLib.ProbabilityTheory
