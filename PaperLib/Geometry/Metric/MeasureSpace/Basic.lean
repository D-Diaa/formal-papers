module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.Isometry
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.ExtendFrom

/-!
# Gromov Metric Measure Spaces, Distance-Matrix Laws, and Reconstruction

This module develops the foundational carrier and classification theory of Gromov metric measure
spaces (mm-spaces): complete separable metric spaces equipped with Borel probability measures,
considered up to measure-preserving isometry between their topological supports.

## Main declarations

* `GromovMM.MetricMeasureSpace`: universe-polymorphic bundled complete separable Borel metric
  space equipped with a Borel probability measure, with canonical bridge `toTauCeti` to
  `TauCeti.MetricMeasureSpace` and topological support reduction `supportSpace`.
* `GromovMM.MMIso` and `GromovMM.IsMMIsomorphic`: bundled and propositional mm-isomorphism via
  measure-preserving bijective isometries between topological supports, together with the quotient
  type `GromovMM.MMClass` of mm-isomorphism classes.
* `GromovMM.MetricMeasureSpace.mapLipschitz`: functorial pushforward of an mm-space along a
  `1`-Lipschitz map into a complete separable Borel metric space.
* `GromovMM.distanceMatrix` and `GromovMM.distanceMatrixLaw`: Gromov's `k`-point distance-matrix
  map and pushforward law on `Matrix (Fin k) (Fin k) ℝ`, with permutation invariance, submatrix
  projective consistency, support invariance, and `1`-Lipschitz coupling monotonicity.
* `GromovMM.isMMIsomorphic_iff_forall_distanceMatrixLaw_eq`: Gromov's reconstruction theorem
  characterizing mm-isomorphism of arbitrary Polish Borel probability metric spaces (allowing
  atoms and proper closed supports) by equality of all finite `k`-point distance-matrix laws.
* `GromovMM.pointSpace`, `GromovMM.unitPointSpace`, `GromovMM.twoPointSpace`,
  `GromovMM.unitIntervalSpace`, `GromovMM.gaussianSpace`, and
  `GromovMM.not_isMMIsomorphic_unitPointSpace_twoPointSpace`: canonical examples and separation
  witnesses.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace GromovMM

universe u v w

/-! ### 1. Gromov Metric Measure Spaces and Topological Support Reduction -/

/-- A **Gromov metric measure space** (mm-space) consists of a complete separable metric space
equipped with its Borel `σ`-algebra and a Borel probability measure. Atoms and proper closed
supports are permitted. -/
structure MetricMeasureSpace : Type (u + 1) where
  /-- The underlying complete separable metric carrier. -/
  carrier : Type u
  /-- The metric structure on `carrier`. -/
  [metricSpace : MetricSpace carrier]
  /-- Completeness of `carrier`. -/
  [completeSpace : CompleteSpace carrier]
  /-- Separability of `carrier`. -/
  [separableSpace : TopologicalSpace.SeparableSpace carrier]
  /-- The measurable structure on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- Compatibility of `measurableSpace` with the Borel `σ`-algebra of `metricSpace`. -/
  [borelSpace : BorelSpace carrier]
  /-- The Borel probability measure on `carrier`. -/
  measure : Measure carrier
  /-- Witness that `measure` has total mass `1`. -/
  [isProbabilityMeasure : IsProbabilityMeasure measure]

namespace MetricMeasureSpace

/-- Coercion of a `MetricMeasureSpace` to its underlying carrier type. -/
instance instCoeSort : CoeSort MetricMeasureSpace.{u} (Type u) := ⟨MetricMeasureSpace.carrier⟩

instance instMetricSpace (X : MetricMeasureSpace.{u}) : MetricSpace X := X.metricSpace

instance instCompleteSpace (X : MetricMeasureSpace.{u}) : CompleteSpace X := X.completeSpace

instance instSeparableSpace (X : MetricMeasureSpace.{u}) :
    TopologicalSpace.SeparableSpace X := X.separableSpace

instance instSecondCountableTopology (X : MetricMeasureSpace.{u}) :
    SecondCountableTopology X := UniformSpace.secondCountable_of_separable X

instance instPolishSpace (X : MetricMeasureSpace.{u}) : PolishSpace X := inferInstance

instance instMeasurableSpace (X : MetricMeasureSpace.{u}) : MeasurableSpace X := X.measurableSpace

instance instBorelSpace (X : MetricMeasureSpace.{u}) : BorelSpace X := X.borelSpace

instance instStandardBorelSpace (X : MetricMeasureSpace.{u}) : StandardBorelSpace X :=
  inferInstance

instance instIsProbabilityMeasure (X : MetricMeasureSpace.{u}) :
    IsProbabilityMeasure X.measure := X.isProbabilityMeasure

/-- Every Gromov metric measure space has a nonempty carrier. -/
instance instNonempty (X : MetricMeasureSpace.{u}) : Nonempty X :=
  nonempty_of_isProbabilityMeasure X.measure

/-- Construct a `MetricMeasureSpace` from an explicit complete separable Borel metric space and a
Borel probability measure. -/
def ofProbabilityMeasure {α : Type u} [MetricSpace α] [CompleteSpace α]
    [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : MetricMeasureSpace.{u} :=
  { carrier := α, measure := μ }

@[simp] theorem ofProbabilityMeasure_carrier {α : Type u} [MetricSpace α] [CompleteSpace α]
    [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : (ofProbabilityMeasure μ).carrier = α := rfl

@[simp] theorem ofProbabilityMeasure_measure {α : Type u} [MetricSpace α] [CompleteSpace α]
    [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : (ofProbabilityMeasure μ).measure = μ := rfl

/-- Canonical forgetful view of a Gromov probability mm-space as a boundedly-finite
`TauCeti.MetricMeasureSpace`. -/
def toTauCeti (X : MetricMeasureSpace.{u}) : TauCeti.MetricMeasureSpace X :=
  TauCeti.MetricMeasureSpace.ofFinite X.measure

@[simp] theorem toTauCeti_reference (X : MetricMeasureSpace.{u}) :
    X.toTauCeti.reference = X.measure := TauCeti.MetricMeasureSpace.reference_ofFinite X.measure

/-- The topological support `supp μ_X ⊆ X` of the probability measure of `X`. -/
def support (X : MetricMeasureSpace.{u}) : Set X := X.measure.support

theorem support_def (X : MetricMeasureSpace.{u}) : X.support = X.measure.support := rfl

/-- The topological support of an mm-space is closed. -/
theorem isClosed_support (X : MetricMeasureSpace.{u}) : IsClosed X.support :=
  Measure.isClosed_support

/-- The topological support of an mm-space is Borel measurable. -/
theorem measurableSet_support (X : MetricMeasureSpace.{u}) : MeasurableSet X.support :=
  X.isClosed_support.measurableSet

instance instCompleteSpaceSupport (X : MetricMeasureSpace.{u}) : CompleteSpace X.support :=
  X.isClosed_support.isComplete.completeSpace_coe

/-- The complement of the topological support has measure `0`. -/
@[simp] theorem measure_compl_support (X : MetricMeasureSpace.{u}) : X.measure X.supportᶜ = 0 :=
  Measure.measure_compl_support

/-- The topological support carries full probability mass `1`. -/
@[simp] theorem measure_support_eq_one (X : MetricMeasureSpace.{u}) : X.measure X.support = 1 := by
  have h := measure_add_measure_compl X.measurableSet_support (μ := X.measure)
  rwa [X.measure_compl_support, add_zero, measure_univ] at h

/-- The topological support of any mm-space is nonempty. -/
theorem support_nonempty (X : MetricMeasureSpace.{u}) : X.support.Nonempty :=
  nonempty_of_measure_ne_zero (by rw [X.measure_support_eq_one]; exact one_ne_zero)

instance instNonemptySupport (X : MetricMeasureSpace.{u}) : Nonempty X.support :=
  X.support_nonempty.to_subtype

/-- The restricted Borel probability measure on the subtype `X.support`. -/
def supportMeasure (X : MetricMeasureSpace.{u}) : Measure X.support :=
  X.measure.comap Subtype.val

theorem supportMeasure_def (X : MetricMeasureSpace.{u}) :
    X.supportMeasure = X.measure.comap Subtype.val := rfl

theorem supportMeasure_apply (X : MetricMeasureSpace.{u}) (s : Set X.support) :
    X.supportMeasure s = X.measure (Subtype.val '' s) := by
  rw [supportMeasure_def, comap_subtype_coe_apply X.measurableSet_support]

/-- Pushing `X.supportMeasure` forward along subtype inclusion recovers `X.measure`. -/
@[simp] theorem map_supportMeasure (X : MetricMeasureSpace.{u}) :
    X.supportMeasure.map (Subtype.val : X.support → X) = X.measure := by
  rw [supportMeasure_def, map_comap_subtype_coe X.measurableSet_support]
  exact Measure.restrict_eq_self_of_ae_mem X.measure.support_mem_ae

/-- Subtype inclusion `(↑) : X.support → X` is measure-preserving from `X.supportMeasure` to
`X.measure`. -/
theorem measurePreserving_subtype_support (X : MetricMeasureSpace.{u}) :
    MeasurePreserving (Subtype.val : X.support → X) X.supportMeasure X.measure :=
  ⟨measurable_subtype_coe, X.map_supportMeasure⟩

instance instIsProbabilityMeasureSupportMeasure (X : MetricMeasureSpace.{u}) :
    IsProbabilityMeasure X.supportMeasure where
  measure_univ := by
    rw [X.supportMeasure_apply, image_univ, Subtype.range_coe, X.measure_support_eq_one]

instance instIsOpenPosMeasureSupportMeasure (X : MetricMeasureSpace.{u}) :
    X.supportMeasure.IsOpenPosMeasure where
  open_pos U hU := by
    rintro ⟨x, hx⟩; obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
    rw [X.supportMeasure_apply, Subtype.image_preimage_coe, inter_comm,
      measure_inter_conull X.measure_compl_support]
    exact ((Measure.mem_support_iff_forall x.1).mp x.2 O (hO.mem_nhds hx)).ne'

/-- On `X.support`, the restricted measure has full topological support `Set.univ`. -/
@[simp] theorem support_supportMeasure (X : MetricMeasureSpace.{u}) :
    X.supportMeasure.support = Set.univ := Measure.support_eq_univ

/-- The canonical full-support reduction `(supp μ_X, d|_{supp μ_X}, μ_X|_{supp μ_X})` of an
mm-space `X`. -/
def supportSpace (X : MetricMeasureSpace.{u}) : MetricMeasureSpace.{u} :=
  { carrier := X.support, measure := X.supportMeasure }

@[simp] theorem supportSpace_carrier (X : MetricMeasureSpace.{u}) :
    X.supportSpace.carrier = X.support := rfl

@[simp] theorem supportSpace_measure (X : MetricMeasureSpace.{u}) :
    X.supportSpace.measure = X.supportMeasure := rfl

@[simp] theorem support_supportSpace (X : MetricMeasureSpace.{u}) :
    X.supportSpace.support = Set.univ := X.support_supportMeasure

end MetricMeasureSpace

/-! ### 2. Measure-Preserving Isometries on Supports (`MMIso` and `IsMMIsomorphic`) -/

/-- A bundled **mm-isomorphism** between two Gromov mm-spaces `X` and `Y`: a bijective isometry
`X.support ≃ᵢ Y.support` between their topological supports pushing `X.supportMeasure` forward to
`Y.supportMeasure`. -/
structure MMIso (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    Type (max u v) where
  /-- The underlying bijective isometry between the topological supports. -/
  toIsometryEquiv : X.support ≃ᵢ Y.support
  /-- Pushforward preservation of the restricted support probability measures. -/
  map_supportMeasure_eq : Measure.map toIsometryEquiv X.supportMeasure = Y.supportMeasure

namespace MMIso

variable {X : MetricMeasureSpace.{u}} {Y : MetricMeasureSpace.{v}}
  {Z : MetricMeasureSpace.{w}}

/-- `EquivLike` instance identifying `MMIso X Y` with bijections `X.support → Y.support`. -/
instance instEquivLike : EquivLike (MMIso X Y) X.support Y.support where
  coe e := e.toIsometryEquiv
  inv e := e.toIsometryEquiv.symm
  left_inv e := e.toIsometryEquiv.left_inv
  right_inv e := e.toIsometryEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    simp only [mk.injEq]
    exact DFunLike.coe_injective h

@[ext] theorem ext {e₁ e₂ : MMIso X Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toIsometryEquiv (e : MMIso X Y) : ⇑e.toIsometryEquiv = e := rfl

/-- Every mm-isomorphism is an isometry between supports. -/
theorem isometry (e : MMIso X Y) : Isometry e := e.toIsometryEquiv.isometry

@[simp, grind =] theorem dist_eq (e : MMIso X Y) (x y : X.support) :
    dist (e x) (e y) = dist x y := e.toIsometryEquiv.dist_eq x y

@[simp, grind =] theorem edist_eq (e : MMIso X Y) (x y : X.support) :
    edist (e x) (e y) = edist x y := e.toIsometryEquiv.isometry.edist_eq x y

@[fun_prop] theorem continuous (e : MMIso X Y) : Continuous e := e.toIsometryEquiv.continuous

@[fun_prop] theorem measurable (e : MMIso X Y) : Measurable e := e.continuous.measurable

@[simp] theorem map_supportMeasure (e : MMIso X Y) :
    Measure.map e X.supportMeasure = Y.supportMeasure := e.map_supportMeasure_eq

/-- Every mm-isomorphism is measure-preserving between the support probability spaces. -/
theorem measurePreserving (e : MMIso X Y) :
    MeasurePreserving e X.supportMeasure Y.supportMeasure :=
  ⟨e.measurable, e.map_supportMeasure_eq⟩

/-- The identity mm-isomorphism on `X`. -/
def refl (X : MetricMeasureSpace.{u}) : MMIso X X := ⟨IsometryEquiv.refl X.support, Measure.map_id⟩

@[simp] theorem refl_apply (X : MetricMeasureSpace.{u}) (x : X.support) :
    MMIso.refl X x = x := rfl

/-- The inverse mm-isomorphism `Y → X`. -/
def symm (e : MMIso X Y) : MMIso Y X where
  toIsometryEquiv := e.toIsometryEquiv.symm
  map_supportMeasure_eq := by
    have hcont : Continuous e.toIsometryEquiv.symm := e.toIsometryEquiv.symm.continuous
    rw [← e.map_supportMeasure_eq,
      Measure.map_map hcont.measurable e.toIsometryEquiv.continuous.measurable,
      show (⇑e.toIsometryEquiv.symm ∘ ⇑e.toIsometryEquiv) = id from
        funext e.toIsometryEquiv.symm_apply_apply,
      Measure.map_id]

@[simp] theorem symm_apply_apply (e : MMIso X Y) (x : X.support) : e.symm (e x) = x :=
  e.toIsometryEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : MMIso X Y) (y : Y.support) : e (e.symm y) = y :=
  e.toIsometryEquiv.apply_symm_apply y

/-- Composition of mm-isomorphisms. -/
def trans (e₁ : MMIso X Y) (e₂ : MMIso Y Z) : MMIso X Z where
  toIsometryEquiv := e₁.toIsometryEquiv.trans e₂.toIsometryEquiv
  map_supportMeasure_eq := by
    change Measure.map (e₂ ∘ e₁) X.supportMeasure = Z.supportMeasure
    rw [← Measure.map_map e₂.measurable e₁.measurable, e₁.map_supportMeasure,
      e₂.map_supportMeasure]

@[simp] theorem trans_apply (e₁ : MMIso X Y) (e₂ : MMIso Y Z) (x : X.support) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Borel measurable extension of `e : MMIso X Y` to an ambient map `X → Y` acting as `e` on
`X.support` and sending `X \ X.support` to a point of `Y.support`. -/
def toAmbientMap (e : MMIso X Y) : X → Y := by
  classical
  exact fun x ↦ if hx : x ∈ X.support then (e ⟨x, hx⟩ : Y) else (Classical.arbitrary Y.support : Y)

theorem toAmbientMap_apply_of_mem (e : MMIso X Y) {x : X} (hx : x ∈ X.support) :
    e.toAmbientMap x = (e ⟨x, hx⟩ : Y) := by simp [toAmbientMap, hx]

@[fun_prop] theorem measurable_toAmbientMap (e : MMIso X Y) : Measurable e.toAmbientMap := by
  classical
  have hemb := MeasurableEmbedding.subtype_coe X.measurableSet_support
  intro s hs
  have hpre : e.toAmbientMap ⁻¹' s = Subtype.val '' ((fun z : X.support ↦ (e z : Y)) ⁻¹' s) ∪
      if (Classical.arbitrary Y.support : Y) ∈ s then X.supportᶜ else ∅ := by
    ext x; by_cases hx : x ∈ X.support
    · refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
      · rw [mem_preimage, e.toAmbientMap_apply_of_mem hx] at hmem
        exact Or.inl ⟨⟨x, hx⟩, hmem, rfl⟩
      · rcases hmem with ⟨⟨z, hz⟩, hzs, rfl⟩ | hmem
        · simpa only [mem_preimage, e.toAmbientMap_apply_of_mem hz] using hzs
        · split_ifs at hmem <;> [exact absurd hx hmem; exact False.elim hmem]
    · refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
      · simp only [mem_preimage, toAmbientMap, hx, ↓reduceDIte] at hmem
        exact Or.inr (by simp [hmem, hx])
      · rcases hmem with ⟨⟨z, hz⟩, _, rfl⟩ | hmem
        · exact absurd hz hx
        · split_ifs at hmem with hc <;> [simp [toAmbientMap, hx, hc]; exact False.elim hmem]
  rw [hpre]
  exact (hemb.measurableSet_image.mpr ((measurable_subtype_coe.comp e.measurable) hs)).union
    (by split_ifs <;> [exact X.measurableSet_support.compl; exact MeasurableSet.empty])

/-- `e.toAmbientMap : X → Y` pushes `X.measure` forward to `Y.measure`. -/
theorem measurePreserving_toAmbientMap (e : MMIso X Y) :
    MeasurePreserving e.toAmbientMap X.measure Y.measure := by
  refine ⟨e.measurable_toAmbientMap, ?_⟩
  rw [← X.map_supportMeasure, Measure.map_map e.measurable_toAmbientMap measurable_subtype_coe,
    show e.toAmbientMap ∘ (Subtype.val : X.support → X) = (Subtype.val : Y.support → Y) ∘ e from
      funext fun x ↦ e.toAmbientMap_apply_of_mem x.2,
    ← Measure.map_map measurable_subtype_coe e.measurable, e.map_supportMeasure,
    Y.map_supportMeasure]

/-- On `X.support`, `e.toAmbientMap` preserves pairwise distances. -/
theorem dist_toAmbientMap_eq (e : MMIso X Y) {x y : X} (hx : x ∈ X.support) (hy : y ∈ X.support) :
    dist (e.toAmbientMap x) (e.toAmbientMap y) = dist x y := by
  rw [e.toAmbientMap_apply_of_mem hx, e.toAmbientMap_apply_of_mem hy]
  exact e.dist_eq ⟨x, hx⟩ ⟨y, hy⟩

end MMIso

/-- Two Gromov metric measure spaces `X` and `Y` are **mm-isomorphic** (`IsMMIsomorphic X Y`) if
there exists a measure-preserving bijective isometry between their topological supports. -/
def IsMMIsomorphic (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) : Prop :=
  Nonempty (MMIso X Y)

theorem isMMIsomorphic_def (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    IsMMIsomorphic X Y = Nonempty (MMIso X Y) := rfl

@[simp] theorem isMMIsomorphic_iff_nonempty_mmIso {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} : IsMMIsomorphic X Y ↔ Nonempty (MMIso X Y) := Iff.rfl

/-- Explicit existential characterization of `GromovMM.IsMMIsomorphic` via a bijective isometry
between supports preserving `supportMeasure`. -/
theorem isMMIsomorphic_iff {X : MetricMeasureSpace.{u}} {Y : MetricMeasureSpace.{v}} :
    IsMMIsomorphic X Y ↔
      ∃ e : X.support ≃ᵢ Y.support, MeasurePreserving e X.supportMeasure Y.supportMeasure :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toIsometryEquiv, e.measurePreserving⟩, fun ⟨e, hmp⟩ ↦ ⟨⟨e, hmp.map_eq⟩⟩⟩

/-- Reflexivity of `GromovMM.IsMMIsomorphic`. -/
@[refl] theorem IsMMIsomorphic.refl (X : MetricMeasureSpace.{u}) : IsMMIsomorphic X X :=
  ⟨MMIso.refl X⟩

/-- Symmetry of `GromovMM.IsMMIsomorphic`. -/
@[symm] theorem IsMMIsomorphic.symm {X : MetricMeasureSpace.{u}} {Y : MetricMeasureSpace.{v}}
    (h : IsMMIsomorphic X Y) : IsMMIsomorphic Y X := let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `GromovMM.IsMMIsomorphic`. -/
@[trans] theorem IsMMIsomorphic.trans {X : MetricMeasureSpace.{u}} {Y : MetricMeasureSpace.{v}}
    {Z : MetricMeasureSpace.{w}} (h₁ : IsMMIsomorphic X Y) (h₂ : IsMMIsomorphic Y Z) :
    IsMMIsomorphic X Z := let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Every mm-space `X` is mm-isomorphic to its full-support reduction `X.supportSpace`. -/
theorem isMMIsomorphic_supportSpace (X : MetricMeasureSpace.{u}) :
    IsMMIsomorphic X X.supportSpace := by
  let e : X.support ≃ᵢ X.supportSpace.support :=
    { toFun := fun x ↦ ⟨x, by rw [X.support_supportSpace]; exact mem_univ x⟩
      invFun := fun y ↦ y.1, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl, isometry_toFun := fun _ _ ↦ rfl }
  have hemb := MeasurableEmbedding.subtype_coe X.supportSpace.measurableSet_support
  refine ⟨⟨e, hemb.map_injective ?_⟩⟩
  rw [X.supportSpace.map_supportMeasure,
    Measure.map_map measurable_subtype_coe e.continuous.measurable]; exact Measure.map_id

/-- Any ambient measure-preserving isometry `f : X → Y` induces an mm-isomorphism
`IsMMIsomorphic X Y`. -/
theorem isMMIsomorphic_of_measurePreserving_isometry {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} {f : X → Y} (hf : Isometry f)
    (hmp : MeasurePreserving f X.measure Y.measure) : IsMMIsomorphic X Y := by
  have himg_closed : IsClosed (f '' X.support) := by
    rw [show f '' X.support = range (fun z : X.support ↦ f z.1) by ext y; simp]
    exact (hf.comp isometry_subtype_coe).isUniformInducing.isComplete_range.isClosed
  have hsupp_eq : Y.support = f '' X.support := by
    refine Subset.antisymm (fun y hy ↦ ?_) ?_
    · by_contra hy_not
      have hpos := (Measure.mem_support_iff_forall y).mp hy _
        (himg_closed.isOpen_compl.mem_nhds hy_not)
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable himg_closed.measurableSet.compl] at hpos
      exact hpos.ne' (measure_mono_null (t := X.supportᶜ)
        (fun x hx hxs ↦ hx ⟨x, hxs, rfl⟩) X.measure_compl_support)
    · rintro _ ⟨x, hx, rfl⟩; rw [Y.support_def, Measure.mem_support_iff_forall]; intro U hU
      obtain ⟨V, hVU, hVopen, hfxV⟩ := mem_nhds_iff.mp hU
      have hposV := (Measure.mem_support_iff_forall x).mp hx (f ⁻¹' V)
        ((hf.continuous.isOpen_preimage V hVopen).mem_nhds hfxV)
      have hmapV : Y.measure V = X.measure (f ⁻¹' V) := by
        rw [← hmp.map_eq, Measure.map_apply hmp.measurable hVopen.measurableSet]
      exact (hposV.trans_eq hmapV.symm).trans_le (measure_mono hVU)
  classical
  have hmemY : ∀ x : X.support, f x.1 ∈ Y.support := fun x ↦ hsupp_eq ▸ ⟨x.1, x.2, rfl⟩
  have hsurj : ∀ y : Y.support, ∃ x : X.support, f x.1 = y.1 := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := (hsupp_eq ▸ y.2 : y.1 ∈ f '' X.support); exact ⟨⟨x, hx⟩, hxy⟩
  let e : X.support ≃ᵢ Y.support :=
    { toFun := fun x ↦ ⟨f x.1, hmemY x⟩, invFun := fun y ↦ (hsurj y).choose
      left_inv := fun x ↦ Subtype.ext (hf.injective (hsurj ⟨f x.1, hmemY x⟩).choose_spec)
      right_inv := fun y ↦ Subtype.ext (hsurj y).choose_spec
      isometry_toFun := fun x₁ x₂ ↦ hf x₁.1 x₂.1 }
  refine ⟨⟨e, (MeasurableEmbedding.subtype_coe Y.measurableSet_support).map_injective ?_⟩⟩
  rw [Y.map_supportMeasure, Measure.map_map measurable_subtype_coe e.continuous.measurable,
    show (Subtype.val : Y.support → Y) ∘ e = f ∘ (Subtype.val : X.support → X) from rfl,
    ← Measure.map_map hmp.measurable measurable_subtype_coe, X.map_supportMeasure, hmp.map_eq]

/-- Setoid of mm-isomorphism on `GromovMM.MetricMeasureSpace.{u}`. -/
def mmSetoid : Setoid MetricMeasureSpace.{u} where
  r := IsMMIsomorphic
  iseqv := ⟨IsMMIsomorphic.refl, IsMMIsomorphic.symm, IsMMIsomorphic.trans⟩

/-- The type `𝒳` of isomorphism classes of Gromov metric measure spaces in universe `u`. -/
abbrev MMClass : Type (u + 1) := Quotient mmSetoid.{u}

@[simp]
theorem mk_eq_mk_iff_isMMIsomorphic {X Y : MetricMeasureSpace.{u}} :
    (⟦X⟧ : MMClass.{u}) = ⟦Y⟧ ↔ IsMMIsomorphic X Y :=
  Quotient.eq

/-! ### 3. 1-Lipschitz Functoriality -/

namespace MetricMeasureSpace

/-- Pushforward of a Gromov mm-space `X` along a `1`-Lipschitz map `f : X → α` into a complete
separable Borel metric space `α`. -/
def mapLipschitz (X : MetricMeasureSpace.{u}) {α : Type v} [MetricSpace α] [CompleteSpace α]
    [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    (f : X → α) (hf : LipschitzWith 1 f) : MetricMeasureSpace.{v} :=
  have : IsProbabilityMeasure (X.measure.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.continuous.measurable.aemeasurable).mpr inferInstance
  ofProbabilityMeasure (X.measure.map f)

@[simp]
theorem mapLipschitz_carrier (X : MetricMeasureSpace.{u}) {α : Type v} [MetricSpace α]
    [CompleteSpace α] [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    (f : X → α) (hf : LipschitzWith 1 f) :
    (X.mapLipschitz f hf).carrier = α := rfl

@[simp]
theorem mapLipschitz_measure (X : MetricMeasureSpace.{u}) {α : Type v} [MetricSpace α]
    [CompleteSpace α] [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    (f : X → α) (hf : LipschitzWith 1 f) :
    (X.mapLipschitz f hf).measure = X.measure.map f := rfl

/-- Identity functoriality of `mapLipschitz`. -/
@[simp]
theorem mapLipschitz_id (X : MetricMeasureSpace.{u}) :
    X.mapLipschitz id LipschitzWith.id = X := by
  cases X
  simp [mapLipschitz, ofProbabilityMeasure]

/-- Composition functoriality of `mapLipschitz` along composable `1`-Lipschitz maps. -/
theorem mapLipschitz_comp (X : MetricMeasureSpace.{u}) {α : Type v} [MetricSpace α]
    [CompleteSpace α] [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    {β : Type w} [MetricSpace β] [CompleteSpace β] [TopologicalSpace.SeparableSpace β]
    [MeasurableSpace β] [BorelSpace β] {f : X → α} {g : α → β}
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) :
    (X.mapLipschitz f hf).mapLipschitz g hg =
      X.mapLipschitz (g ∘ f) (by simpa using hg.comp hf) := by
  dsimp only [mapLipschitz, ofProbabilityMeasure]
  congr 1
  exact Measure.map_map hg.continuous.measurable hf.continuous.measurable

/-- The topological support of `X.mapLipschitz f hf` equals `closure (f '' X.support)`. -/
theorem support_mapLipschitz (X : MetricMeasureSpace.{u}) {α : Type v} [MetricSpace α]
    [CompleteSpace α] [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    (f : X → α) (hf : LipschitzWith 1 f) :
    (X.mapLipschitz f hf).support = closure (f '' X.support) := by
  have hcl : IsClosed (X.mapLipschitz f hf).support := (X.mapLipschitz f hf).isClosed_support
  dsimp only [support, mapLipschitz, ofProbabilityMeasure] at hcl ⊢
  refine Subset.antisymm ?_ ?_
  · intro y hy
    by_contra hy_not
    have hpos : 0 < (X.measure.map f) (closure (f '' X.support))ᶜ :=
      (Measure.mem_support_iff_forall y).mp hy _ (isClosed_closure.isOpen_compl.mem_nhds hy_not)
    have hzero : (X.measure.map f) (closure (f '' X.support))ᶜ = 0 := by
      rw [Measure.map_apply hf.continuous.measurable isClosed_closure.measurableSet.compl]
      exact measure_mono_null (t := X.supportᶜ)
        (fun x hx hxs ↦ hx (subset_closure ⟨x, hxs, rfl⟩)) X.measure_compl_support
    exact hpos.ne' hzero
  · refine closure_minimal ?_ hcl
    rintro _ ⟨x, hx, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, hfxV⟩ := mem_nhds_iff.mp hU
    have hxV : f ⁻¹' V ∈ 𝓝 x := (hf.continuous.isOpen_preimage V hVopen).mem_nhds hfxV
    have hpos : 0 < X.measure (f ⁻¹' V) := (Measure.mem_support_iff_forall x).mp hx _ hxV
    exact (hpos.trans_eq
      (Measure.map_apply hf.continuous.measurable hVopen.measurableSet).symm).trans_le
      (measure_mono hVU)

/-- Pushing forward along a `1`-Lipschitz map does not increase the extended diameter of the
topological support. -/
theorem ediam_support_mapLipschitz_le (X : MetricMeasureSpace.{u}) {α : Type v} [MetricSpace α]
    [CompleteSpace α] [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    (f : X → α) (hf : LipschitzWith 1 f) :
    Metric.ediam (X.mapLipschitz f hf).support ≤ Metric.ediam X.support := by
  have hsupp : (X.measure.map f).support = closure (f '' X.support) := X.support_mapLipschitz f hf
  change Metric.ediam (X.measure.map f).support ≤ Metric.ediam X.support
  rw [hsupp, Metric.ediam_closure]
  simpa using hf.ediam_image_le X.support

end MetricMeasureSpace

/-! ### 4. Gromov's `k`-Point Distance-Matrix Distribution -/

/-- Auxiliary π-system uniqueness criterion for probability measures on `Fin m → α` agreeing on
measurable rectangles `Set.univ.pi A`. -/
private theorem measure_fin_pi_ext {m : ℕ} {α : Type*} [MeasurableSpace α]
    {μ ν : Measure (Fin m → α)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Fin m → Set α, (∀ i, MeasurableSet (A i)) →
      μ (Set.univ.pi A) = ν (Set.univ.pi A)) : μ = ν := by
  let P : Set (Set (Fin m → α)) :=
    { S | ∃ A : Fin m → Set α, (∀ i, MeasurableSet (A i)) ∧ S = Set.univ.pi A }
  have hpi : IsPiSystem P := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
    refine ⟨fun i ↦ A₁ i ∩ A₂ i, fun i ↦ (hA₁ i).inter (hA₂ i), ?_⟩
    ext x
    simp only [mem_inter_iff, Set.mem_pi, mem_univ, forall_const, forall_and]
  have hgen : (inferInstance : MeasurableSpace (Fin m → α)) = MeasurableSpace.generateFrom P := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi, iSup_le_iff]
      intro i s hs
      rcases hs with ⟨t, ht, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨Function.update (fun _ ↦ Set.univ) i t,
        fun j ↦ by by_cases hji : j = i <;> [subst hji; skip] <;> simp [*], ?_⟩
      ext x; simp [Function.update]
    · rintro _ ⟨A, hA, rfl⟩
      exact MeasurableSet.univ_pi hA
  refine ext_of_generate_finite P hgen hpi (fun S hS ↦ ?_) (by simp)
  rcases hS with ⟨A, hA, rfl⟩
  exact h A hA

/-- The `k`-fold independent product probability measure `μ_X^⊗k` on `Fin k → X`. -/
def sampleMeasureFin (k : ℕ) (X : MetricMeasureSpace.{u}) : Measure (Fin k → X) :=
  Measure.pi fun _ : Fin k ↦ X.measure

theorem sampleMeasureFin_def (k : ℕ) (X : MetricMeasureSpace.{u}) :
    sampleMeasureFin k X = Measure.pi fun _ : Fin k ↦ X.measure := rfl

instance instIsProbabilityMeasureSampleMeasureFin (k : ℕ) (X : MetricMeasureSpace.{u}) :
    IsProbabilityMeasure (sampleMeasureFin k X) := by
  rw [sampleMeasureFin_def]; infer_instance

/-- The `k`-point pairwise distance matrix `(dist (x i) (x j))_{i, j : Fin k}` of a tuple
`x : Fin k → α`. -/
def distanceMatrix (k : ℕ) {α : Type*} [Dist α] (x : Fin k → α) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ dist (x i) (x j)

@[simp, grind =]
theorem distanceMatrix_apply (k : ℕ) {α : Type*} [Dist α] (x : Fin k → α) (i j : Fin k) :
    distanceMatrix k x i j = dist (x i) (x j) := rfl

theorem distanceMatrix_diag (k : ℕ) {α : Type*} [PseudoMetricSpace α] (x : Fin k → α)
    (i : Fin k) : distanceMatrix k x i i = 0 :=
  dist_self (x i)

theorem distanceMatrix_symm (k : ℕ) {α : Type*} [PseudoMetricSpace α] (x : Fin k → α)
    (i j : Fin k) : distanceMatrix k x i j = distanceMatrix k x j i :=
  dist_comm (x i) (x j)

theorem distanceMatrix_nonneg (k : ℕ) {α : Type*} [PseudoMetricSpace α] (x : Fin k → α)
    (i j : Fin k) : 0 ≤ distanceMatrix k x i j :=
  dist_nonneg

theorem distanceMatrix_triangle (k : ℕ) {α : Type*} [PseudoMetricSpace α] (x : Fin k → α)
    (i j l : Fin k) :
    distanceMatrix k x i l ≤ distanceMatrix k x i j + distanceMatrix k x j l :=
  dist_triangle (x i) (x j) (x l)

@[fun_prop]
theorem continuous_distanceMatrix (k : ℕ) {α : Type*} [PseudoMetricSpace α] :
    Continuous (distanceMatrix k (α := α)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact continuous_dist.comp
    ((continuous_apply (A := fun _ : Fin k ↦ α) i).prodMk
      (continuous_apply (A := fun _ : Fin k ↦ α) j))

@[fun_prop]
theorem measurable_distanceMatrix (k : ℕ) {α : Type*} [PseudoMetricSpace α]
    [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α] :
    Measurable (distanceMatrix k (α := α)) :=
  (continuous_distanceMatrix k).measurable

/-- **Gromov's `k`-point distance-matrix distribution** `(D_k)_* (μ_X^⊗k)` on
`Matrix (Fin k) (Fin k) ℝ`. -/
def distanceMatrixLaw (k : ℕ) (X : MetricMeasureSpace.{u}) :
    Measure (Matrix (Fin k) (Fin k) ℝ) :=
  (sampleMeasureFin k X).map (distanceMatrix k)

theorem distanceMatrixLaw_def (k : ℕ) (X : MetricMeasureSpace.{u}) :
    distanceMatrixLaw k X = (sampleMeasureFin k X).map (distanceMatrix k) := rfl

instance instIsProbabilityMeasureDistanceMatrixLaw (k : ℕ) (X : MetricMeasureSpace.{u}) :
    IsProbabilityMeasure (distanceMatrixLaw k X) := by
  rw [distanceMatrixLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_distanceMatrix k).aemeasurable).mpr
    inferInstance

/-- Projective submatrix compatibility of `distanceMatrixLaw` along any injection
`ι : Fin m ↪ Fin k`. -/
theorem distanceMatrixLaw_map_submatrix_emb {m k : ℕ} (ι : Fin m ↪ Fin k)
    (X : MetricMeasureSpace.{u}) :
    (distanceMatrixLaw k X).map (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.submatrix ι ι) =
      distanceMatrixLaw m X := by
  have hsub_meas : Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.submatrix ι ι) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hproj_meas : Measurable (fun x : Fin k → X ↦ fun i : Fin m ↦ x (ι i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ι i)
  rw [distanceMatrixLaw_def, distanceMatrixLaw_def,
    Measure.map_map hsub_meas (measurable_distanceMatrix k)]
  have hcomp : (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.submatrix ι ι) ∘ distanceMatrix k =
      distanceMatrix m ∘ (fun x : Fin k → X ↦ fun i : Fin m ↦ x (ι i)) := rfl
  rw [hcomp, ← Measure.map_map (measurable_distanceMatrix m) hproj_meas]
  congr 1
  have : IsProbabilityMeasure
      ((sampleMeasureFin k X).map fun x : Fin k → X ↦ fun i : Fin m ↦ x (ι i)) :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mpr inferInstance
  refine measure_fin_pi_ext fun A hA ↦ ?_
  classical
  rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hA), sampleMeasureFin_def,
    sampleMeasureFin_def, Measure.pi_pi]
  let B : Fin k → Set X := fun j ↦
    if h : ∃ i : Fin m, ι i = j then A h.choose else Set.univ
  have hpre : (fun x : Fin k → X ↦ fun i : Fin m ↦ x (ι i)) ⁻¹' Set.univ.pi A =
      Set.univ.pi B := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const]
    refine ⟨fun hx j ↦ ?_, fun hx i ↦ ?_⟩
    · dsimp only [B]
      split_ifs with h
      · simpa only [h.choose_spec] using hx h.choose
      · trivial
    · have hex : ∃ i' : Fin m, ι i' = ι i := ⟨i, rfl⟩
      have heq : hex.choose = i := ι.injective hex.choose_spec
      simpa only [B, hex, ↓reduceDIte, heq] using hx (ι i)
  rw [hpre, Measure.pi_pi,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ι)) (fun j _ hj ↦ by
      have hno : ¬ ∃ i : Fin m, ι i = j := fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, by simp, hi⟩)
      simp [B, hno]),
    Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hex : ∃ i' : Fin m, ι i' = ι i := ⟨i, rfl⟩
  have heq : hex.choose = i := ι.injective hex.choose_spec
  simp only [B, hex, ↓reduceDIte, heq]

/-- Simultaneous row-column permutation invariance of `distanceMatrixLaw k X`. -/
theorem distanceMatrixLaw_map_submatrix_perm (k : ℕ) (X : MetricMeasureSpace.{u})
    (σ : Equiv.Perm (Fin k)) :
    (distanceMatrixLaw k X).map (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.submatrix σ σ) =
      distanceMatrixLaw k X :=
  distanceMatrixLaw_map_submatrix_emb σ.toEmbedding X

/-- Pushing an independent `k`-fold product probability measure along a coordinatewise
measure-preserving map yields the target `k`-fold product measure. -/
private theorem pi_map_of_measurePreserving {α : Type*} {β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → β} (hf : MeasurePreserving f μ ν) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ μ).map (fun x : Fin k → α ↦ f ∘ x) =
      Measure.pi fun _ : Fin k ↦ ν := by
  have hmeas : Measurable (fun x : Fin k → α ↦ f ∘ x) :=
    measurable_pi_iff.mpr fun i ↦ hf.measurable.comp (measurable_pi_apply i)
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin k ↦ μ).map fun x : Fin k → α ↦ f ∘ x) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine measure_fin_pi_ext fun A hA ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hA),
    show (fun x : Fin k → α ↦ f ∘ x) ⁻¹' Set.univ.pi A = Set.univ.pi (fun i ↦ f ⁻¹' A i) by
      ext x; simp [Set.mem_pi],
    Measure.pi_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ hf.measure_preimage (hA i).nullMeasurableSet

/-- Support reduction preserves all `k`-point distance-matrix distributions. -/
@[simp]
theorem distanceMatrixLaw_supportSpace (k : ℕ) (X : MetricMeasureSpace.{u}) :
    distanceMatrixLaw k X.supportSpace = distanceMatrixLaw k X := by
  have hpi := pi_map_of_measurePreserving X.measurePreserving_subtype_support k
  have hmeas : Measurable (fun x : Fin k → X.support ↦ (Subtype.val : X.support → X) ∘ x) :=
    measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)
  change (Measure.pi fun _ : Fin k ↦ X.supportMeasure).map (distanceMatrix k (α := X.support)) =
    (Measure.pi fun _ : Fin k ↦ X.measure).map (distanceMatrix k (α := X))
  rw [← hpi, Measure.map_map (measurable_distanceMatrix k) hmeas]
  rfl

/-- MM-isomorphic spaces have identical `k`-point distance-matrix laws for every `k : ℕ`. -/
theorem IsMMIsomorphic.distanceMatrixLaw_eq {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} (h : IsMMIsomorphic X Y) (k : ℕ) :
    distanceMatrixLaw k X = distanceMatrixLaw k Y := by
  obtain ⟨e⟩ := h
  rw [← distanceMatrixLaw_supportSpace k X, ← distanceMatrixLaw_supportSpace k Y]
  have hpi := pi_map_of_measurePreserving e.measurePreserving k
  have hmeas : Measurable (fun x : Fin k → X.support ↦ e ∘ x) :=
    measurable_pi_iff.mpr fun i ↦ e.measurable.comp (measurable_pi_apply i)
  change (Measure.pi fun _ : Fin k ↦ X.supportMeasure).map (distanceMatrix k (α := X.support)) =
    (Measure.pi fun _ : Fin k ↦ Y.supportMeasure).map (distanceMatrix k (α := Y.support))
  rw [← hpi, Measure.map_map (measurable_distanceMatrix k) hmeas]
  congr 1; ext x i j; exact (e.dist_eq (x i) (x j)).symm

/-- **1-Lipschitz functoriality on distance-matrix laws**: for any `1`-Lipschitz map `f : X → α`,
there exists a coupling of `distanceMatrixLaw k (X.mapLipschitz f hf)` and `distanceMatrixLaw k X`
supported on entrywise pairs `(A, B)` satisfying `A i j ≤ B i j` for all `i, j : Fin k`. -/
theorem exists_coupling_distanceMatrixLaw_le_of_lipschitz (k : ℕ) (X : MetricMeasureSpace.{u})
    {α : Type v} [MetricSpace α] [CompleteSpace α] [TopologicalSpace.SeparableSpace α]
    [MeasurableSpace α] [BorelSpace α] (f : X → α) (hf : LipschitzWith 1 f) :
    ∃ π : Measure (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ),
      π.fst = distanceMatrixLaw k (X.mapLipschitz f hf) ∧
      π.snd = distanceMatrixLaw k X ∧
      π {p | ∃ i j : Fin k, p.2 i j < p.1 i j} = 0 := by
  let Φ : (Fin k → X) → Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ :=
    fun x ↦ (distanceMatrix k (f ∘ x), distanceMatrix k x)
  have hcomp_meas : Measurable (fun x : Fin k → X ↦ f ∘ x) :=
    measurable_pi_iff.mpr fun i ↦ hf.continuous.measurable.comp (measurable_pi_apply i)
  have hΦ : Measurable Φ :=
    ((measurable_distanceMatrix k).comp hcomp_meas).prodMk (measurable_distanceMatrix k)
  refine ⟨(sampleMeasureFin k X).map Φ, ?_, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hΦ]
    have : IsProbabilityMeasure (X.measure.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.continuous.measurable.aemeasurable).mpr inferInstance
    have hpi := pi_map_of_measurePreserving (μ := X.measure) (ν := X.measure.map f)
      ⟨hf.continuous.measurable, rfl⟩ k
    change (sampleMeasureFin k X).map (Prod.fst ∘ Φ) =
      (Measure.pi fun _ : Fin k ↦ X.measure.map f).map (distanceMatrix k (α := α))
    rw [← hpi, Measure.map_map (measurable_distanceMatrix k) hcomp_meas, sampleMeasureFin_def]
    rfl
  · rw [Measure.snd, Measure.map_map measurable_snd hΦ, distanceMatrixLaw_def]
    rfl
  · have hbad : MeasurableSet {p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
        ∃ i j : Fin k, p.2 i j < p.1 i j} := by
      rw [show {p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
          ∃ i j : Fin k, p.2 i j < p.1 i j} =
          ⋃ (i : Fin k) (j : Fin k), {p | p.2 i j < p.1 i j} by ext p; simp]
      exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ measurableSet_lt
        ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd)
        ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst)
    rw [Measure.map_apply hΦ hbad]
    refine measure_mono_null (fun x hx ↦ False.elim ?_) (measure_empty (μ := sampleMeasureFin k X))
    rcases hx with ⟨i, j, hij⟩
    have hle : dist (f (x i)) (f (x j)) ≤ dist (x i) (x j) := by
      simpa using hf.dist_le_mul (x i) (x j)
    exact not_lt.mpr hle hij

/-! ### 5. Gromov's Reconstruction Theorem -/

section Reconstruction

private def infiniteSampleMeasure (X : MetricMeasureSpace.{u}) : Measure (ℕ → X) :=
  Measure.infinitePi fun _ : ℕ ↦ X.measure

private instance instIsProbInfiniteSample (X : MetricMeasureSpace.{u}) :
    IsProbabilityMeasure (infiniteSampleMeasure X) := by
  dsimp [infiniteSampleMeasure]; infer_instance

private def infiniteDistanceMatrix {α : Type*} [Dist α] (ω : ℕ → α) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ dist (ω i) (ω j)

private theorem continuous_infiniteDistanceMatrix {α : Type*} [PseudoMetricSpace α] :
    Continuous (infiniteDistanceMatrix (α := α)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_dist.comp
    ((continuous_apply (A := fun _ : ℕ ↦ α) i).prodMk (continuous_apply (A := fun _ : ℕ ↦ α) j))

private theorem measurable_infiniteDistanceMatrix (X : MetricMeasureSpace.{u}) :
    Measurable (infiniteDistanceMatrix (α := X)) := continuous_infiniteDistanceMatrix.measurable

private def infiniteDistanceMatrixLaw (X : MetricMeasureSpace.{u}) : Measure (Matrix ℕ ℕ ℝ) :=
  (infiniteSampleMeasure X).map infiniteDistanceMatrix

private instance instIsProbInfiniteDistanceMatrixLaw (X : MetricMeasureSpace.{u}) :
    IsProbabilityMeasure (infiniteDistanceMatrixLaw X) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_infiniteDistanceMatrix X).aemeasurable).mpr
    inferInstance

private theorem infiniteSampleMeasure_map_prefix (X : MetricMeasureSpace.{u}) (k : ℕ) :
    (infiniteSampleMeasure X).map (fun ω : ℕ → X ↦ fun i : Fin k ↦ ω i.1) =
      sampleMeasureFin k X := by
  have hproj : Measurable (fun ω : ℕ → X ↦ fun i : Fin k ↦ ω i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have : IsProbabilityMeasure
      ((infiniteSampleMeasure X).map fun ω : ℕ → X ↦ fun i : Fin k ↦ ω i.1) :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
  refine measure_fin_pi_ext fun A hA ↦ ?_
  rw [Measure.map_apply hproj (MeasurableSet.univ_pi hA), sampleMeasureFin_def, Measure.pi_pi]
  let C : ℕ → Set X := fun n ↦ if h : n < k then A ⟨n, h⟩ else Set.univ
  have hpre : (fun ω : ℕ → X ↦ fun i : Fin k ↦ ω i.1) ⁻¹' Set.univ.pi A =
      ((Finset.range k : Finset ℕ) : Set ℕ).pi C := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h n hn ↦ by simpa only [C, hn, ↓reduceDIte] using h ⟨n, hn⟩,
      fun h i ↦ by simpa only [C, i.2, ↓reduceDIte] using h i.1 i.2⟩
  rw [hpre, infiniteSampleMeasure, Measure.infinitePi_pi _ fun n hn ↦ by
    rw [Finset.mem_range] at hn; simp only [C, hn, ↓reduceDIte]; exact hA _]
  rw [← Fin.prod_univ_eq_prod_range (fun n ↦ X.measure (C n)) k]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [C, i.2]

private theorem infiniteDistanceMatrixLaw_map_prefix (X : MetricMeasureSpace.{u}) (k : ℕ) :
    (infiniteDistanceMatrixLaw X).map
        (fun M : Matrix ℕ ℕ ℝ ↦ M.submatrix (Fin.val : Fin k → ℕ) (Fin.val : Fin k → ℕ)) =
      distanceMatrixLaw k X := by
  let subk : Matrix ℕ ℕ ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun M ↦ M.submatrix (Fin.val : Fin k → ℕ) (Fin.val : Fin k → ℕ)
  have hsub : Measurable subk := Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hproj : Measurable (fun ω : ℕ → X ↦ fun i : Fin k ↦ ω i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  change (infiniteDistanceMatrixLaw X).map subk = distanceMatrixLaw k X
  rw [infiniteDistanceMatrixLaw, Measure.map_map hsub (measurable_infiniteDistanceMatrix X),
    show subk ∘ infiniteDistanceMatrix =
      distanceMatrix k ∘ (fun ω : ℕ → X ↦ fun i : Fin k ↦ ω i.1) from rfl,
    ← Measure.map_map (measurable_distanceMatrix k) hproj, infiniteSampleMeasure_map_prefix,
    distanceMatrixLaw_def]

private theorem infiniteDistanceMatrixLaw_eq_of_forall_fin {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} (h : ∀ k : ℕ, distanceMatrixLaw k X = distanceMatrixLaw k Y) :
    infiniteDistanceMatrixLaw X = infiniteDistanceMatrixLaw Y := by
  let proj : ∀ k : ℕ, Matrix ℕ ℕ ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun k M ↦ M.submatrix (Fin.val : Fin k → ℕ) (Fin.val : Fin k → ℕ)
  have hproj_meas : ∀ k, Measurable (proj k) :=
    fun _ ↦ Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  let P : Set (Set (Matrix ℕ ℕ ℝ)) :=
    { S | ∃ (k : ℕ) (B : Set (Matrix (Fin k) (Fin k) ℝ)), MeasurableSet B ∧ S = proj k ⁻¹' B }
  have hpi : IsPiSystem P := by
    rintro _ ⟨k₁, B₁, hB₁, rfl⟩ _ ⟨k₂, B₂, hB₂, rfl⟩ _
    let r₁ : Matrix (Fin (max k₁ k₂)) (Fin (max k₁ k₂)) ℝ → Matrix (Fin k₁) (Fin k₁) ℝ :=
      fun A ↦ A.submatrix (Fin.castLE (le_max_left k₁ k₂)) (Fin.castLE (le_max_left k₁ k₂))
    let r₂ : Matrix (Fin (max k₁ k₂)) (Fin (max k₁ k₂)) ℝ → Matrix (Fin k₂) (Fin k₂) ℝ :=
      fun A ↦ A.submatrix (Fin.castLE (le_max_right k₁ k₂)) (Fin.castLE (le_max_right k₁ k₂))
    have hr₁ : Measurable r₁ := Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
    have hr₂ : Measurable r₂ := Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
    exact ⟨max k₁ k₂, r₁ ⁻¹' B₁ ∩ r₂ ⁻¹' B₂, (hr₁ hB₁).inter (hr₂ hB₂), rfl⟩
  have hgen : (inferInstance : MeasurableSpace (Matrix ℕ ℕ ℝ)) =
      MeasurableSpace.generateFrom P := by
    refine le_antisymm ?_
      (MeasurableSpace.generateFrom_le fun _ ⟨k, _, hB, hS⟩ ↦ hS ▸ hproj_meas k hB)
    have hid : @Measurable (Matrix ℕ ℕ ℝ) (Matrix ℕ ℕ ℝ)
        (MeasurableSpace.generateFrom P) inferInstance id :=
      @Measurable.of_eval_matrix ℕ ℕ ℝ _ (Matrix ℕ ℕ ℝ) (MeasurableSpace.generateFrom P) id
        fun i j s hs ↦ MeasurableSpace.measurableSet_generateFrom
          ⟨max i j + 1, (fun A : Matrix (Fin (max i j + 1)) (Fin (max i j + 1)) ℝ ↦
              A ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
                ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩) ⁻¹' s,
            Matrix.measurable_apply hs, rfl⟩
    exact fun s hs ↦ hid hs
  refine ext_of_generate_finite P hgen hpi (fun S ⟨k, B, hB, hS⟩ ↦ ?_) (by simp)
  rw [hS, ← Measure.map_apply (hproj_meas k) hB, ← Measure.map_apply (hproj_meas k) hB,
    infiniteDistanceMatrixLaw_map_prefix, infiniteDistanceMatrixLaw_map_prefix, h k]

private def splitNatEquiv (α : Type*) [MeasurableSpace α] (M : ℕ) :
    (ℕ → α) ≃ᵐ (Fin M → α) × (ℕ → α) where
  toFun ω := (fun i ↦ ω i.1, fun j ↦ ω (M + j))
  invFun p n := if h : n < M then p.1 ⟨n, h⟩ else p.2 (n - M)
  left_inv ω := funext fun n ↦ by
    by_cases h : n < M <;> [simp [h]; simp [h, Nat.add_sub_of_le (not_lt.mp h)]]
  right_inv p := Prod.ext (funext fun i ↦ by simp [i.2]) (funext fun _ ↦ by simp)
  measurable_toFun := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (M + j))
  measurable_invFun := measurable_pi_iff.mpr fun n ↦ by
    by_cases h : n < M
    · exact (funext fun _ ↦ by simp [h] : (fun p : (Fin M → α) × (ℕ → α) ↦
        if h' : n < M then p.1 ⟨n, h'⟩ else p.2 (n - M)) = fun p ↦ p.1 ⟨n, h⟩) ▸
        (measurable_pi_apply _).comp measurable_fst
    · exact (funext fun _ ↦ by simp [h] : (fun p : (Fin M → α) × (ℕ → α) ↦
        if h' : n < M then p.1 ⟨n, h'⟩ else p.2 (n - M)) = fun p ↦ p.2 (n - M)) ▸
        (measurable_pi_apply _).comp measurable_snd

private theorem map_splitNatEquiv_infiniteSample (X : MetricMeasureSpace.{u}) (M : ℕ) :
    (infiniteSampleMeasure X).map (splitNatEquiv X M) =
      (sampleMeasureFin M X).prod (infiniteSampleMeasure X) := by
  classical
  let e := splitNatEquiv X M
  let P : Set (Set ((Fin M → X) × (ℕ → X))) :=
    { S | ∃ (A : Fin M → Set X) (I : Finset ℕ) (B : ℕ → Set X),
      (∀ i, MeasurableSet (A i)) ∧ (∀ j, MeasurableSet (B j)) ∧
      S = (Set.univ.pi A) ×ˢ ((I : Set ℕ).pi B) }
  have hpi : IsPiSystem P := by
    rintro _ ⟨A₁, I₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, I₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨fun i ↦ A₁ i ∩ A₂ i, I₁ ∪ I₂,
      fun j ↦ (if j ∈ I₁ then B₁ j else Set.univ) ∩ (if j ∈ I₂ then B₂ j else Set.univ),
      fun i ↦ (hA₁ i).inter (hA₂ i),
      fun j ↦ by dsimp only; split_ifs <;> simp_all [MeasurableSet.inter], ?_⟩
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_prod, Set.mem_pi, mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_union]
    exact ⟨fun ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩ ↦ ⟨fun i ↦ ⟨hx₁ i, hx₂ i⟩, fun j _ ↦
        ⟨by split_ifs with h1 <;> [exact hy₁ j h1; trivial],
          by split_ifs with h2 <;> [exact hy₂ j h2; trivial]⟩⟩,
      fun ⟨hx, hy⟩ ↦ ⟨⟨fun i ↦ (hx i).1, fun j hj ↦ by simpa [hj] using (hy j (Or.inl hj)).1⟩,
        ⟨fun i ↦ (hx i).2, fun j hj ↦ by simpa [hj] using (hy j (Or.inr hj)).2⟩⟩⟩
  have hgen : (inferInstance : MeasurableSpace ((Fin M → X) × (ℕ → X))) =
      MeasurableSpace.generateFrom P := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨A, I, B, hA, hB, hS⟩ ↦
      hS ▸ (MeasurableSet.univ_pi hA).prod (MeasurableSet.pi I.countable_toSet fun j _ ↦ hB j))
    change (inferInstance : MeasurableSpace (Fin M → X)).comap Prod.fst ⊔
      (inferInstance : MeasurableSpace (ℕ → X)).comap Prod.snd ≤ MeasurableSpace.generateFrom P
    rw [sup_le_iff]; refine ⟨?_, ?_⟩
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]; intro i s hs
      rw [MeasurableSpace.comap_comp] at hs; rcases hs with ⟨t, ht, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Function.update (fun _ ↦ Set.univ) i t, ∅, fun _ ↦ Set.univ,
          fun k ↦ by by_cases hik : k = i <;> [subst hik; skip] <;> simp [*],
          fun _ ↦ MeasurableSet.univ, by ext ⟨x, y⟩; simp [Function.update]⟩
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]; intro j s hs
      rw [MeasurableSpace.comap_comp] at hs; rcases hs with ⟨t, ht, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨fun _ ↦ Set.univ, {j}, fun _ ↦ t, fun _ ↦ MeasurableSet.univ, fun _ ↦ ht,
          by ext ⟨x, y⟩; simp⟩
  refine ext_of_generate_finite P hgen hpi (fun S ⟨A, I, B, hA, hB, hS⟩ ↦ ?_) (by simp)
  rw [hS, Measure.map_apply e.measurable ((MeasurableSet.univ_pi hA).prod
    (MeasurableSet.pi I.countable_toSet fun j _ ↦ hB j)), Measure.prod_prod]
  let S₁ : Finset ℕ := Finset.range M
  let S₂ : Finset ℕ := I.image (M + ·)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
    rw [Finset.mem_range] at hn₁; rcases Finset.mem_image.mp hn₂ with ⟨j, _, rfl⟩; omega
  let C : ℕ → Set X := fun n ↦ if h : n < M then A ⟨n, h⟩ else B (n - M)
  have hpre : e ⁻¹' ((Set.univ.pi A) ×ˢ ((I : Set ℕ).pi B)) =
      ((S₁ ∪ S₂ : Finset ℕ) : Set ℕ).pi C := by
    ext ω; simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_union, e, splitNatEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    refine ⟨fun ⟨h1, h2⟩ n hn ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩⟩
    · rw [Finset.mem_range, Finset.mem_image] at hn; rcases hn with hn | ⟨j, hj, rfl⟩
      · simp [C, hn, h1 ⟨n, hn⟩]
      · simp [C, show ¬ (M + j < M) by omega, h2 j hj]
    · simpa [C, i.2] using h i.1 (Or.inl (Finset.mem_range.mpr i.2))
    · simpa [C, show ¬ (M + j < M) by omega] using
        h (M + j) (Or.inr (Finset.mem_image_of_mem _ hj))
  rw [hpre, infiniteSampleMeasure,
    Measure.infinitePi_pi _ fun n _ ↦ by by_cases h : n < M <;> simp [C, h, hA, hB],
    Finset.prod_union hdisj]
  congr 1
  · rw [sampleMeasureFin_def, Measure.pi_pi,
      ← Fin.prod_univ_eq_prod_range (fun n ↦ X.measure (C n)) M]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [C, i.2]
  · rw [Measure.infinitePi_pi _ fun j _ ↦ hB j,
      Finset.prod_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [C, show ¬ (M + j < M) by omega]

private theorem tendsto_shifted_cesaro {f : ℕ → ℝ} {L : ℝ} (M : ℕ)
    (h : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, f (M + j)) / (N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, f j) / (n : ℝ)) atTop (𝓝 L) := by
  let c : ℝ := ∑ j ∈ Finset.range M, f j
  have h1 : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 : Tendsto (fun n : ℕ ↦ ((n - M : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hsub : ∀ᶠ n : ℕ in atTop, ((n - M : ℕ) : ℝ) / (n : ℝ) = 1 - (M : ℝ) / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (max M 1)] with n hn
      have hnM : M ≤ n := (le_max_left M 1).trans hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hnM, sub_div, div_self hn0]
    refine Tendsto.congr' (hsub.mono fun _ eq ↦ eq.symm) ?_
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hsum : Tendsto (fun n : ℕ ↦ c / (n : ℝ) +
      (((n - M : ℕ) : ℝ) / (n : ℝ)) *
        ((∑ j ∈ Finset.range (n - M), f (M + j)) / ((n - M : ℕ) : ℝ))) atTop (𝓝 (0 + 1 * L)) :=
    h1.add (h2.mul (h.comp (tendsto_sub_atTop_nat M)))
  rw [zero_add, one_mul] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (M + 1)] with n hn
  have hnM : M ≤ n := by omega
  have hnm0 : ((n - M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : ∑ j ∈ Finset.range n, f j = c + ∑ j ∈ Finset.range (n - M), f (M + j) := by
    simpa only [Nat.add_sub_of_le hnM] using Finset.sum_range_add f M (n - M)
  rw [hsplit, add_div, mul_comm, div_mul_div_cancel₀ hnm0]

private theorem measurableSet_tendsto_real {Ω : Type*} [MeasurableSpace Ω]
    {u : ℕ → Ω → ℝ} {L : Ω → ℝ} (hu : ∀ n, Measurable (u n)) (hL : Measurable L) :
    MeasurableSet {ω | Tendsto (fun n ↦ u n ω) atTop (𝓝 (L ω))} := by
  have heq : {ω | Tendsto (fun n ↦ u n ω) atTop (𝓝 (L ω))} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n,
        {ω | |u n ω - L ω| < 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [Metric.tendsto_atTop, Real.dist_eq, mem_iInter, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h m ↦ h (1 / ((m : ℝ) + 1)) (by positivity), fun h ε hε ↦
      let ⟨m, hm⟩ := exists_nat_one_div_lt hε
      let ⟨N, hN⟩ := h m
      ⟨N, fun n hn ↦ (hN n hn).trans hm⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (continuous_abs.measurable.comp ((hu n).sub hL)) measurableSet_Iio

private theorem ae_tendsto_cesaro_bounded (X : MetricMeasureSpace.{u}) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ 1) :
    ∀ᵐ ω ∂infiniteSampleMeasure X,
      Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, g (ω j)) / (N : ℝ))
        atTop (𝓝 (∫ x, g x ∂X.measure)) := by
  have hg_int : Integrable g X.measure :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hg_bdd x)
  have hindep : iIndepFun (fun j (ω : ℕ → X) ↦ g (ω j)) (infiniteSampleMeasure X) :=
    iIndepFun_infinitePi (X := fun _ (x : X) ↦ g x) fun _ ↦ hg_meas
  have hident : ∀ j : ℕ,
      IdentDistrib (fun ω : ℕ → X ↦ g (ω j)) (fun ω : ℕ → X ↦ g (ω 0))
        (infiniteSampleMeasure X) (infiniteSampleMeasure X) := fun j ↦
    { aemeasurable_fst := (hg_meas.comp (measurable_pi_apply j)).aemeasurable
      aemeasurable_snd := (hg_meas.comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        change ((infiniteSampleMeasure X).map (g ∘ fun ω : ℕ → X ↦ ω j)) =
          ((infiniteSampleMeasure X).map (g ∘ fun ω : ℕ → X ↦ ω 0))
        rw [infiniteSampleMeasure, ← Measure.map_map hg_meas (measurable_pi_apply j),
          ← Measure.map_map hg_meas (measurable_pi_apply 0),
          Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  have hmap0 : (infiniteSampleMeasure X).map (fun ω : ℕ → X ↦ ω 0) = X.measure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ X.measure) 0
  have h0_int : Integrable (fun ω : ℕ → X ↦ g (ω 0)) (infiniteSampleMeasure X) := by
    have hg0 : Integrable g ((infiniteSampleMeasure X).map (fun ω : ℕ → X ↦ ω 0)) := by
      rwa [hmap0]
    exact hg0.comp_measurable (measurable_pi_apply 0)
  have hslln := ProbabilityTheory.strong_law_ae (fun j (ω : ℕ → X) ↦ g (ω j))
    h0_int (fun _ _ hij ↦ hindep.indepFun hij) hident
  have hexp : ∫ ω, g (ω 0) ∂infiniteSampleMeasure X = ∫ x, g x ∂X.measure := by
    conv_rhs => rw [← hmap0]
    exact (integral_map (measurable_pi_apply 0).aemeasurable hg_meas.aestronglyMeasurable).symm
  rw [hexp] at hslln
  filter_upwards [hslln] with ω hω
  simpa [smul_eq_mul, div_eq_inv_mul] using hω

private theorem ae_tendsto_ball_inter_freq (X : MetricMeasureSpace.{u}) (k : ℕ) (s : Fin k → ℕ)
    (r : Fin k → {q : ℚ // 0 < q}) :
    ∀ᵐ ω ∂infiniteSampleMeasure X, Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω j) (ω (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
      atTop (𝓝 (X.measure.real (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)))) := by
  classical
  let M : ℕ := (Finset.univ.image s).sup id + 1
  have hsM : ∀ a : Fin k, s a < M := fun a ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem s (Finset.mem_univ a)))
  let ind : (Fin M → X) → X → ℝ := fun z x ↦
    if ∀ a : Fin k, dist x (z ⟨s a, hsM a⟩) < ((r a).1 : ℝ) then 1 else 0
  have hind_joint : Measurable (Function.uncurry ind) := by
    have hopen : IsOpen {p : (Fin M → X) × X |
        ∀ a : Fin k, dist p.2 (p.1 ⟨s a, hsM a⟩) < ((r a).1 : ℝ)} := by
      rw [show {p : (Fin M → X) × X | ∀ a : Fin k, dist p.2 (p.1 ⟨s a, hsM a⟩) < ((r a).1 : ℝ)} =
        ⋂ a : Fin k, {q : (Fin M → X) × X | dist q.2 (q.1 ⟨s a, hsM a⟩) < ((r a).1 : ℝ)} by
          ext p; simp]
      exact isOpen_iInter_of_finite fun a ↦ isOpen_lt (continuous_dist.comp
        (continuous_snd.prodMk
          ((continuous_apply (A := fun _ : Fin M ↦ X) ⟨s a, hsM a⟩).comp continuous_fst)))
        continuous_const
    exact Measurable.ite hopen.measurableSet measurable_const measurable_const
  have hint_meas : Measurable fun z : Fin M → X ↦ ∫ x, ind z x ∂X.measure :=
    hind_joint.stronglyMeasurable.integral_prod_right.measurable
  let u : ℕ → (Fin M → X) × (ℕ → X) → ℝ := fun N p ↦
    (∑ j ∈ Finset.range N, ind p.1 (p.2 j)) / (N : ℝ)
  have hu_meas : ∀ N, Measurable (u N) := fun N ↦
    (Finset.measurable_sum _ fun j _ ↦ hind_joint.comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).div_const _
  let Bad : Set ((Fin M → X) × (ℕ → X)) :=
    {p | ¬ Tendsto (fun N ↦ u N p) atTop (𝓝 (∫ x, ind p.1 x ∂X.measure))}
  have hBad_meas : MeasurableSet Bad :=
    (measurableSet_tendsto_real hu_meas (hint_meas.comp measurable_fst)).compl
  have hBad_prod : ((sampleMeasureFin M X).prod (infiniteSampleMeasure X)) Bad = 0 := by
    rw [Measure.prod_apply hBad_meas,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hBad_meas)]
    refine ae_of_all _ fun z ↦ ?_
    have hz_meas : Measurable (ind z) := hind_joint.comp (measurable_const.prodMk measurable_id)
    have hslln := ae_tendsto_cesaro_bounded X hz_meas
      (fun x ↦ by dsimp only [ind]; split_ifs <;> norm_num)
    simpa [Bad, u, ae_iff] using hslln
  have hBad_pre : (infiniteSampleMeasure X) ((splitNatEquiv X M) ⁻¹' Bad) = 0 := by
    rw [← Measure.map_apply (splitNatEquiv X M).measurable hBad_meas,
      map_splitNatEquiv_infiniteSample]
    exact hBad_prod
  rw [ae_iff]
  refine measure_mono_null ?_ hBad_pre
  intro ω hω htend
  have hint_eq : ∫ x, ind (fun i : Fin M ↦ ω i.1) x ∂X.measure =
      X.measure.real (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)) := by
    have hset : MeasurableSet (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)) :=
      MeasurableSet.iInter fun _ ↦ Metric.isOpen_ball.measurableSet
    have hind_eq : ind (fun i : Fin M ↦ ω i.1) =
        (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : ∀ a : Fin k, dist x (ω (s a)) < ((r a).1 : ℝ) <;> simp [ind, hx]
    rw [hind_eq, integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one]
  dsimp only [mem_ofPred_eq] at hω
  exact hω (hint_eq ▸ tendsto_shifted_cesaro M htend)

private theorem ae_denseRange_of_isOpenPos (X : MetricMeasureSpace.{u})
    [X.measure.IsOpenPosMeasure] :
    ∀ᵐ ω ∂infiniteSampleMeasure X, DenseRange ω := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Nonempty D := hD_dense.nonempty.to_subtype
  have : Countable D := hD_count.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat D
  let c : ℕ → X := fun n ↦ (f n).1
  have hc : DenseRange c := hD_dense.mono fun x hx ↦
    ⟨(hf ⟨x, hx⟩).choose, congrArg Subtype.val (hf ⟨x, hx⟩).choose_spec⟩
  have hev : ∀ (m : ℕ) (q : {q : ℚ // 0 < q}), ∀ᵐ ω ∂infiniteSampleMeasure X,
      ∃ j : ℕ, dist (ω j) (c m) < (q.1 : ℝ) := fun m q ↦ by
    let g : X → ℝ := fun x ↦ if dist x (c m) < (q.1 : ℝ) then 1 else 0
    have hg_meas : Measurable g :=
      Measurable.ite (Metric.isOpen_ball (x := c m) (ε := (q.1 : ℝ))).measurableSet
        measurable_const measurable_const
    have hslln := ae_tendsto_cesaro_bounded X hg_meas
      (fun x ↦ by dsimp only [g]; split_ifs <;> norm_num)
    have hexp : ∫ x, g x ∂X.measure = X.measure.real (Metric.ball (c m) (q.1 : ℝ)) := by
      rw [show g = (Metric.ball (c m) (q.1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) by
        ext x; by_cases hx : dist x (c m) < (q.1 : ℝ) <;> simp [g, hx],
        integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
        mul_one]
    rw [hexp] at hslln
    have hne : (Metric.ball (c m) (q.1 : ℝ)).Nonempty :=
      ⟨c m, Metric.mem_ball_self (by exact_mod_cast q.2)⟩
    have hpos : 0 < X.measure.real (Metric.ball (c m) (q.1 : ℝ)) :=
      ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos X.measure hne).ne' (measure_ne_top _ _)
    filter_upwards [hslln] with ω hω
    obtain ⟨N, hN⟩ := (hω.eventually (eventually_gt_nhds hpos)).exists
    have hsum_pos : 0 < ∑ j ∈ Finset.range N, g (ω j) := by
      by_contra hle; push Not at hle
      linarith [div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg N)]
    obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    exact ⟨j, by by_contra hnot; simp [g, hnot] at hj_ne⟩
  filter_upwards [ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun q ↦ hev m q] with ω hω
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨q, hqpos, hqlt⟩ := exists_pos_rat_lt (half_pos hε)
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hc x (q : ℝ) (by exact_mod_cast hqpos)
  obtain ⟨j, hj⟩ := hω m ⟨q, hqpos⟩
  have hj' : dist (c m) (ω j) < (q : ℝ) := by simpa only [dist_comm] using hj
  exact ⟨j, (dist_triangle x (c m) (ω j)).trans_lt (by linarith)⟩

private theorem exists_isometry_of_denseRange {α : Type u} {β : Type v}
    [MetricSpace α] [MetricSpace β] [CompleteSpace β] (u : ℕ → α) (v : ℕ → β)
    (hu : DenseRange u) (hdist : ∀ i j, dist (v i) (v j) = dist (u i) (u j)) :
    ∃ T : α → β, Isometry T ∧ ∀ n, T (u n) = v n := by
  classical
  let f₀ : α → β := fun x ↦ if h : x ∈ Set.range u then v h.choose else v 0
  have hf₀_apply : ∀ n, f₀ (u n) = v n := fun n ↦ by
    have hn : u n ∈ Set.range u := ⟨n, rfl⟩
    simp only [f₀, hn, ↓reduceDIte]
    rw [← dist_eq_zero, hdist, hn.choose_spec, dist_self]
  have hf₀_dist : ∀ x ∈ Set.range u, ∀ y ∈ Set.range u, dist (f₀ x) (f₀ y) = dist x y := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hf₀_apply i, hf₀_apply j, hdist i j]
  have huc : UniformContinuousOn f₀ (Set.range u) :=
    Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ⟨ε, hε, fun x hx y hy hxy ↦ by
      rwa [hf₀_dist x hx y hy]⟩
  have hlim : ∀ x : α, ∃ y : β, Tendsto f₀ (𝓝[Set.range u] x) (𝓝 y) := fun x ↦ by
    have : (𝓝[Set.range u] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hu x)
    refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    have hmem : Metric.ball x (δ / 2) ∩ Set.range u ∈ 𝓝[Set.range u] x := by
      rw [Set.inter_comm]
      exact inter_mem_nhdsWithin (Set.range u) (Metric.ball_mem_nhds x (half_pos hδ))
    refine ⟨f₀ '' (Metric.ball x (δ / 2) ∩ Set.range u), Filter.image_mem_map hmem, ?_⟩
    rintro _ ⟨x₁, ⟨hx₁_b, hx₁_u⟩, rfl⟩ _ ⟨x₂, ⟨hx₂_b, hx₂_u⟩, rfl⟩
    rw [Metric.mem_ball] at hx₁_b hx₂_b
    exact hucδ x₁ hx₁_u x₂ hx₂_u ((dist_triangle_right x₁ x₂ x).trans_lt (by linarith))
  let T : α → β := extendFrom (Set.range u) f₀
  have hT_cont : Continuous T := continuous_extendFrom hu hlim
  have hT_apply : ∀ n, T (u n) = v n := fun n ↦ by
    dsimp only [T]
    rw [extendFrom_extends huc.continuousOn (u n) ⟨n, rfl⟩, hf₀_apply n]
  refine ⟨T, isometry_iff_dist_eq.mpr fun x y ↦ ?_, hT_apply⟩
  have huv : DenseRange (fun p : ℕ × ℕ ↦ (u p.1, u p.2)) := fun ⟨a, b⟩ ↦
    Metric.mem_closure_iff.mpr fun ε hε ↦
      let ⟨i, hi⟩ := Metric.denseRange_iff.mp hu a ε hε
      let ⟨j, hj⟩ := Metric.denseRange_iff.mp hu b ε hε
      ⟨(u i, u j), ⟨(i, j), rfl⟩, max_lt hi hj⟩
  refine congrFun (Continuous.ext_on huv
    (continuous_dist.comp ((hT_cont.comp continuous_fst).prodMk (hT_cont.comp continuous_snd)))
    (continuous_dist.comp (continuous_fst.prodMk continuous_snd)) ?_) ⟨x, y⟩
  rintro _ ⟨⟨i, j⟩, rfl⟩
  simp [hT_apply i, hT_apply j, hdist i j]

private theorem map_measure_eq_of_ball_inter_freq {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} (e : X ≃ᵢ Y) (ω₁ : ℕ → X) (ω₂ : ℕ → Y)
    (hω₂_dense : DenseRange ω₂) (he_apply : ∀ n, e (ω₁ n) = ω₂ n)
    (hfreq₁ : ∀ (k : ℕ) (s : Fin k → ℕ) (r : Fin k → {q : ℚ // 0 < q}),
      Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω₁ j) (ω₁ (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
        atTop (𝓝 (X.measure.real (⋂ a : Fin k, Metric.ball (ω₁ (s a)) ((r a).1 : ℝ)))))
    (hfreq₂ : ∀ (k : ℕ) (s : Fin k → ℕ) (r : Fin k → {q : ℚ // 0 < q}),
      Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω₂ j) (ω₂ (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
        atTop (𝓝 (Y.measure.real (⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ))))) :
    Measure.map e X.measure = Y.measure := by
  let C : Set (Set Y) :=
    { S | ∃ (k : ℕ) (s : Fin k → ℕ) (r : Fin k → {q : ℚ // 0 < q}),
      S = ⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ) }
  have hpi : IsPiSystem C := by
    rintro _ ⟨k₁, s₁, r₁, rfl⟩ _ ⟨k₂, s₂, r₂, rfl⟩ _
    exact ⟨k₁ + k₂, Fin.append s₁ s₂, Fin.append r₁ r₂, by
      ext y; simp [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_add]⟩
  have hgen : (inferInstance : MeasurableSpace Y) = MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := Y)]
    refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · let I := { p : ℕ × {q : ℚ // 0 < q} // Metric.ball (ω₂ p.1) (p.2.1 : ℝ) ⊆ U }
      have hU_eq : U = ⋃ p : I, Metric.ball (ω₂ p.1.1) (p.1.2.1 : ℝ) := by
        ext y
        simp only [mem_iUnion]
        refine ⟨fun hy ↦ ?_, fun ⟨p, hp⟩ ↦ p.2 hp⟩
        obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hU y hy
        obtain ⟨q, hqpos, hqlt⟩ := exists_pos_rat_lt (half_pos hεpos)
        obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hω₂_dense y (q : ℝ) (by exact_mod_cast hqpos)
        refine ⟨⟨⟨n, ⟨q, hqpos⟩⟩, fun z hz ↦ hball ?_⟩, Metric.mem_ball.mpr hn⟩
        rw [Metric.mem_ball] at hz ⊢
        have hn' : dist (ω₂ n) y < (q : ℝ) := by simpa only [dist_comm] using hn
        exact (dist_triangle z (ω₂ n) y).trans_lt (by linarith)
      rw [hU_eq]
      exact MeasurableSet.iUnion fun p ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨1, fun _ ↦ p.1.1, fun _ ↦ p.1.2, by ext z; simp⟩
    · rintro _ ⟨k, s, r, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        (isOpen_iInter_of_finite fun _ ↦ Metric.isOpen_ball)
  have : IsProbabilityMeasure (Measure.map e X.measure) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite C hgen hpi (fun S hS ↦ ?_) (by simp)
  rcases hS with ⟨k, s, r, rfl⟩
  have hpre : e ⁻¹' (⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ)) =
      ⋂ a : Fin k, Metric.ball (ω₁ (s a)) ((r a).1 : ℝ) := by
    ext x; simp [← he_apply, e.dist_eq]
  have hreal : (Measure.map e X.measure).real
      (⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ)) =
      Y.measure.real (⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ)) := by
    rw [measureReal_def, Measure.map_apply e.continuous.measurable
      (MeasurableSet.iInter fun _ ↦ Metric.isOpen_ball.measurableSet), hpre, ← measureReal_def]
    have hseq : (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω₁ j) (ω₁ (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ)) =
        (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω₂ j) (ω₂ (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) /
          (N : ℝ)) := by
      ext N; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp [← he_apply, e.dist_eq]
    have hf1 := hfreq₁ k s r
    rw [hseq] at hf1
    exact tendsto_nhds_unique hf1 (hfreq₂ k s r)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

private theorem exists_good_sample_event (X : MetricMeasureSpace.{u})
    [X.measure.IsOpenPosMeasure] :
    ∃ E : Set (ℕ → X), MeasurableSet E ∧ infiniteSampleMeasure X E = 1 ∧
      ∀ ω ∈ E, DenseRange ω ∧
        ∀ (k : ℕ) (s : Fin k → ℕ) (r : Fin k → {q : ℚ // 0 < q}),
          Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
            if ∀ a : Fin k, dist (ω j) (ω (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) /
              (N : ℝ))
            atTop (𝓝 (X.measure.real (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)))) := by
  have hae : ∀ᵐ ω ∂infiniteSampleMeasure X, DenseRange ω ∧
      ∀ (k : ℕ) (s : Fin k → ℕ) (r : Fin k → {q : ℚ // 0 < q}),
        Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
          if ∀ a : Fin k, dist (ω j) (ω (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
          atTop (𝓝 (X.measure.real (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)))) :=
    (ae_denseRange_of_isOpenPos X).and <|
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun r ↦
        ae_tendsto_ball_inter_freq X k s r
  obtain ⟨E, hE_sub, hE_meas, hE_ae⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  refine ⟨Eᶜ, hE_meas.compl, ?_, fun ω hω ↦ by by_contra hnot; exact hω (hE_sub hnot)⟩
  simp [measure_compl hE_meas (measure_ne_top _ _), hE_ae]

private theorem isMMIsomorphic_of_infiniteDistanceMatrixLaw_eq_isOpenPos
    {X : MetricMeasureSpace.{u}} {Y : MetricMeasureSpace.{v}}
    [X.measure.IsOpenPosMeasure] [Y.measure.IsOpenPosMeasure]
    (h : infiniteDistanceMatrixLaw X = infiniteDistanceMatrixLaw Y) :
    IsMMIsomorphic X Y := by
  obtain ⟨E₁, hE₁_meas, hE₁_one, hE₁_prop⟩ := exists_good_sample_event X
  obtain ⟨E₂, hE₂_meas, hE₂_one, hE₂_prop⟩ := exists_good_sample_event Y
  let eMat : Matrix ℕ ℕ ℝ ≃ₜ (ℕ × ℕ → ℝ) :=
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun f i j ↦ f (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun p ↦ continuous_apply_apply p.1 p.2
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }
  let _ : SecondCountableTopology (Matrix ℕ ℕ ℝ) := eMat.isEmbedding.secondCountableTopology
  have han₁ : AnalyticSet (infiniteDistanceMatrix '' E₁) :=
    hE₁_meas.analyticSet_image (measurable_infiniteDistanceMatrix X)
  have han₂ : AnalyticSet (infiniteDistanceMatrix '' E₂) :=
    hE₂_meas.analyticSet_image (measurable_infiniteDistanceMatrix Y)
  have hnot_disj : ¬ Disjoint (infiniteDistanceMatrix '' E₁) (infiniteDistanceMatrix '' E₂) := by
    intro hdisj
    obtain ⟨B, hB₁, hB₂, hB_meas⟩ := han₁.measurablySeparable han₂ hdisj
    have hM₁ : infiniteDistanceMatrixLaw X B = 1 := by
      rw [infiniteDistanceMatrixLaw,
        Measure.map_apply (measurable_infiniteDistanceMatrix X) hB_meas]
      exact le_antisymm prob_le_one (hE₁_one ▸ measure_mono (Set.image_subset_iff.mp hB₁))
    have hM₂ : infiniteDistanceMatrixLaw Y B = 0 := by
      rw [infiniteDistanceMatrixLaw,
        Measure.map_apply (measurable_infiniteDistanceMatrix Y) hB_meas]
      have hsub : infiniteDistanceMatrix ⁻¹' B ⊆ E₂ᶜ :=
        fun ω hω hmem ↦ Set.disjoint_left.mp hB₂ ⟨ω, hmem, rfl⟩ hω
      refine measure_mono_null hsub ?_
      simp [measure_compl hE₂_meas (measure_ne_top _ _), hE₂_one]
    rw [h, hM₂] at hM₁
    exact zero_ne_one hM₁
  obtain ⟨_, ⟨ω₁, hω₁, rfl⟩, ⟨ω₂, hω₂, hmat⟩⟩ := Set.not_disjoint_iff.mp hnot_disj
  have hdist : ∀ i j, dist (ω₂ i) (ω₂ j) = dist (ω₁ i) (ω₁ j) := fun i j ↦ by
    simpa [infiniteDistanceMatrix] using congrArg (fun M : Matrix ℕ ℕ ℝ ↦ M i j) hmat
  obtain ⟨hω₁_dense, hω₁_freq⟩ := hE₁_prop ω₁ hω₁
  obtain ⟨hω₂_dense, hω₂_freq⟩ := hE₂_prop ω₂ hω₂
  obtain ⟨T, hT_isom, hT_apply⟩ := exists_isometry_of_denseRange ω₁ ω₂ hω₁_dense hdist
  obtain ⟨S, hS_isom, hS_apply⟩ :=
    exists_isometry_of_denseRange ω₂ ω₁ hω₂_dense fun i j ↦ (hdist i j).symm
  have hST : LeftInverse S T := fun x ↦ congrFun (Continuous.ext_on hω₁_dense
    (hS_isom.continuous.comp hT_isom.continuous) continuous_id
    (by rintro _ ⟨n, rfl⟩; simp [hT_apply n, hS_apply n])) x
  have hTS : RightInverse S T := fun y ↦ congrFun (Continuous.ext_on hω₂_dense
    (hT_isom.continuous.comp hS_isom.continuous) continuous_id
    (by rintro _ ⟨n, rfl⟩; simp [hS_apply n, hT_apply n])) y
  let e : X ≃ᵢ Y := ⟨⟨T, S, hST, hTS⟩, hT_isom⟩
  have hmap := map_measure_eq_of_ball_inter_freq e ω₁ ω₂ hω₂_dense hT_apply hω₁_freq hω₂_freq
  exact isMMIsomorphic_of_measurePreserving_isometry e.isometry ⟨e.continuous.measurable, hmap⟩

/-- **Gromov's Reconstruction Theorem** (sufficiency): if all finite `k`-point distance-matrix
distributions of two mm-spaces `X` and `Y` coincide, then `X` and `Y` are mm-isomorphic. -/
theorem isMMIsomorphic_of_forall_distanceMatrixLaw_eq {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}}
    (h : ∀ k : ℕ, distanceMatrixLaw k X = distanceMatrixLaw k Y) :
    IsMMIsomorphic X Y := by
  have hsupp : ∀ k : ℕ, distanceMatrixLaw k X.supportSpace = distanceMatrixLaw k Y.supportSpace :=
    fun k ↦ by rw [distanceMatrixLaw_supportSpace, distanceMatrixLaw_supportSpace, h k]
  have hinf := infiniteDistanceMatrixLaw_eq_of_forall_fin hsupp
  have : X.supportSpace.measure.IsOpenPosMeasure := X.instIsOpenPosMeasureSupportMeasure
  have : Y.supportSpace.measure.IsOpenPosMeasure := Y.instIsOpenPosMeasureSupportMeasure
  have hiso := isMMIsomorphic_of_infiniteDistanceMatrixLaw_eq_isOpenPos hinf
  exact (isMMIsomorphic_supportSpace X).trans (hiso.trans (isMMIsomorphic_supportSpace Y).symm)

/-- **Gromov's Reconstruction Theorem**: two Polish Borel probability metric measure spaces `X` and
`Y` (allowing atoms and proper closed supports) are mm-isomorphic if and only if their `k`-point
distance-matrix laws coincide for every `k : ℕ`. -/
theorem isMMIsomorphic_iff_forall_distanceMatrixLaw_eq {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} :
    IsMMIsomorphic X Y ↔ ∀ k : ℕ, distanceMatrixLaw k X = distanceMatrixLaw k Y :=
  ⟨fun h k ↦ h.distanceMatrixLaw_eq k, isMMIsomorphic_of_forall_distanceMatrixLaw_eq⟩

end Reconstruction

/-! ### 6. Canonical Examples and Separation Witnesses -/

/-- The universe-polymorphic one-point Gromov metric measure space `(PUnit, δ_*)`. -/
def pointSpace : MetricMeasureSpace.{u} :=
  MetricMeasureSpace.ofProbabilityMeasure (Measure.dirac PUnit.unit)

/-- The `Type 0` one-point Gromov metric measure space `(Unit, δ_())`. -/
def unitPointSpace : MetricMeasureSpace.{0} :=
  MetricMeasureSpace.ofProbabilityMeasure (Measure.dirac ())

/-- The symmetric two-point Gromov metric measure space on `ℝ` with atoms at `0` and `d`,
each carrying mass `1 / 2`. -/
def twoPointSpace (d : ℝ) : MetricMeasureSpace.{0} :=
  have : IsProbabilityMeasure
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac d) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  MetricMeasureSpace.ofProbabilityMeasure
    ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac d)

/-- The unit-interval Lebesgue Gromov metric measure space `([0, 1], Leb)`. -/
def unitIntervalSpace : MetricMeasureSpace.{0} :=
  let μ : Measure (Set.Icc (0 : ℝ) 1) := (volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val
  have : IsProbabilityMeasure μ := ⟨by
    have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    rw [hemb.comap_apply, image_univ, Subtype.range_coe, Measure.restrict_apply_self,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  MetricMeasureSpace.ofProbabilityMeasure μ

/-- The standard Gaussian Gromov metric measure space `(ℝ, N(0, 1))`. -/
def gaussianSpace : MetricMeasureSpace.{0} :=
  MetricMeasureSpace.ofProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1)

/-- Separation witness: `unitPointSpace` is not mm-isomorphic to `twoPointSpace d` for any
`d > 0`. -/
theorem not_isMMIsomorphic_unitPointSpace_twoPointSpace {d : ℝ} (hd : 0 < d) :
    ¬ IsMMIsomorphic unitPointSpace (twoPointSpace d) := by
  rintro ⟨e⟩
  let μ₂ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac d
  have hmem_atom : ∀ a : ℝ, a = 0 ∨ a = d → a ∈ μ₂.support := fun a ha ↦ by
    rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVU, hVopen, haV⟩ := mem_nhds_iff.mp hU
    refine (?_ : 0 < μ₂ V).trans_le (measure_mono hVU)
    rcases ha with rfl | rfl
    · simp only [μ₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hVopen.measurableSet, indicator_of_mem haV]
      exact lt_of_lt_of_le (by simp) le_self_add
    · simp only [μ₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hVopen.measurableSet, indicator_of_mem haV]
      exact lt_of_lt_of_le (by simp) le_add_self
  let y₀ : (twoPointSpace d).support := ⟨(0 : ℝ), hmem_atom 0 (Or.inl rfl)⟩
  let yd : (twoPointSpace d).support := ⟨d, hmem_atom d (Or.inr rfl)⟩
  have hsub : e.symm y₀ = e.symm yd :=
    Subtype.ext ((rfl : (e.symm y₀).1 = ()).trans (rfl : (e.symm yd).1 = ()).symm)
  have hdist := e.symm.dist_eq y₀ yd
  rw [hsub, dist_self] at hdist
  have hd_eq : dist y₀ yd = d := by
    change dist (0 : ℝ) d = d; rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hd]
  linarith

end GromovMM
