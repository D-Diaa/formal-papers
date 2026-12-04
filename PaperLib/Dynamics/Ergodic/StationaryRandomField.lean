module

public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.Group.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Count

/-!
# Stationary Random Fields and Additive Measure-Preserving Actions

This module develops a paper-independent, universe-polymorphic foundation for measurable and
measure-preserving actions of additive abelian groups on probability spaces, stationary random
fields, ergodic actions, and shift- or translate-equivariant random sets and point families,
proved entirely under standard Lean axioms. Measure-preserving additive actions are represented via
the canonical `PaperLib.MeasureTheory.IsMeasurePreservingAddAction` from
`PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic`.

## Main declarations

- **Measurable and measure-preserving additive actions**:
  `Dynamics.IsMeasurableAddAction`, `Dynamics.IsMeasurableAddAction.measurableEquiv`,
  `Dynamics.isMeasurableAddAction_of_measurePreservingAddAction`,
  `Dynamics.isMeasurePreservingAddAction_neg`,
  `Dynamics.measure_preimage_of_measurePreservingAddAction`,
  `Dynamics.measure_image_of_measurePreservingAddAction`,
  `Dynamics.integral_comp_of_measurePreservingAddAction`,
  `Dynamics.lintegral_comp_of_measurePreservingAddAction`.
- **Stationary random fields**:
  `Dynamics.IsStationaryRandomField`, `Dynamics.isStationaryRandomField_const`,
  `Dynamics.isStationaryRandomField_of_orbit`, `Dynamics.IsStationaryRandomField.comp`,
  `Dynamics.IsStationaryRandomField.comp₂`, `Dynamics.IsStationaryRandomField.add`,
  `Dynamics.IsStationaryRandomField.sub`, `Dynamics.IsStationaryRandomField.neg`,
  `Dynamics.IsStationaryRandomField.mul`, `Dynamics.IsStationaryRandomField.const_smul`,
  `Dynamics.IsStationaryRandomField.smul`, `Dynamics.IsStationaryRandomField.identDistrib`,
  `Dynamics.IsStationaryRandomField.integral_eq_zero`,
  `Dynamics.IsStationaryRandomField.integral_eq`,
  `Dynamics.IsStationaryRandomField.memLp_iff`,
  `Dynamics.IsStationaryRandomField.integrable_iff`,
  `Dynamics.IsStationaryRandomField.variance_eq`.
- **Ergodic actions**:
  `Dynamics.IsErgodicMeasureAction`, `Dynamics.isErgodicMeasureAction_iff_compl`,
  `Dynamics.isErgodicMeasureAction_of_ergodicVAdd`,
  `Dynamics.IsErgodicMeasureAction.ae_eq_const_of_invariant`,
  `Dynamics.IsErgodicMeasureAction.ae_eq_integral_of_invariant`.
- **Equivariant random sets and point families**:
  `Dynamics.IsShiftEquivariantSet`, `Dynamics.IsTranslateEquivariantSet`,
  `Dynamics.isTranslateEquivariantSet_iff_isShiftEquivariantSet_neg`,
  `Dynamics.IsShiftEquivariantSet.indicator_stationary`,
  `Dynamics.IsShiftEquivariantSet.piecewise_const_stationary`,
  `Dynamics.IsShiftEquivariantSet.compl`, `Dynamics.IsShiftEquivariantSet.union`,
  `Dynamics.IsShiftEquivariantSet.inter`, `Dynamics.IsShiftEquivariantSet.closure`,
  `Dynamics.IsTranslateEquivariantSet.indicator_stationary_neg`,
  `Dynamics.IsTranslateEquivariantSet.closure`,
  `Dynamics.IsShiftEquivariantPointFamily`, `Dynamics.IsTranslateEquivariantPointFamily`,
  `Dynamics.isTranslateEquivariantPointFamily_iff_isShiftEquivariantPointFamily_neg`,
  `Dynamics.IsShiftEquivariantPointFamily.range_isShiftEquivariantSet`,
  `Dynamics.IsTranslateEquivariantPointFamily.range_isTranslateEquivariantSet`,
  `Dynamics.IsShiftEquivariantPointFamily.germGrain_isShiftEquivariantSet`,
  `Dynamics.IsTranslateEquivariantPointFamily.germGrain_isTranslateEquivariantSet`.
- **Non-degenerate positive and negative witnesses**:
  `Dynamics.exists_nontrivial_ergodic_stationary_randomField`,
  `Dynamics.exists_nontrivial_measurePreserving_not_ergodic`,
  `Dynamics.exists_nontrivial_not_isStationaryRandomField`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Dynamics

/-! ### 1. Measurable additive group actions -/

section MeasurableAddAction

variable {G Ω : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableSpace Ω]

/-- A jointly measurable action of an additive abelian group `G` on a measurable space `Ω`. -/
def IsMeasurableAddAction (τ : G → Ω → Ω) : Prop :=
  Measurable (Function.uncurry τ) ∧
    (∀ x y : G, ∀ ω : Ω, τ (x + y) ω = τ x (τ y ω)) ∧
    (∀ ω : Ω, τ 0 ω = ω)

/-- Characterization of `Dynamics.IsMeasurableAddAction`. -/
@[simp]
lemma isMeasurableAddAction_iff {τ : G → Ω → Ω} :
    IsMeasurableAddAction τ ↔
      Measurable (Function.uncurry τ) ∧
        (∀ x y : G, ∀ ω : Ω, τ (x + y) ω = τ x (τ y ω)) ∧
        (∀ ω : Ω, τ 0 ω = ω) :=
  Iff.rfl

/-- Definitional equality unfolding `Dynamics.IsMeasurableAddAction`. -/
lemma isMeasurableAddAction_def (τ : G → Ω → Ω) :
    IsMeasurableAddAction τ =
      (Measurable (Function.uncurry τ) ∧
        (∀ x y : G, ∀ ω : Ω, τ (x + y) ω = τ x (τ y ω)) ∧
        (∀ ω : Ω, τ 0 ω = ω)) := by rfl

namespace IsMeasurableAddAction

variable {τ : G → Ω → Ω}

/-- Joint measurability of a measurable additive action. -/
theorem measurable_uncurry (hτ : IsMeasurableAddAction τ) : Measurable (Function.uncurry τ) :=
  hτ.1

/-- Additivity law `τ (x + y) ω = τ x (τ y ω)` of a measurable additive action. -/
theorem map_add (hτ : IsMeasurableAddAction τ) (x y : G) (ω : Ω) :
    τ (x + y) ω = τ x (τ y ω) :=
  hτ.2.1 x y ω

/-- Identity law `τ 0 ω = ω` of a measurable additive action. -/
theorem map_zero (hτ : IsMeasurableAddAction τ) (ω : Ω) : τ 0 ω = ω :=
  hτ.2.2 ω

/-- Each individual shift `τ x : Ω → Ω` is measurable. -/
theorem measurable (hτ : IsMeasurableAddAction τ) (x : G) : Measurable (τ x) :=
  hτ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Left cancellation `τ (-x) (τ x ω) = ω`. -/
theorem map_neg_left (hτ : IsMeasurableAddAction τ) (x : G) (ω : Ω) :
    τ (-x) (τ x ω) = ω := by
  rw [← hτ.map_add, neg_add_cancel, hτ.map_zero]

/-- Right cancellation `τ x (τ (-x) ω) = ω`. -/
theorem map_neg_right (hτ : IsMeasurableAddAction τ) (x : G) (ω : Ω) :
    τ x (τ (-x) ω) = ω := by
  rw [← hτ.map_add, add_neg_cancel, hτ.map_zero]

/-- `τ (-x)` is a left inverse to `τ x`. -/
theorem leftInverse_neg (hτ : IsMeasurableAddAction τ) (x : G) :
    Function.LeftInverse (τ (-x)) (τ x) :=
  hτ.map_neg_left x

/-- `τ (-x)` is a right inverse to `τ x`. -/
theorem rightInverse_neg (hτ : IsMeasurableAddAction τ) (x : G) :
    Function.RightInverse (τ (-x)) (τ x) :=
  hτ.map_neg_right x

/-- Each shift `τ x` is bijective, with two-sided inverse `τ (-x)`. -/
theorem bijective (hτ : IsMeasurableAddAction τ) (x : G) : Function.Bijective (τ x) :=
  ⟨(hτ.leftInverse_neg x).injective, (hτ.rightInverse_neg x).surjective⟩

/-- The measurable automorphism of `Ω` given by `τ x` with inverse `τ (-x)`. -/
@[expose] def measurableEquiv (hτ : IsMeasurableAddAction τ) (x : G) : Ω ≃ᵐ Ω where
  toFun := τ x
  invFun := τ (-x)
  left_inv := hτ.leftInverse_neg x
  right_inv := hτ.rightInverse_neg x
  measurable_toFun := hτ.measurable x
  measurable_invFun := hτ.measurable (-x)

/-- Evaluation of `IsMeasurableAddAction.measurableEquiv`. -/
@[simp]
theorem measurableEquiv_apply (hτ : IsMeasurableAddAction τ) (x : G) (ω : Ω) :
    hτ.measurableEquiv x ω = τ x ω :=
  rfl

/-- Evaluation of the inverse of `IsMeasurableAddAction.measurableEquiv`. -/
@[simp]
theorem measurableEquiv_symm_apply (hτ : IsMeasurableAddAction τ) (x : G) (ω : Ω) :
    (hτ.measurableEquiv x).symm ω = τ (-x) ω :=
  rfl

/-- Negating the group parameter yields a measurable additive action when `G` is abelian and
negation is measurable. -/
theorem neg [MeasurableNeg G] (hτ : IsMeasurableAddAction τ) :
    IsMeasurableAddAction (fun y ↦ τ (-y)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcomp : Function.uncurry (fun y ↦ τ (-y)) =
        Function.uncurry τ ∘ Prod.map (- ·) id := by
      funext ⟨y, ω⟩
      rfl
    rw [hcomp]
    exact hτ.measurable_uncurry.comp (measurable_neg.prodMap measurable_id)
  · intro x y ω
    dsimp only
    rw [neg_add, hτ.map_add]
  · intro ω
    dsimp only
    rw [neg_zero, hτ.map_zero]

/-- Any `AddAction G Ω` with jointly measurable `+ᵥ` defines an `IsMeasurableAddAction`. -/
theorem of_vadd [AddAction G Ω] [MeasurableVAdd₂ G Ω] :
    IsMeasurableAddAction (fun (x : G) (ω : Ω) ↦ x +ᵥ ω) :=
  ⟨measurable_vadd, fun x y ω ↦ add_vadd x y ω, fun ω ↦ zero_vadd G ω⟩

end IsMeasurableAddAction

end MeasurableAddAction

/-! ### 2. Measure-preserving additive group actions (bridging to `MeasureTheory`) -/

section MeasurePreservingAddAction

/-- Extract a `Dynamics.IsMeasurableAddAction` from a canonical
`PaperLib.MeasureTheory.IsMeasurePreservingAddAction` over an additive commutative group. -/
theorem isMeasurableAddAction_of_measurePreservingAddAction {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableSpace Ω] {P : Measure Ω} {τ : G → Ω → Ω}
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P) :
    IsMeasurableAddAction τ :=
  ⟨hτ.measurable_uncurry, fun x y ω ↦ hτ.map_add x y ω, fun ω ↦ hτ.map_zero ω⟩

/-- Negating the group parameter preserves
`PaperLib.MeasureTheory.IsMeasurePreservingAddAction` for an additive commutative group with
measurable negation. -/
theorem isMeasurePreservingAddAction_neg {G Ω : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableNeg G] [MeasurableSpace Ω] {P : Measure Ω} {τ : G → Ω → Ω}
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P) :
    PaperLib.MeasureTheory.IsMeasurePreservingAddAction (fun y ↦ τ (-y)) P := by
  refine ⟨fun ω ↦ ?_, fun x y ω ↦ ?_, ?_, fun x ↦ hτ.measurePreserving (-x)⟩
  · dsimp only; rw [neg_zero, hτ.map_zero]
  · dsimp only; rw [neg_add, hτ.map_add]
  · have hcomp : Function.uncurry (fun y ↦ τ (-y)) =
        Function.uncurry τ ∘ Prod.map (- ·) id := by
      funext ⟨y, ω⟩
      rfl
    rw [hcomp]
    exact hτ.measurable_uncurry.comp (measurable_neg.prodMap measurable_id)

/-- Preimage measure invariance `P (τ x ⁻¹' A) = P A` for null-measurable sets `A`. -/
theorem measure_preimage_of_measurePreservingAddAction {G Ω : Type*} [AddMonoid G]
    [MeasurableSpace G] [MeasurableSpace Ω] {P : Measure Ω} {τ : G → Ω → Ω}
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P) (x : G) {A : Set Ω}
    (hA : NullMeasurableSet A P) : P (τ x ⁻¹' A) = P A :=
  (hτ.measurePreserving x).measure_preimage hA

/-- Forward image measure invariance `P (τ x '' A) = P A` for measurable sets `A`. -/
theorem measure_image_of_measurePreservingAddAction {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableSpace Ω] {P : Measure Ω} {τ : G → Ω → Ω}
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P) (x : G) {A : Set Ω}
    (hA : MeasurableSet A) : P (τ x '' A) = P A := by
  have hm := isMeasurableAddAction_of_measurePreservingAddAction hτ
  have himg : τ x '' A = τ (-x) ⁻¹' A := by
    ext ω
    constructor
    · rintro ⟨ω', hω', rfl⟩
      simpa only [mem_preimage, hm.map_neg_left] using hω'
    · intro hω
      exact ⟨τ (-x) ω, hω, hm.map_neg_right x ω⟩
  rw [himg]
  exact measure_preimage_of_measurePreservingAddAction hτ (-x) hA.nullMeasurableSet

/-- Bochner integral invariance `∫ ω, F (τ x ω) ∂P = ∫ ω, F ω ∂P`. -/
theorem integral_comp_of_measurePreservingAddAction {G Ω E : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {τ : G → Ω → Ω} (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P)
    (x : G) (F : Ω → E) :
    ∫ ω, F (τ x ω) ∂P = ∫ ω, F ω ∂P := by
  have hmp : MeasurePreserving
      ((isMeasurableAddAction_of_measurePreservingAddAction hτ).measurableEquiv x) P P :=
    hτ.measurePreserving x
  exact hmp.integral_comp' F

/-- Lebesgue integral invariance `∫⁻ ω, F (τ x ω) ∂P = ∫⁻ ω, F ω ∂P`. -/
theorem lintegral_comp_of_measurePreservingAddAction {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableSpace Ω] {P : Measure Ω} {τ : G → Ω → Ω}
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P) (x : G) (F : Ω → ℝ≥0∞) :
    ∫⁻ ω, F (τ x ω) ∂P = ∫⁻ ω, F ω ∂P := by
  have hm := isMeasurableAddAction_of_measurePreservingAddAction hτ
  have hmp : MeasurePreserving (hm.measurableEquiv x) P P := hτ.measurePreserving x
  exact hmp.lintegral_comp_emb (hm.measurableEquiv x).measurableEmbedding F

end MeasurePreservingAddAction

/-! ### 3. Stationary random fields -/

section StationaryRandomField

variable {G Ω E : Type*} [AddCommGroup G] [MeasurableSpace Ω]

/-- A random field `f : G → Ω → E` is *stationary* with respect to an additive action
`τ : G → Ω → Ω` on `(Ω, P)` if `f (x + y) ω = f x (τ y ω)` for `P`-almost every `ω`, for all
`x, y : G`. -/
def IsStationaryRandomField (P : Measure Ω) (τ : G → Ω → Ω) (f : G → Ω → E) : Prop :=
  ∀ x y : G, ∀ᵐ ω ∂P, f (x + y) ω = f x (τ y ω)

/-- Characterization of `Dynamics.IsStationaryRandomField`. -/
@[simp]
lemma isStationaryRandomField_iff {P : Measure Ω} {τ : G → Ω → Ω} {f : G → Ω → E} :
    IsStationaryRandomField P τ f ↔ ∀ x y : G, ∀ᵐ ω ∂P, f (x + y) ω = f x (τ y ω) :=
  Iff.rfl

/-- Definitional equality unfolding `Dynamics.IsStationaryRandomField`. -/
lemma isStationaryRandomField_def (P : Measure Ω) (τ : G → Ω → Ω) (f : G → Ω → E) :
    IsStationaryRandomField P τ f = (∀ x y : G, ∀ᵐ ω ∂P, f (x + y) ω = f x (τ y ω)) := by rfl

/-- Every constant random field is stationary. -/
theorem isStationaryRandomField_const (P : Measure Ω) (τ : G → Ω → Ω) (c : E) :
    IsStationaryRandomField P τ (fun _ _ ↦ c) :=
  fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

/-- Any field of the form `(x, ω) ↦ g (τ x ω)` induced by an additive action is stationary. -/
theorem isStationaryRandomField_of_orbit [MeasurableSpace G] {P : Measure Ω} {τ : G → Ω → Ω}
    (hτ : IsMeasurableAddAction τ) (g : Ω → E) :
    IsStationaryRandomField P τ (fun x ω ↦ g (τ x ω)) :=
  fun x y ↦ Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [hτ.map_add]

namespace IsStationaryRandomField

variable {P : Measure Ω} {τ : G → Ω → Ω} {f : G → Ω → E}

/-- Almost-everywhere orbit representation `f x ω = f 0 (τ x ω)`. -/
theorem ae_eq_comp (hf : IsStationaryRandomField P τ f) (x : G) :
    f x =ᵐ[P] fun ω ↦ f 0 (τ x ω) := by
  have h := hf 0 x
  rw [zero_add] at h
  exact h

/-- Postcomposition preserves stationarity. -/
theorem comp {F : Type*} (hf : IsStationaryRandomField P τ f) (h : E → F) :
    IsStationaryRandomField P τ (fun x ω ↦ h (f x ω)) := by
  intro x y
  filter_upwards [hf x y] with ω hω
  exact congrArg h hω

/-- Binary pointwise combination preserves stationarity. -/
theorem comp₂ {E' F : Type*} {g : G → Ω → E'} (hf : IsStationaryRandomField P τ f)
    (hg : IsStationaryRandomField P τ g) (h : E → E' → F) :
    IsStationaryRandomField P τ (fun x ω ↦ h (f x ω) (g x ω)) := by
  intro x y
  filter_upwards [hf x y, hg x y] with ω hωf hωg
  rw [hωf, hωg]

/-- Pointwise addition of stationary random fields is stationary. -/
theorem add [Add E] {g : G → Ω → E} (hf : IsStationaryRandomField P τ f)
    (hg : IsStationaryRandomField P τ g) :
    IsStationaryRandomField P τ (fun x ω ↦ f x ω + g x ω) :=
  hf.comp₂ hg (· + ·)

/-- Pointwise subtraction of stationary random fields is stationary. -/
theorem sub [Sub E] {g : G → Ω → E} (hf : IsStationaryRandomField P τ f)
    (hg : IsStationaryRandomField P τ g) :
    IsStationaryRandomField P τ (fun x ω ↦ f x ω - g x ω) :=
  hf.comp₂ hg (· - ·)

/-- Pointwise negation of a stationary random field is stationary. -/
theorem neg [Neg E] (hf : IsStationaryRandomField P τ f) :
    IsStationaryRandomField P τ (fun x ω ↦ -f x ω) :=
  hf.comp (- ·)

/-- Pointwise multiplication of stationary random fields is stationary. -/
theorem mul [Mul E] {g : G → Ω → E} (hf : IsStationaryRandomField P τ f)
    (hg : IsStationaryRandomField P τ g) :
    IsStationaryRandomField P τ (fun x ω ↦ f x ω * g x ω) :=
  hf.comp₂ hg (· * ·)

/-- Constant scalar multiplication of a stationary random field is stationary. -/
theorem const_smul {R : Type*} [SMul R E] (c : R) (hf : IsStationaryRandomField P τ f) :
    IsStationaryRandomField P τ (fun x ω ↦ c • f x ω) :=
  hf.comp (c • ·)

/-- Pointwise scalar multiplication of stationary random fields is stationary. -/
theorem smul {R : Type*} [SMul R E] {r : G → Ω → R} (hr : IsStationaryRandomField P τ r)
    (hf : IsStationaryRandomField P τ f) :
    IsStationaryRandomField P τ (fun x ω ↦ r x ω • f x ω) :=
  hr.comp₂ hf (· • ·)

/-- Every spatial slice `f x` has the same distribution as `f 0`. -/
theorem identDistrib_zero [MeasurableSpace G] [MeasurableSpace E]
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P)
    (hf : IsStationaryRandomField P τ f)
    (hm : AEMeasurable (f 0) P) (x : G) : IdentDistrib (f x) (f 0) P P := by
  have hmp := hτ.measurePreserving x
  have hm_comp : AEMeasurable (f 0 ∘ τ x) P :=
    hm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hcomp : IdentDistrib (f 0 ∘ τ x) (f 0) P P := by
    refine ⟨hm_comp, hm, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable (by rwa [hmp.map_eq]) hmp.measurable.aemeasurable,
      hmp.map_eq]
  exact (IdentDistrib.of_ae_eq hm_comp (hf.ae_eq_comp x).symm).symm.trans hcomp

/-- Any two spatial slices `f x` and `f y` of a stationary random field are identically
distributed. -/
theorem identDistrib [MeasurableSpace G] [MeasurableSpace E]
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P)
    (hf : IsStationaryRandomField P τ f)
    (hm : AEMeasurable (f 0) P) (x y : G) : IdentDistrib (f x) (f y) P P :=
  (hf.identDistrib_zero hτ hm x).trans (hf.identDistrib_zero hτ hm y).symm

/-- Shift invariance of the expectation `∫ ω, f x ω ∂P = ∫ ω, f 0 ω ∂P`. -/
theorem integral_eq_zero [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P)
    (hf : IsStationaryRandomField P τ f)
    (x : G) :
    ∫ ω, f x ω ∂P = ∫ ω, f 0 ω ∂P := by
  rw [integral_congr_ae (hf.ae_eq_comp x)]
  exact integral_comp_of_measurePreservingAddAction hτ x (f 0)

/-- Any two spatial slices of a stationary random field have equal expectations. -/
theorem integral_eq [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P)
    (hf : IsStationaryRandomField P τ f)
    (x y : G) :
    ∫ ω, f x ω ∂P = ∫ ω, f y ω ∂P := by
  rw [hf.integral_eq_zero hτ x, hf.integral_eq_zero hτ y]

/-- `L^p` membership is invariant across spatial slices of a stationary random field. -/
theorem memLp_iff [MeasurableSpace G] [NormedAddCommGroup E]
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P)
    (hf : IsStationaryRandomField P τ f)
    (x : G) (p : ℝ≥0∞) : MemLp (f x) p P ↔ MemLp (f 0) p P := by
  rw [memLp_congr_ae (hf.ae_eq_comp x)]
  have hm := isMeasurableAddAction_of_measurePreservingAddAction hτ
  constructor
  · intro h
    have h' := h.comp_measurePreserving (hτ.measurePreserving (-x))
    have hcomp : ((fun ω ↦ f 0 (τ x ω)) ∘ τ (-x)) = f 0 := by
      funext ω
      simp only [Function.comp_apply, hm.map_neg_right]
    rwa [hcomp] at h'
  · intro h
    exact h.comp_measurePreserving (hτ.measurePreserving x)

/-- Integrability is invariant across spatial slices of a stationary random field. -/
theorem integrable_iff [MeasurableSpace G] [NormedAddCommGroup E]
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P)
    (hf : IsStationaryRandomField P τ f)
    (x : G) :
    Integrable (f x) P ↔ Integrable (f 0) P := by
  simpa only [memLp_one_iff_integrable] using hf.memLp_iff hτ x 1

/-- Shift invariance of the variance `Var[f x; P] = Var[f 0; P]` for real-valued stationary
random fields. -/
theorem variance_eq [MeasurableSpace G] {f : G → Ω → ℝ}
    (hτ : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P)
    (hf : IsStationaryRandomField P τ f)
    (x : G) :
    variance (f x) P = variance (f 0) P := by
  rw [variance_congr (hf.ae_eq_comp x)]
  simp only [variance, evariance]
  have hint : ∫ ω, f 0 (τ x ω) ∂P = ∫ ω, f 0 ω ∂P :=
    integral_comp_of_measurePreservingAddAction hτ x (f 0)
  rw [hint]
  exact congrArg ENNReal.toReal
    (lintegral_comp_of_measurePreservingAddAction hτ x
      (fun ω ↦ ‖f 0 ω - ∫ ω', f 0 ω' ∂P‖ₑ ^ 2))

end IsStationaryRandomField

end StationaryRandomField

/-! ### 4. Ergodic additive measure-preserving actions -/

section ErgodicMeasureAction

variable {G Ω : Type*} [MeasurableSpace Ω]

/-- An action `τ : G → Ω → Ω` on `(Ω, P)` is *ergodic* if every measurable `τ`-invariant
event has measure `0` or `1`. -/
def IsErgodicMeasureAction (P : Measure Ω) (τ : G → Ω → Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet A → (∀ x : G, τ x ⁻¹' A = A) → P A = 0 ∨ P A = 1

/-- Characterization of `Dynamics.IsErgodicMeasureAction`. -/
@[simp]
lemma isErgodicMeasureAction_iff {P : Measure Ω} {τ : G → Ω → Ω} :
    IsErgodicMeasureAction P τ ↔
      ∀ A : Set Ω, MeasurableSet A → (∀ x : G, τ x ⁻¹' A = A) → P A = 0 ∨ P A = 1 :=
  Iff.rfl

/-- Definitional equality unfolding `Dynamics.IsErgodicMeasureAction`. -/
lemma isErgodicMeasureAction_def (P : Measure Ω) (τ : G → Ω → Ω) :
    IsErgodicMeasureAction P τ =
      (∀ A : Set Ω, MeasurableSet A → (∀ x : G, τ x ⁻¹' A = A) → P A = 0 ∨ P A = 1) := by rfl

/-- On a probability space, ergodicity is equivalent to every measurable invariant event being
either null or conull. -/
theorem isErgodicMeasureAction_iff_compl {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : G → Ω → Ω} :
    IsErgodicMeasureAction P τ ↔
      ∀ A : Set Ω, MeasurableSet A → (∀ x : G, τ x ⁻¹' A = A) → P A = 0 ∨ P Aᶜ = 0 := by
  refine ⟨fun h A hA hinv ↦ ?_, fun h A hA hinv ↦ ?_⟩
  · rcases h A hA hinv with h0 | h1
    · exact Or.inl h0
    · right
      rw [measure_compl hA (measure_ne_top P A), measure_univ, h1, tsub_self]
  · rcases h A hA hinv with h0 | h1
    · exact Or.inl h0
    · right
      have hsum : P A + P Aᶜ = 1 := by
        rw [measure_add_measure_compl hA, measure_univ]
      simpa only [h1, add_zero] using hsum

/-- Bridge from Mathlib's `ErgodicVAdd` to `Dynamics.IsErgodicMeasureAction`. -/
theorem isErgodicMeasureAction_of_ergodicVAdd (P : Measure Ω) [IsProbabilityMeasure P]
    [VAdd G Ω] [ErgodicVAdd G Ω P] :
    IsErgodicMeasureAction P (fun (x : G) (ω : Ω) ↦ x +ᵥ ω) := by
  rw [isErgodicMeasureAction_iff_compl]
  intro A hA hinv
  have hae : EventuallyEmptyOrUniv A (ae P) :=
    ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq hA fun x ↦ by
      rw [hinv x]
  rcases eventuallyEmptyOrUniv_iff'.mp hae with hempty | huniv
  · exact Or.inl (ae_eq_empty.mp hempty)
  · exact Or.inr (ae_eq_univ.mp huniv)

/-- Under an ergodic action on a probability space, every measurable `τ`-invariant
real-valued function is `P`-almost everywhere constant. -/
theorem IsErgodicMeasureAction.ae_eq_const_of_invariant {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : G → Ω → Ω} (herg : IsErgodicMeasureAction P τ) {g : Ω → ℝ} (hg : Measurable g)
    (hinv : ∀ x : G, ∀ ω : Ω, g (τ x ω) = g ω) :
    ∃ c : ℝ, ∀ᵐ ω ∂P, g ω = c := by
  let A : ℝ → Set Ω := fun t ↦ {ω | g ω ≤ t}
  have hA_meas : ∀ t : ℝ, MeasurableSet (A t) := fun t ↦ hg measurableSet_Iic
  have hA_inv : ∀ t : ℝ, ∀ x : G, τ x ⁻¹' A t = A t := by
    intro t x
    ext ω
    simp only [A, mem_preimage, mem_ofPred_eq, hinv x ω]
  have hA_zero_one : ∀ t : ℝ, P (A t) = 0 ∨ P (A t) = 1 :=
    fun t ↦ herg (A t) (hA_meas t) (hA_inv t)
  let S : Set ℝ := {t : ℝ | P (A t) = 1}
  have hS_nonempty : S.Nonempty := by
    by_contra hne
    have hall : ∀ n : ℕ, P (A (n : ℝ)) = 0 := by
      intro n
      rcases hA_zero_one (n : ℝ) with h0 | h1
      · exact h0
      · exact False.elim (hne ⟨(n : ℝ), h1⟩)
    have huniv : (⋃ n : ℕ, A (n : ℝ)) = Set.univ := by
      ext ω
      simp only [mem_iUnion, mem_univ, iff_true, A, mem_ofPred_eq]
      exact exists_nat_ge (g ω)
    have hzero : P Set.univ = 0 := by
      rw [← huniv]
      exact measure_iUnion_null hall
    rw [measure_univ] at hzero
    exact one_ne_zero hzero
  have hS_bdd : BddBelow S := by
    by_contra hnb
    rw [bddBelow_def] at hnb
    push Not at hnb
    have hcompl_zero : ∀ n : ℕ, P (A (-(n : ℝ)))ᶜ = 0 := by
      intro n
      obtain ⟨t, htS, htle⟩ := hnb (-(n : ℝ))
      have hsub : A t ⊆ A (-(n : ℝ)) := fun ω hω ↦ le_trans hω htle.le
      have hle : (1 : ℝ≥0∞) ≤ P (A (-(n : ℝ))) := by
        rw [← htS]
        exact measure_mono hsub
      have heq : P (A (-(n : ℝ))) = 1 := le_antisymm prob_le_one hle
      rw [measure_compl (hA_meas _) (measure_ne_top P _), measure_univ, heq, tsub_self]
    have huniv : (⋃ n : ℕ, (A (-(n : ℝ)))ᶜ) = Set.univ := by
      ext ω
      simp only [mem_iUnion, mem_compl_iff, A, mem_ofPred_eq, not_le, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-g ω)
      exact ⟨n, by linarith⟩
    have hzero : P Set.univ = 0 := by
      rw [← huniv]
      exact measure_iUnion_null hcompl_zero
    rw [measure_univ] at hzero
    exact one_ne_zero hzero
  let c : ℝ := sInf S
  refine ⟨c, ?_⟩
  have hlow : ∀ n : ℕ, P (A (c - 1 / ((n : ℝ) + 1))) = 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases hA_zero_one (c - 1 / ((n : ℝ) + 1)) with h0 | h1
    · exact h0
    · have hle : c ≤ c - 1 / ((n : ℝ) + 1) := csInf_le hS_bdd h1
      linarith
  have hhigh : ∀ n : ℕ, P (A (c + 1 / ((n : ℝ) + 1)))ᶜ = 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, htS, htlt⟩ := Real.lt_sInf_add_pos hS_nonempty hpos
    have hsub : A t ⊆ A (c + 1 / ((n : ℝ) + 1)) := fun ω hω ↦ le_trans hω htlt.le
    have h1 : P (A (c + 1 / ((n : ℝ) + 1))) = 1 :=
      le_antisymm prob_le_one (htS ▸ measure_mono hsub)
    rw [measure_compl (hA_meas _) (measure_ne_top P _), measure_univ, h1, tsub_self]
  have hne_sub : {ω | g ω ≠ c} ⊆
      (⋃ n : ℕ, A (c - 1 / ((n : ℝ) + 1))) ∪ (⋃ n : ℕ, (A (c + 1 / ((n : ℝ) + 1)))ᶜ) := by
    intro ω hω
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · left
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      refine mem_iUnion.mpr ⟨n, ?_⟩
      change g ω ≤ c - 1 / ((n : ℝ) + 1)
      linarith
    · right
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      refine mem_iUnion.mpr ⟨n, ?_⟩
      change ¬ (g ω ≤ c + 1 / ((n : ℝ) + 1))
      linarith
  rw [ae_iff]
  have hnull : P ((⋃ n : ℕ, A (c - 1 / ((n : ℝ) + 1))) ∪
      (⋃ n : ℕ, (A (c + 1 / ((n : ℝ) + 1)))ᶜ)) = 0 :=
    measure_union_null (measure_iUnion_null hlow) (measure_iUnion_null hhigh)
  exact measure_mono_null hne_sub hnull

/-- Under an ergodic action on a probability space, every measurable `τ`-invariant
real-valued function equals its expectation `P`-almost everywhere. -/
theorem IsErgodicMeasureAction.ae_eq_integral_of_invariant {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : G → Ω → Ω} (herg : IsErgodicMeasureAction P τ) {g : Ω → ℝ} (hg : Measurable g)
    (hinv : ∀ x : G, ∀ ω : Ω, g (τ x ω) = g ω) :
    ∀ᵐ ω ∂P, g ω = ∫ ω', g ω' ∂P := by
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_invariant hg hinv
  have hint : ∫ ω', g ω' ∂P = c := by
    rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
  filter_upwards [hc] with ω hω
  rw [hω, hint]

end ErgodicMeasureAction

/-! ### 5. Equivariant random sets and point families -/

section EquivariantRandomSets

variable {G Ω ι : Type*} [AddCommGroup G]

/-- A random subset `S : Ω → Set G` is *shift-equivariant* with respect to `τ` if
`(· - y) '' S ω = S (τ y ω)` for all `ω` and `y`. This convention makes the indicator
`(x, ω) ↦ 1_{S ω}(x)` stationary under `τ` in the sense `f (x + y) ω = f x (τ y ω)`. -/
def IsShiftEquivariantSet (τ : G → Ω → Ω) (S : Ω → Set G) : Prop :=
  ∀ (ω : Ω) (y : G), (fun x ↦ x - y) '' S ω = S (τ y ω)

/-- Characterization of `Dynamics.IsShiftEquivariantSet`. -/
@[simp]
lemma isShiftEquivariantSet_iff {τ : G → Ω → Ω} {S : Ω → Set G} :
    IsShiftEquivariantSet τ S ↔ ∀ (ω : Ω) (y : G), (fun x ↦ x - y) '' S ω = S (τ y ω) :=
  Iff.rfl

/-- Definitional equality unfolding `Dynamics.IsShiftEquivariantSet`. -/
lemma isShiftEquivariantSet_def (τ : G → Ω → Ω) (S : Ω → Set G) :
    IsShiftEquivariantSet τ S = ∀ (ω : Ω) (y : G), (fun x ↦ x - y) '' S ω = S (τ y ω) := by rfl

/-- Membership characterization of `Dynamics.IsShiftEquivariantSet`:
`x ∈ S (τ y ω) ↔ x + y ∈ S ω`. -/
theorem isShiftEquivariantSet_iff_mem {τ : G → Ω → Ω} {S : Ω → Set G} :
    IsShiftEquivariantSet τ S ↔ ∀ (ω : Ω) (y x : G), x ∈ S (τ y ω) ↔ x + y ∈ S ω := by
  constructor
  · intro hS ω y x
    rw [← hS ω y]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [sub_add_cancel] using hz
    · intro hx
      exact ⟨x + y, hx, add_sub_cancel_right x y⟩
  · intro h ω y
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (h ω y (z - y)).mpr (by simpa only [sub_add_cancel] using hz)
    · intro hx
      exact ⟨x + y, (h ω y x).mp hx, add_sub_cancel_right x y⟩

/-- A random subset `S : Ω → Set G` is *translate-equivariant* with respect to `τ` if
`(· + y) '' S ω = S (τ y ω)` for all `ω` and `y`. -/
def IsTranslateEquivariantSet (τ : G → Ω → Ω) (S : Ω → Set G) : Prop :=
  ∀ (ω : Ω) (y : G), (fun x ↦ x + y) '' S ω = S (τ y ω)

/-- Characterization of `Dynamics.IsTranslateEquivariantSet`. -/
@[simp]
lemma isTranslateEquivariantSet_iff {τ : G → Ω → Ω} {S : Ω → Set G} :
    IsTranslateEquivariantSet τ S ↔ ∀ (ω : Ω) (y : G), (fun x ↦ x + y) '' S ω = S (τ y ω) :=
  Iff.rfl

/-- Definitional equality unfolding `Dynamics.IsTranslateEquivariantSet`. -/
lemma isTranslateEquivariantSet_def (τ : G → Ω → Ω) (S : Ω → Set G) :
    IsTranslateEquivariantSet τ S = ∀ (ω : Ω) (y : G), (fun x ↦ x + y) '' S ω = S (τ y ω) := by rfl

/-- Membership characterization of `Dynamics.IsTranslateEquivariantSet`:
`x + y ∈ S (τ y ω) ↔ x ∈ S ω`. -/
theorem isTranslateEquivariantSet_iff_mem {τ : G → Ω → Ω} {S : Ω → Set G} :
    IsTranslateEquivariantSet τ S ↔ ∀ (ω : Ω) (y x : G), x + y ∈ S (τ y ω) ↔ x ∈ S ω := by
  constructor
  · intro hS ω y x
    rw [← hS ω y]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have : z = x := add_right_cancel hzx
      rwa [← this]
    · intro hx
      exact ⟨x, hx, rfl⟩
  · intro h ω y
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (h ω y z).mpr hz
    · intro hx
      exact ⟨x - y, (h ω y (x - y)).mp (by simpa only [sub_add_cancel] using hx),
        sub_add_cancel x y⟩

/-- Translate-equivariance under `τ` is equivalent to shift-equivariance under `y ↦ τ (-y)`. -/
theorem isTranslateEquivariantSet_iff_isShiftEquivariantSet_neg {τ : G → Ω → Ω} {S : Ω → Set G} :
    IsTranslateEquivariantSet τ S ↔ IsShiftEquivariantSet (fun y ↦ τ (-y)) S := by
  constructor
  · intro h ω y
    simpa only [sub_eq_add_neg] using h ω (-y)
  · intro h ω y
    simpa only [sub_neg_eq_add, neg_neg] using h ω (-y)

namespace IsShiftEquivariantSet

variable {τ : G → Ω → Ω} {S : Ω → Set G}

/-- The indicator field `(x, ω) ↦ Set.indicator (S ω) (fun _ ↦ a) x` of a shift-equivariant
random set is stationary with respect to `τ`. -/
theorem indicator_stationary [MeasurableSpace Ω] {E : Type*} [Zero E]
    (P : Measure Ω) (hS : IsShiftEquivariantSet τ S) (a : E) :
    IsStationaryRandomField P τ (fun x ω ↦ (S ω).indicator (fun _ ↦ a) x) := by
  intro x y
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp only
  have hmem : x ∈ S (τ y ω) ↔ x + y ∈ S ω := (isShiftEquivariantSet_iff_mem.mp hS) ω y x
  by_cases hx : x ∈ S (τ y ω)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]

/-- A two-valued piecewise-constant field built from a shift-equivariant random set is
stationary with respect to `τ`. -/
theorem piecewise_const_stationary [MeasurableSpace Ω] {E : Type*}
    [∀ ω, DecidablePred (· ∈ S ω)] (P : Measure Ω) (hS : IsShiftEquivariantSet τ S) (a b : E) :
    IsStationaryRandomField P τ (fun x ω ↦ if x ∈ S ω then a else b) := by
  intro x y
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp only
  have hmem : x ∈ S (τ y ω) ↔ x + y ∈ S ω := (isShiftEquivariantSet_iff_mem.mp hS) ω y x
  by_cases hx : x ∈ S (τ y ω)
  · simp only [hx, hmem.mp hx, ↓reduceIte]
  · simp only [hx, mt hmem.mpr hx, ↓reduceIte]

/-- Taking complements preserves shift-equivariance. -/
theorem compl (hS : IsShiftEquivariantSet τ S) :
    IsShiftEquivariantSet τ (fun ω ↦ (S ω)ᶜ) := by
  rw [isShiftEquivariantSet_iff_mem] at hS ⊢
  intro ω y x
  exact not_congr (hS ω y x)

/-- Taking unions preserves shift-equivariance. -/
theorem union {T : Ω → Set G} (hS : IsShiftEquivariantSet τ S) (hT : IsShiftEquivariantSet τ T) :
    IsShiftEquivariantSet τ (fun ω ↦ S ω ∪ T ω) := by
  rw [isShiftEquivariantSet_iff_mem] at hS hT ⊢
  intro ω y x
  exact or_congr (hS ω y x) (hT ω y x)

/-- Taking intersections preserves shift-equivariance. -/
theorem inter {T : Ω → Set G} (hS : IsShiftEquivariantSet τ S) (hT : IsShiftEquivariantSet τ T) :
    IsShiftEquivariantSet τ (fun ω ↦ S ω ∩ T ω) := by
  rw [isShiftEquivariantSet_iff_mem] at hS hT ⊢
  intro ω y x
  exact and_congr (hS ω y x) (hT ω y x)

/-- Topological closure preserves shift-equivariance in a topological additive group. -/
theorem closure [TopologicalSpace G] [IsTopologicalAddGroup G] (hS : IsShiftEquivariantSet τ S) :
    IsShiftEquivariantSet τ (fun ω ↦ _root_.closure (S ω)) := by
  intro ω y
  have hhomeo : Homeomorph.subRight y '' _root_.closure (S ω) =
      _root_.closure (Homeomorph.subRight y '' S ω) :=
    (Homeomorph.subRight y).image_closure (S ω)
  simpa only [Homeomorph.coe_subRight, hS ω y] using hhomeo

end IsShiftEquivariantSet

namespace IsTranslateEquivariantSet

variable {τ : G → Ω → Ω} {S : Ω → Set G}

/-- The indicator field of a translate-equivariant random set is stationary with respect to
the reversed action `y ↦ τ (-y)`. -/
theorem indicator_stationary_neg [MeasurableSpace Ω] {E : Type*} [Zero E]
    (P : Measure Ω) (hS : IsTranslateEquivariantSet τ S) (a : E) :
    IsStationaryRandomField P (fun y ↦ τ (-y)) (fun x ω ↦ (S ω).indicator (fun _ ↦ a) x) :=
  (isTranslateEquivariantSet_iff_isShiftEquivariantSet_neg.mp hS).indicator_stationary P a

/-- Topological closure preserves translate-equivariance in a topological additive group. -/
theorem closure [TopologicalSpace G] [IsTopologicalAddGroup G]
    (hS : IsTranslateEquivariantSet τ S) :
    IsTranslateEquivariantSet τ (fun ω ↦ _root_.closure (S ω)) := by
  rw [isTranslateEquivariantSet_iff_isShiftEquivariantSet_neg] at hS ⊢
  exact hS.closure

end IsTranslateEquivariantSet

/-- A point family `X : ι → Ω → G` is *shift-equivariant* if translating all points by `-y`
recovers the range of `X · (τ y ω)`. -/
def IsShiftEquivariantPointFamily (τ : G → Ω → Ω) (X : ι → Ω → G) : Prop :=
  ∀ (ω : Ω) (y : G), Set.range (fun i ↦ X i ω - y) = Set.range (fun i ↦ X i (τ y ω))

/-- Characterization of `Dynamics.IsShiftEquivariantPointFamily`. -/
@[simp]
lemma isShiftEquivariantPointFamily_iff {τ : G → Ω → Ω} {X : ι → Ω → G} :
    IsShiftEquivariantPointFamily τ X ↔
      ∀ (ω : Ω) (y : G), Set.range (fun i ↦ X i ω - y) = Set.range (fun i ↦ X i (τ y ω)) :=
  Iff.rfl

/-- Definitional equality unfolding `Dynamics.IsShiftEquivariantPointFamily`. -/
lemma isShiftEquivariantPointFamily_def (τ : G → Ω → Ω) (X : ι → Ω → G) :
    IsShiftEquivariantPointFamily τ X =
      ∀ (ω : Ω) (y : G), Set.range (fun i ↦ X i ω - y) = Set.range (fun i ↦ X i (τ y ω)) := by
  rfl

/-- A point family `X : ι → Ω → G` is *translate-equivariant* if translating all points by `+y`
recovers the range of `X · (τ y ω)`. -/
def IsTranslateEquivariantPointFamily (τ : G → Ω → Ω) (X : ι → Ω → G) : Prop :=
  ∀ (ω : Ω) (y : G), Set.range (fun i ↦ X i ω + y) = Set.range (fun i ↦ X i (τ y ω))

/-- Characterization of `Dynamics.IsTranslateEquivariantPointFamily`. -/
@[simp]
lemma isTranslateEquivariantPointFamily_iff {τ : G → Ω → Ω} {X : ι → Ω → G} :
    IsTranslateEquivariantPointFamily τ X ↔
      ∀ (ω : Ω) (y : G), Set.range (fun i ↦ X i ω + y) = Set.range (fun i ↦ X i (τ y ω)) :=
  Iff.rfl

/-- Definitional equality unfolding `Dynamics.IsTranslateEquivariantPointFamily`. -/
lemma isTranslateEquivariantPointFamily_def (τ : G → Ω → Ω) (X : ι → Ω → G) :
    IsTranslateEquivariantPointFamily τ X =
      ∀ (ω : Ω) (y : G), Set.range (fun i ↦ X i ω + y) = Set.range (fun i ↦ X i (τ y ω)) := by
  rfl

/-- Translate-equivariance of a point family under `τ` is equivalent to shift-equivariance under
`y ↦ τ (-y)`. -/
theorem isTranslateEquivariantPointFamily_iff_isShiftEquivariantPointFamily_neg
    {τ : G → Ω → Ω} {X : ι → Ω → G} :
    IsTranslateEquivariantPointFamily τ X ↔
      IsShiftEquivariantPointFamily (fun y ↦ τ (-y)) X := by
  constructor
  · intro h ω y
    simpa only [sub_eq_add_neg] using h ω (-y)
  · intro h ω y
    simpa only [sub_neg_eq_add, neg_neg] using h ω (-y)

/-- The range of a shift-equivariant point family is a shift-equivariant random set. -/
theorem IsShiftEquivariantPointFamily.range_isShiftEquivariantSet {τ : G → Ω → Ω}
    {X : ι → Ω → G} (hX : IsShiftEquivariantPointFamily τ X) :
    IsShiftEquivariantSet τ (fun ω ↦ Set.range (fun i ↦ X i ω)) := by
  intro ω y
  rw [← Set.range_comp]
  exact hX ω y

/-- The range of a translate-equivariant point family is a translate-equivariant random set. -/
theorem IsTranslateEquivariantPointFamily.range_isTranslateEquivariantSet {τ : G → Ω → Ω}
    {X : ι → Ω → G} (hX : IsTranslateEquivariantPointFamily τ X) :
    IsTranslateEquivariantSet τ (fun ω ↦ Set.range (fun i ↦ X i ω)) := by
  intro ω y
  rw [← Set.range_comp]
  exact hX ω y

/-- The germ-grain union `⋃ i, (X i ω + ·) '' O` of a shift-equivariant point family with a
fixed grain `O` is a shift-equivariant random set. -/
theorem IsShiftEquivariantPointFamily.germGrain_isShiftEquivariantSet {τ : G → Ω → Ω}
    {X : ι → Ω → G} (hX : IsShiftEquivariantPointFamily τ X) (O : Set G) :
    IsShiftEquivariantSet τ (fun ω ↦ ⋃ i : ι, (fun z ↦ X i ω + z) '' O) := by
  rw [isShiftEquivariantSet_iff_mem]
  intro ω y x
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨j, o, ho, hj⟩
    have hmem : X j (τ y ω) ∈ Set.range (fun i ↦ X i ω - y) := by
      rw [hX ω y]
      exact ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    dsimp only at hi
    refine ⟨i, o, ho, ?_⟩
    rw [← hj, ← hi]
    abel
  · rintro ⟨i, o, ho, hi⟩
    have hmem : X i ω - y ∈ Set.range (fun j ↦ X j (τ y ω)) := by
      rw [← hX ω y]
      exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    dsimp only at hj
    refine ⟨j, o, ho, ?_⟩
    rw [hj, sub_add_eq_add_sub, hi, add_sub_cancel_right]

/-- The germ-grain union `⋃ i, (X i ω + ·) '' O` of a translate-equivariant point family with a
fixed grain `O` is a translate-equivariant random set. -/
theorem IsTranslateEquivariantPointFamily.germGrain_isTranslateEquivariantSet {τ : G → Ω → Ω}
    {X : ι → Ω → G} (hX : IsTranslateEquivariantPointFamily τ X) (O : Set G) :
    IsTranslateEquivariantSet τ (fun ω ↦ ⋃ i : ι, (fun z ↦ X i ω + z) '' O) := by
  rw [isTranslateEquivariantSet_iff_isShiftEquivariantSet_neg]
  exact (isTranslateEquivariantPointFamily_iff_isShiftEquivariantPointFamily_neg.mp hX
    ).germGrain_isShiftEquivariantSet O

end EquivariantRandomSets

/-! ### 6. Non-degenerate positive and negative witnesses -/

section Witnesses

private local instance instMeasurableSpaceZModTwo : MeasurableSpace (ZMod 2) := ⊤

private local instance instDiscreteMeasurableSpaceZModTwo :
    DiscreteMeasurableSpace (ZMod 2) := ⟨fun _ ↦ trivial⟩

private noncomputable def zmodTwoUniform : Measure (ZMod 2) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma zmodTwoUniform_isProbability : IsProbabilityMeasure zmodTwoUniform := by
  constructor
  simp only [zmodTwoUniform, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ZMod.card]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def zmodTwoShift (n : ℤ) (ω : ZMod 2) : ZMod 2 := ω + (n : ZMod 2)

private lemma zmodTwoShift_isMeasurePreserving :
    PaperLib.MeasureTheory.IsMeasurePreservingAddAction zmodTwoShift zmodTwoUniform := by
  refine ⟨fun ω ↦ ?_, fun x y ω ↦ ?_, measurable_of_countable _, ?_⟩
  · simp only [zmodTwoShift, Int.cast_zero, add_zero]
  · simp only [zmodTwoShift, Int.cast_add]
    abel
  · intro n
    refine ⟨measurable_of_countable _, ?_⟩
    have hbij : Function.Bijective (zmodTwoShift n) := by
      refine ⟨fun a b hab ↦ add_right_cancel hab, fun b ↦ ⟨b - (n : ZMod 2), ?_⟩⟩
      simp only [zmodTwoShift, sub_add_cancel]
    have hcount : Measure.map (zmodTwoShift n) Measure.count = Measure.count := by
      ext s hs
      rw [Measure.map_apply (measurable_of_countable _) hs, Measure.count_apply hs,
        Measure.count_apply (measurable_of_countable _ hs)]
      let e := Equiv.ofBijective (zmodTwoShift n) hbij
      change ((e ⁻¹' s).encard : ℝ≥0∞) = (s.encard : ℝ≥0∞)
      rw [← e.image_symm_eq_preimage, e.symm.injective.encard_image]
    ext s hs
    rw [zmodTwoUniform, Measure.map_apply (measurable_of_countable _) hs, smul_apply, smul_apply,
      ← Measure.map_apply (measurable_of_countable _) hs, hcount]

private lemma zmodTwoShift_isErgodic :
    IsErgodicMeasureAction zmodTwoUniform zmodTwoShift := by
  intro A _ hinv
  by_cases h0 : (0 : ZMod 2) ∈ A
  · right
    have h1 : (1 : ZMod 2) ∈ A := by
      have h := hinv 1
      have hmem : (0 : ZMod 2) ∈ zmodTwoShift 1 ⁻¹' A := by rwa [h]
      simpa only [mem_preimage, zmodTwoShift, Int.cast_one, zero_add] using hmem
    have huniv : A = Set.univ := by
      ext x
      fin_cases x
      · exact ⟨fun _ ↦ trivial, fun _ ↦ h0⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ h1⟩
    rw [huniv]
    exact zmodTwoUniform_isProbability.measure_univ
  · left
    have h1 : (1 : ZMod 2) ∉ A := by
      intro h1
      have h := hinv 1
      have hmem : (0 : ZMod 2) ∈ zmodTwoShift 1 ⁻¹' A := by
        simpa only [mem_preimage, zmodTwoShift, Int.cast_one, zero_add] using h1
      rw [h] at hmem
      exact h0 hmem
    have hempty : A = ∅ := by
      ext x
      fin_cases x
      · exact ⟨fun hx ↦ (h0 hx).elim, False.elim⟩
      · exact ⟨fun hx ↦ (h1 hx).elim, False.elim⟩
    rw [hempty, measure_empty]

/-- Positive non-degenerate witness: there exists a nontrivial probability space with an ergodic
measure-preserving `ℤ`-action supporting a non-constant stationary random field and a nontrivial
shift-equivariant random set. -/
theorem exists_nontrivial_ergodic_stationary_randomField :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : Nontrivial Ω) (τ : ℤ → Ω → Ω) (f : ℤ → Ω → ℝ) (S : Ω → Set ℤ),
      PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P ∧
        IsErgodicMeasureAction P τ ∧
        IsStationaryRandomField P τ f ∧
        IsShiftEquivariantSet τ S ∧
        (∃ x ω₁ ω₂, f x ω₁ ≠ f x ω₂) ∧
        (∃ ω, (S ω).Nonempty ∧ (S ω)ᶜ.Nonempty) := by
  let S : ZMod 2 → Set ℤ := fun ω ↦ {n : ℤ | ω + (n : ZMod 2) = 0}
  have hS : IsShiftEquivariantSet zmodTwoShift S := by
    rw [isShiftEquivariantSet_iff_mem]
    intro ω y x
    simp only [S, zmodTwoShift, mem_ofPred_eq, Int.cast_add]
    have hcomm : ω + (y : ZMod 2) + (x : ZMod 2) = ω + ((x : ZMod 2) + (y : ZMod 2)) := by abel
    rw [hcomm]
  refine ⟨ZMod 2, instMeasurableSpaceZModTwo, zmodTwoUniform, zmodTwoUniform_isProbability,
    inferInstance, zmodTwoShift, fun x ω ↦ (S ω).indicator (fun _ ↦ (1 : ℝ)) x, S,
    zmodTwoShift_isMeasurePreserving, zmodTwoShift_isErgodic,
    hS.indicator_stationary zmodTwoUniform (1 : ℝ), hS, ?_, ?_⟩
  · refine ⟨0, 0, 1, ?_⟩
    dsimp only
    have h0 : (0 : ℤ) ∈ S 0 := by simp [S]
    have h1 : (0 : ℤ) ∉ S 1 := by simp [S]
    rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1]
    norm_num
  · refine ⟨0, ⟨0, by simp [S]⟩, ⟨1, by simp [S]⟩⟩

/-- Negative witness: there exists a nontrivial probability space with a measure-preserving
`ℤ`-action that is not ergodic. -/
theorem exists_nontrivial_measurePreserving_not_ergodic :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : Nontrivial Ω) (τ : ℤ → Ω → Ω),
      PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P ∧ ¬ IsErgodicMeasureAction P τ := by
  let τ₀ : ℤ → ZMod 2 → ZMod 2 := fun _ ω ↦ ω
  have hmp : PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ₀ zmodTwoUniform :=
    ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, measurable_snd, fun _ ↦ MeasurePreserving.id _⟩
  refine ⟨ZMod 2, instMeasurableSpaceZModTwo, zmodTwoUniform, zmodTwoUniform_isProbability,
    inferInstance, τ₀, hmp, ?_⟩
  intro herg
  have h01 := herg ({0} : Set (ZMod 2)) trivial (fun _ ↦ rfl)
  have hhalf : zmodTwoUniform ({0} : Set (ZMod 2)) = (2 : ℝ≥0∞)⁻¹ := by
    simp only [zmodTwoUniform, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  rw [hhalf] at h01
  rcases h01 with h0 | h1
  · exact ENNReal.inv_ne_zero.mpr (by norm_num) h0
  · have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 2 * 1 := congrArg ((2 : ℝ≥0∞) * ·) h1
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one] at h2
    exact (by norm_num : (1 : ℝ≥0∞) ≠ 2) h2

/-- Negative witness: there exists a nontrivial ergodic measure-preserving `ℤ`-action together
with a random field that fails to be stationary. -/
theorem exists_nontrivial_not_isStationaryRandomField :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : Nontrivial Ω) (τ : ℤ → Ω → Ω) (f : ℤ → Ω → ℝ),
      PaperLib.MeasureTheory.IsMeasurePreservingAddAction τ P ∧
        IsErgodicMeasureAction P τ ∧
        ¬ IsStationaryRandomField P τ f := by
  let fBad : ℤ → ZMod 2 → ℝ := fun n _ ↦ (n : ℝ)
  refine ⟨ZMod 2, instMeasurableSpaceZModTwo, zmodTwoUniform, zmodTwoUniform_isProbability,
    inferInstance, zmodTwoShift, fBad,
    zmodTwoShift_isMeasurePreserving, zmodTwoShift_isErgodic, ?_⟩
  intro hstat
  have hae := hstat 0 1
  have hzero : zmodTwoUniform Set.univ = 0 := by
    have hsub : Set.univ ⊆ {ω : ZMod 2 | ¬ (fBad (0 + 1) ω = fBad 0 (zmodTwoShift 1 ω))} := by
      intro ω _
      simp [fBad]
    exact measure_mono_null hsub (ae_iff.mp hae)
  rw [zmodTwoUniform_isProbability.measure_univ] at hzero
  exact one_ne_zero hzero

end Witnesses

end Dynamics
