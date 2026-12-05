module

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Generalized V-Information and Optional Ignorance

This module develops the measure-theoretic foundations of decoder families with optional ignorance,
generalized $\mathcal{V}$-utility, and generalized $\mathcal{V}$-information on arbitrary
measurable spaces.

## Main declarations

* Optional ignorance: `PaperLib.InformationTheory.HasOptionalIgnorance`,
  `PaperLib.InformationTheory.HasCondOptionalIgnorance`,
  `PaperLib.InformationTheory.HasStrongCondOptionalIgnorance`,
  `PaperLib.InformationTheory.hasOptionalIgnorance_univ`,
  `PaperLib.InformationTheory.hasOptionalIgnorance_union`,
  `PaperLib.InformationTheory.hasOptionalIgnorance_measurable`,
  `PaperLib.InformationTheory.hasCondOptionalIgnorance_univ`,
  `PaperLib.InformationTheory.hasCondOptionalIgnorance_union`,
  `PaperLib.InformationTheory.hasCondOptionalIgnorance_measurable`,
  `PaperLib.InformationTheory.hasCondOptionalIgnorance_unit_iff`,
  `PaperLib.InformationTheory.hasStrongCondOptionalIgnorance_measurable`,
  `PaperLib.InformationTheory.exists_hasOptionalIgnorance_bool`,
  `PaperLib.InformationTheory.exists_not_hasOptionalIgnorance_bool`.
* Generalized $\mathcal{V}$-utilities and $\mathcal{V}$-information:
  `PaperLib.InformationTheory.decoderUtilityBase`, `PaperLib.InformationTheory.decoderUtility`,
  `PaperLib.InformationTheory.genVUtilityBase`, `PaperLib.InformationTheory.genVUtility`,
  `PaperLib.InformationTheory.genVInfo`, `PaperLib.InformationTheory.genVInfoRV`,
  `PaperLib.InformationTheory.condDecoderUtilityBase`,
  `PaperLib.InformationTheory.condDecoderUtility`,
  `PaperLib.InformationTheory.condGenVUtilityBase`, `PaperLib.InformationTheory.condGenVUtility`,
  `PaperLib.InformationTheory.condGenVInfo`, `PaperLib.InformationTheory.condGenVInfoRV`.
* Boundedness, monotonicity, nonnegativity, affine equivariance, and `Unit` reduction:
  `PaperLib.InformationTheory.bddAbove_decoderUtility_of_le`,
  `PaperLib.InformationTheory.bddAbove_decoderUtilityBase_of_le`,
  `PaperLib.InformationTheory.bddAbove_condDecoderUtility_of_le`,
  `PaperLib.InformationTheory.bddAbove_condDecoderUtilityBase_of_le`,
  `PaperLib.InformationTheory.genVUtility_mem_Icc`, `PaperLib.InformationTheory.genVInfo_mem_Icc`,
  `PaperLib.InformationTheory.condGenVUtility_mem_Icc`,
  `PaperLib.InformationTheory.condGenVInfo_mem_Icc`,
  `PaperLib.InformationTheory.genVUtility_mono`, `PaperLib.InformationTheory.genVUtilityBase_mono`,
  `PaperLib.InformationTheory.condGenVUtility_mono`,
  `PaperLib.InformationTheory.condGenVUtilityBase_mono`,
  `PaperLib.InformationTheory.genVInfo_nonneg`, `PaperLib.InformationTheory.condGenVInfo_nonneg`,
  `PaperLib.InformationTheory.genVInfo_const_mul`, `PaperLib.InformationTheory.genVInfo_add_const`,
  `PaperLib.InformationTheory.condGenVInfo_const_mul`,
  `PaperLib.InformationTheory.condGenVInfo_add_const`,
  `PaperLib.InformationTheory.condGenVInfo_unit_eq_genVInfo`.
* Independence vanishing and binary classification total-variation identity:
  `PaperLib.InformationTheory.genVInfo_eq_zero_of_prod`,
  `PaperLib.InformationTheory.genVInfoRV_eq_zero_of_indepFun`,
  `PaperLib.InformationTheory.condGenVInfo_eq_zero_of_prod`,
  `PaperLib.InformationTheory.condGenVInfoRV_eq_zero_of_indepFun_prod`,
  `PaperLib.InformationTheory.condGenVInfo_eq_zero_of_condIndep_fintype`,
  `PaperLib.InformationTheory.accuracyUtility`, `PaperLib.InformationTheory.binaryJointMeasure`,
  `PaperLib.InformationTheory.isProbabilityMeasure_binaryJointMeasure`,
  `PaperLib.InformationTheory.binaryAccuracy_genVUtilityBase_eq_half`,
  `PaperLib.InformationTheory.binaryAccuracy_genVUtility_eq_half_add_half_probTvDist`,
  `PaperLib.InformationTheory.binaryAccuracy_genVInfo_eq_half_probTvDist`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal BigOperators

namespace PaperLib.InformationTheory

/-! ### Decoder families and optional ignorance -/

section OptionalIgnorance

/-- An unconditional decoder family `V : Set (Option Z → C)` satisfies **optional ignorance** if
every constant response in `Set.range d` (`d ∈ V`) is realized by a signal-ignoring `d' ∈ V`. -/
@[expose] def HasOptionalIgnorance {Z C : Type*} (V : Set (Option Z → C)) : Prop :=
  ∀ d ∈ V, ∀ c ∈ Set.range d, ∃ d' ∈ V, ∀ z : Z, d' (some z) = c ∧ d' none = c

/-- Definitional unfolding of `HasOptionalIgnorance`. -/
theorem hasOptionalIgnorance_def {Z C : Type*} (V : Set (Option Z → C)) :
    HasOptionalIgnorance V =
      (∀ d ∈ V, ∀ c ∈ Set.range d, ∃ d' ∈ V, ∀ z : Z, d' (some z) = c ∧ d' none = c) := rfl

/-- Characterization of `HasOptionalIgnorance V`. -/
@[grind =]
theorem hasOptionalIgnorance_iff {Z C : Type*} {V : Set (Option Z → C)} :
    HasOptionalIgnorance V ↔
      ∀ d ∈ V, ∀ c ∈ Set.range d, ∃ d' ∈ V, ∀ z : Z, d' (some z) = c ∧ d' none = c := Iff.rfl

/-- The unrestricted unconditional decoder family `Set.univ` satisfies optional ignorance. -/
theorem hasOptionalIgnorance_univ (Z C : Type*) :
    HasOptionalIgnorance (Set.univ : Set (Option Z → C)) :=
  fun _ _ c _ ↦ ⟨fun _ ↦ c, Set.mem_univ _, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Optional ignorance is preserved under unions of unconditional decoder families. -/
theorem hasOptionalIgnorance_union {Z C : Type*} {V W : Set (Option Z → C)}
    (hV : HasOptionalIgnorance V) (hW : HasOptionalIgnorance W) : HasOptionalIgnorance (V ∪ W) := by
  rintro d (hd | hd) c hc
  · exact let ⟨d', hd', h⟩ := hV d hd c hc; ⟨d', Or.inl hd', h⟩
  · exact let ⟨d', hd', h⟩ := hW d hd c hc; ⟨d', Or.inr hd', h⟩

/-- The family of all measurable unconditional decoders satisfies optional ignorance. -/
theorem hasOptionalIgnorance_measurable (Z C : Type*) [MeasurableSpace Z] [MeasurableSpace C] :
    HasOptionalIgnorance {d : Option Z → C | Measurable d} :=
  fun _ _ c _ ↦ ⟨fun _ ↦ c, measurable_const, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Non-vacuity witness: a nonempty unconditional decoder family on `Bool` with optional
ignorance. -/
theorem exists_hasOptionalIgnorance_bool :
    ∃ V : Set (Option Bool → Bool), V.Nonempty ∧ HasOptionalIgnorance V :=
  ⟨{d : Option Bool → Bool | Measurable d}, ⟨fun _ ↦ false, measurable_const⟩,
    hasOptionalIgnorance_measurable Bool Bool⟩

/-- Separation witness: a nonempty unconditional decoder family on `Bool` without optional
ignorance. -/
theorem exists_not_hasOptionalIgnorance_bool :
    ∃ V : Set (Option Bool → Bool), V.Nonempty ∧ ¬ HasOptionalIgnorance V := by
  let d₀ : Option Bool → Bool := fun w ↦ match w with | some b => b | none => false
  refine ⟨{d₀}, ⟨d₀, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨d', rfl, hprop⟩ := h d₀ rfl true ⟨some true, rfl⟩
  exact Bool.false_ne_true (hprop false).2

/-- A conditional decoder family `V : Set (X × Option Z → C)` satisfies **conditional optional
ignorance** if for every `d ∈ V` and `w : Option Z`, some `d' ∈ V` matches `d (x, w)` on both
`(x, some z)` and `(x, none)` for all `x` and `z`. -/
@[expose] def HasCondOptionalIgnorance {X Z C : Type*} (V : Set (X × Option Z → C)) : Prop :=
  ∀ d ∈ V, ∀ w : Option Z, ∃ d' ∈ V, ∀ x : X, ∀ z : Z,
    d' (x, some z) = d (x, w) ∧ d' (x, none) = d (x, w)

/-- Definitional unfolding of `HasCondOptionalIgnorance`. -/
theorem hasCondOptionalIgnorance_def {X Z C : Type*} (V : Set (X × Option Z → C)) :
    HasCondOptionalIgnorance V =
      (∀ d ∈ V, ∀ w : Option Z, ∃ d' ∈ V, ∀ x : X, ∀ z : Z,
        d' (x, some z) = d (x, w) ∧ d' (x, none) = d (x, w)) := rfl

/-- Characterization of `HasCondOptionalIgnorance V`. -/
@[grind =]
theorem hasCondOptionalIgnorance_iff {X Z C : Type*} {V : Set (X × Option Z → C)} :
    HasCondOptionalIgnorance V ↔
      ∀ d ∈ V, ∀ w : Option Z, ∃ d' ∈ V, ∀ x : X, ∀ z : Z,
        d' (x, some z) = d (x, w) ∧ d' (x, none) = d (x, w) := Iff.rfl

/-- The unrestricted conditional decoder family `Set.univ` satisfies conditional optional
ignorance. -/
theorem hasCondOptionalIgnorance_univ (X Z C : Type*) :
    HasCondOptionalIgnorance (Set.univ : Set (X × Option Z → C)) :=
  fun d _ w ↦ ⟨fun p ↦ d (p.1, w), Set.mem_univ _, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Conditional optional ignorance is preserved under unions of conditional decoder families. -/
theorem hasCondOptionalIgnorance_union {X Z C : Type*} {V W : Set (X × Option Z → C)}
    (hV : HasCondOptionalIgnorance V) (hW : HasCondOptionalIgnorance W) :
    HasCondOptionalIgnorance (V ∪ W) := by
  rintro d (hd | hd) w
  · exact let ⟨d', hd', h⟩ := hV d hd w; ⟨d', Or.inl hd', h⟩
  · exact let ⟨d', hd', h⟩ := hW d hd w; ⟨d', Or.inr hd', h⟩

/-- The family of all measurable conditional decoders satisfies conditional optional ignorance. -/
theorem hasCondOptionalIgnorance_measurable (X Z C : Type*)
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace C] :
    HasCondOptionalIgnorance {d : X × Option Z → C | Measurable d} :=
  fun d hd w ↦ ⟨fun p ↦ d (p.1, w), hd.comp (measurable_fst.prodMk measurable_const),
    fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- When the side context is `Unit`, conditional optional ignorance is equivalent to unconditional
optional ignorance of the induced family on `Option Z → C`. -/
theorem hasCondOptionalIgnorance_unit_iff {Z C : Type*} (V : Set (Unit × Option Z → C)) :
    HasCondOptionalIgnorance V ↔
      HasOptionalIgnorance
        ((fun d : Unit × Option Z → C ↦ fun w : Option Z ↦ d ((), w)) '' V) := by
  refine ⟨?_, ?_⟩
  · rintro h _ ⟨d, hd, rfl⟩ _ ⟨w, rfl⟩
    obtain ⟨d', hd', hprop⟩ := h d hd w
    exact ⟨fun v ↦ d' ((), v), ⟨d', hd', rfl⟩, fun z ↦ hprop () z⟩
  · intro h d hd w
    obtain ⟨_, ⟨d', hd', rfl⟩, hprop⟩ :=
      h (fun v ↦ d ((), v)) ⟨d, hd, rfl⟩ (d ((), w)) ⟨w, rfl⟩
    exact ⟨d', hd', fun ⟨⟩ z ↦ hprop z⟩

/-- A conditional decoder family `V : Set (X × Option Z → C)` satisfies **strong conditional
optional ignorance** if for every `d ∈ V` and measurable selector `g : X → Z`, some `d' ∈ V`
matches `d (x, some (g x))` regardless of whether `Z` is observed or absent. -/
@[expose] def HasStrongCondOptionalIgnorance {X Z C : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (V : Set (X × Option Z → C)) : Prop :=
  ∀ d ∈ V, ∀ g : X → Z, Measurable g →
    ∃ d' ∈ V, ∀ x : X, ∀ z : Z,
      d' (x, some z) = d (x, some (g x)) ∧ d' (x, none) = d (x, some (g x))

/-- Definitional unfolding of `HasStrongCondOptionalIgnorance`. -/
theorem hasStrongCondOptionalIgnorance_def {X Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] (V : Set (X × Option Z → C)) :
    HasStrongCondOptionalIgnorance V =
      (∀ d ∈ V, ∀ g : X → Z, Measurable g →
        ∃ d' ∈ V, ∀ x : X, ∀ z : Z,
          d' (x, some z) = d (x, some (g x)) ∧ d' (x, none) = d (x, some (g x))) := rfl

/-- Characterization of `HasStrongCondOptionalIgnorance V`. -/
@[grind =]
theorem hasStrongCondOptionalIgnorance_iff {X Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] {V : Set (X × Option Z → C)} :
    HasStrongCondOptionalIgnorance V ↔
      ∀ d ∈ V, ∀ g : X → Z, Measurable g →
        ∃ d' ∈ V, ∀ x : X, ∀ z : Z,
          d' (x, some z) = d (x, some (g x)) ∧ d' (x, none) = d (x, some (g x)) := Iff.rfl

/-- All measurable conditional decoders satisfy strong conditional optional ignorance. -/
theorem hasStrongCondOptionalIgnorance_measurable (X Z C : Type*)
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace C] :
    HasStrongCondOptionalIgnorance {d : X × Option Z → C | Measurable d} :=
  fun d hd g hg ↦ ⟨fun p ↦ d (p.1, some (g p.1)), hd.comp (measurable_fst.prodMk
    (Option.measurable_some.comp (hg.comp measurable_fst))), fun _ _ ↦ ⟨rfl, rfl⟩⟩

end OptionalIgnorance

/-! ### Generalized V-utility and generalized V-information -/

section Definitions

variable {X Y Z C Ω : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace Ω]

/-- Expected utility of an unconditional decoder `d : Option Z → C` without access to `Z`. -/
noncomputable def decoderUtilityBase (u : Y × C → ℝ) (μ : Measure (Y × Z)) (d : Option Z → C) :
    ℝ := ∫ p : Y × Z, u (p.1, d none) ∂μ

/-- Definitional unfolding of `decoderUtilityBase`. -/
theorem decoderUtilityBase_def (u : Y × C → ℝ) (μ : Measure (Y × Z)) (d : Option Z → C) :
    decoderUtilityBase u μ d = ∫ p : Y × Z, u (p.1, d none) ∂μ := by rfl

/-- Expected utility of an unconditional decoder `d : Option Z → C` with access to `Z`. -/
noncomputable def decoderUtility (u : Y × C → ℝ) (μ : Measure (Y × Z)) (d : Option Z → C) : ℝ :=
  ∫ p : Y × Z, u (p.1, d (some p.2)) ∂μ

/-- Definitional unfolding of `decoderUtility`. -/
theorem decoderUtility_def (u : Y × C → ℝ) (μ : Measure (Y × Z)) (d : Option Z → C) :
    decoderUtility u μ d = ∫ p : Y × Z, u (p.1, d (some p.2)) ∂μ := by rfl

/-- Baseline generalized $\mathcal{V}$-utility $U^u_{\mathcal{V}}(Y \mid \varnothing)$. -/
noncomputable def genVUtilityBase (u : Y × C → ℝ) (μ : Measure (Y × Z)) (V : Set (Option Z → C)) :
    ℝ := sSup (decoderUtilityBase u μ '' V)

/-- Definitional unfolding of `genVUtilityBase`. -/
theorem genVUtilityBase_def (u : Y × C → ℝ) (μ : Measure (Y × Z)) (V : Set (Option Z → C)) :
    genVUtilityBase u μ V = sSup (decoderUtilityBase u μ '' V) := by rfl

/-- Informed generalized $\mathcal{V}$-utility $U^u_{\mathcal{V}}(Y \mid Z)$. -/
noncomputable def genVUtility (u : Y × C → ℝ) (μ : Measure (Y × Z)) (V : Set (Option Z → C)) : ℝ :=
  sSup (decoderUtility u μ '' V)

/-- Definitional unfolding of `genVUtility`. -/
theorem genVUtility_def (u : Y × C → ℝ) (μ : Measure (Y × Z)) (V : Set (Option Z → C)) :
    genVUtility u μ V = sSup (decoderUtility u μ '' V) := by rfl

/-- Generalized $\mathcal{V}$-information $I^u_{\mathcal{V}}(Z \to Y) =
U^u_{\mathcal{V}}(Y \mid Z) - U^u_{\mathcal{V}}(Y \mid \varnothing)$. -/
noncomputable def genVInfo (u : Y × C → ℝ) (μ : Measure (Y × Z)) (V : Set (Option Z → C)) : ℝ :=
  genVUtility u μ V - genVUtilityBase u μ V

/-- Definitional unfolding of `genVInfo`. -/
theorem genVInfo_def (u : Y × C → ℝ) (μ : Measure (Y × Z)) (V : Set (Option Z → C)) :
    genVInfo u μ V = genVUtility u μ V - genVUtilityBase u μ V := by rfl

/-- Generalized $\mathcal{V}$-information $I^u_{\mathcal{V}}(Z \to Y)$ for random variables
`Yrv : Ω → Y` and `Zrv : Ω → Z` under `P : Measure Ω`. -/
noncomputable def genVInfoRV (u : Y × C → ℝ) (Yrv : Ω → Y) (Zrv : Ω → Z) (P : Measure Ω)
    (V : Set (Option Z → C)) : ℝ := genVInfo u (P.map fun ω ↦ (Yrv ω, Zrv ω)) V

/-- Definitional unfolding of `genVInfoRV`. -/
theorem genVInfoRV_def (u : Y × C → ℝ) (Yrv : Ω → Y) (Zrv : Ω → Z) (P : Measure Ω)
    (V : Set (Option Z → C)) :
    genVInfoRV u Yrv Zrv P V = genVInfo u (P.map fun ω ↦ (Yrv ω, Zrv ω)) V := by rfl

/-- Expected utility of a conditional decoder `d : X × Option Z → C` given only `X`. -/
noncomputable def condDecoderUtilityBase (u : Y × C → ℝ) (μ : Measure (X × (Y × Z)))
    (d : X × Option Z → C) : ℝ := ∫ p : X × (Y × Z), u (p.2.1, d (p.1, none)) ∂μ

/-- Definitional unfolding of `condDecoderUtilityBase`. -/
theorem condDecoderUtilityBase_def (u : Y × C → ℝ) (μ : Measure (X × (Y × Z)))
    (d : X × Option Z → C) :
    condDecoderUtilityBase u μ d = ∫ p : X × (Y × Z), u (p.2.1, d (p.1, none)) ∂μ := by rfl

/-- Expected utility of a conditional decoder `d : X × Option Z → C` given both `X` and `Z`. -/
noncomputable def condDecoderUtility (u : Y × C → ℝ) (μ : Measure (X × (Y × Z)))
    (d : X × Option Z → C) : ℝ := ∫ p : X × (Y × Z), u (p.2.1, d (p.1, some p.2.2)) ∂μ

/-- Definitional unfolding of `condDecoderUtility`. -/
theorem condDecoderUtility_def (u : Y × C → ℝ) (μ : Measure (X × (Y × Z)))
    (d : X × Option Z → C) :
    condDecoderUtility u μ d = ∫ p : X × (Y × Z), u (p.2.1, d (p.1, some p.2.2)) ∂μ := by rfl

/-- Conditional baseline generalized $\mathcal{V}$-utility $U^u_{\mathcal{V}}(Y \mid X)$. -/
noncomputable def condGenVUtilityBase (u : Y × C → ℝ) (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → C)) : ℝ := sSup (condDecoderUtilityBase u μ '' V)

/-- Definitional unfolding of `condGenVUtilityBase`. -/
theorem condGenVUtilityBase_def (u : Y × C → ℝ) (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → C)) :
    condGenVUtilityBase u μ V = sSup (condDecoderUtilityBase u μ '' V) := by rfl

/-- Conditional informed generalized $\mathcal{V}$-utility $U^u_{\mathcal{V}}(Y \mid X, Z)$. -/
noncomputable def condGenVUtility (u : Y × C → ℝ) (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → C)) : ℝ := sSup (condDecoderUtility u μ '' V)

/-- Definitional unfolding of `condGenVUtility`. -/
theorem condGenVUtility_def (u : Y × C → ℝ) (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → C)) :
    condGenVUtility u μ V = sSup (condDecoderUtility u μ '' V) := by rfl

/-- Conditional generalized $\mathcal{V}$-information $I^u_{\mathcal{V}}(Z \to Y \mid X) =
U^u_{\mathcal{V}}(Y \mid X, Z) - U^u_{\mathcal{V}}(Y \mid X)$. -/
noncomputable def condGenVInfo (u : Y × C → ℝ) (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → C)) : ℝ := condGenVUtility u μ V - condGenVUtilityBase u μ V

/-- Definitional unfolding of `condGenVInfo`. -/
theorem condGenVInfo_def (u : Y × C → ℝ) (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → C)) :
    condGenVInfo u μ V = condGenVUtility u μ V - condGenVUtilityBase u μ V := by rfl

/-- Conditional generalized $\mathcal{V}$-information $I^u_{\mathcal{V}}(Z \to Y \mid X)$ for
random variables `Xrv : Ω → X`, `Yrv : Ω → Y`, and `Zrv : Ω → Z` under `P : Measure Ω`. -/
noncomputable def condGenVInfoRV (u : Y × C → ℝ) (Xrv : Ω → X) (Yrv : Ω → Y) (Zrv : Ω → Z)
    (P : Measure Ω) (V : Set (X × Option Z → C)) : ℝ :=
  condGenVInfo u (P.map fun ω ↦ (Xrv ω, Yrv ω, Zrv ω)) V

/-- Definitional unfolding of `condGenVInfoRV`. -/
theorem condGenVInfoRV_def (u : Y × C → ℝ) (Xrv : Ω → X) (Yrv : Ω → Y) (Zrv : Ω → Z)
    (P : Measure Ω) (V : Set (X × Option Z → C)) :
    condGenVInfoRV u Xrv Yrv Zrv P V =
      condGenVInfo u (P.map fun ω ↦ (Xrv ω, Yrv ω, Zrv ω)) V := by rfl

end Definitions

/-! ### Boundedness, monotonicity, nonnegativity, and affine equivariance -/

section StructuralProperties

private lemma integral_le_max_zero_mul_univ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℝ) {b : ℝ} (hf : ∀ x, f x ≤ b) :
    ∫ x, f x ∂μ ≤ max b 0 * μ.real Set.univ := by
  by_cases hint : Integrable f μ
  · exact (integral_mono hint (integrable_const (max b 0)) fun x ↦ (hf x).trans
      (le_max_left b 0)).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm])
  · rw [integral_undef hint]; exact mul_nonneg (le_max_right b 0) measureReal_nonneg

private lemma sSup_image_mem_Icc_of_forall {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (F : β → ℝ) (g : β → α → ℝ)
    (hF : ∀ d, F d = ∫ x, g d x ∂μ) {a b : ℝ} {V : Set β} (hV : V.Nonempty)
    (hint : ∀ d ∈ V, Integrable (g d) μ) (hgb : ∀ d ∈ V, ∀ x, g d x ∈ Set.Icc a b) :
    sSup (F '' V) ∈ Set.Icc a b := by
  have hint_Icc : ∀ d ∈ V, F d ∈ Set.Icc a b := fun d hd ↦ (hF d).symm ▸
    ⟨(by rw [integral_const, probReal_univ, one_smul] : a = ∫ _, a ∂μ) ▸
      integral_mono (integrable_const a) (hint d hd) fun x ↦ (hgb d hd x).1,
      (integral_mono (hint d hd) (integrable_const b) fun x ↦ (hgb d hd x).2).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])⟩
  obtain ⟨d₀, hd₀⟩ := hV
  exact ⟨(hint_Icc d₀ hd₀).1.trans (le_csSup ⟨b, fun _ ⟨d, hd, hx⟩ ↦ hx ▸ (hint_Icc d hd).2⟩
    ⟨d₀, hd₀, rfl⟩), csSup_le (Set.Nonempty.image F ⟨d₀, hd₀⟩) fun _ ⟨d, hd, hx⟩ ↦
      hx ▸ (hint_Icc d hd).2⟩

private lemma sub_mem_Icc_of_mem_Icc {x y a b : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    x - y ∈ Set.Icc (-(b - a)) (b - a) := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma sSup_image_const_mul {α : Type*} (f : α → ℝ) (V : Set α) {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun d ↦ c * f d) '' V) = c * sSup (f '' V) := by
  rcases V.eq_empty_or_nonempty with rfl | hV; · simp
  rcases hc.eq_or_lt with rfl | hcpos
  · have himg : (fun d ↦ (0 : ℝ) * f d) '' V = {0} := by
      ext x; simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ let ⟨d, hd⟩ := hV; ⟨d, hd, hx.symm⟩⟩
    rw [himg, csSup_singleton, zero_mul]
  · by_cases hbdd : BddAbove (f '' V)
    · have hbdd' : BddAbove ((fun d ↦ c * f d) '' V) := let ⟨M, hM⟩ := hbdd
        ⟨c * M, fun _ ⟨d, hd, hx⟩ ↦ hx ▸ mul_le_mul_of_nonneg_left (hM ⟨d, hd, rfl⟩) hcpos.le⟩
      refine le_antisymm (csSup_le (hV.image _) fun _ ⟨d, hd, hx⟩ ↦
        hx ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨d, hd, rfl⟩) hcpos.le) ?_
      rw [← le_div_iff₀' hcpos]; exact csSup_le (hV.image _) fun _ ⟨d, hd, hx⟩ ↦
        (le_div_iff₀' hcpos).2 (hx ▸ le_csSup hbdd' ⟨d, hd, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove (fun ⟨M, hM⟩ ↦
        hbdd ⟨M / c, fun _ ⟨d, hd, hx⟩ ↦ (le_div_iff₀' hcpos).2 (hx ▸ hM ⟨d, hd, rfl⟩)⟩), mul_zero]

private lemma sSup_image_add_const {α : Type*} (f : α → ℝ) {V : Set α} (hV : V.Nonempty)
    (hbdd : BddAbove (f '' V)) (β : ℝ) : sSup ((fun d ↦ f d + β) '' V) = sSup (f '' V) + β := by
  have hbdd' : BddAbove ((fun d ↦ f d + β) '' V) :=
    let ⟨M, hM⟩ := hbdd; ⟨M + β, fun _ ⟨d, hd, hx⟩ ↦ hx ▸ add_le_add_left (hM ⟨d, hd, rfl⟩) β⟩
  refine le_antisymm (csSup_le (hV.image _) fun _ ⟨d, hd, hx⟩ ↦
    hx ▸ add_le_add_left (le_csSup hbdd ⟨d, hd, rfl⟩) β) ?_
  rw [← le_sub_iff_add_le]; exact csSup_le (hV.image _) fun _ ⟨d, hd, hx⟩ ↦
    le_sub_iff_add_le.2 (hx ▸ le_csSup hbdd' ⟨d, hd, rfl⟩)

private lemma sSup_sub_sSup_add_const {α : Type*} (F G F₀ G₀ : α → ℝ) {V : Set α}
    (hV : V.Nonempty) (hbddF₀ : BddAbove (F₀ '' V)) (hbddG₀ : BddAbove (G₀ '' V)) (β : ℝ)
    (hF : ∀ d ∈ V, F d = F₀ d + β) (hG : ∀ d ∈ V, G d = G₀ d + β) :
    sSup (F '' V) - sSup (G '' V) = sSup (F₀ '' V) - sSup (G₀ '' V) := by
  have himg : ∀ H H₀ : α → ℝ, (∀ d ∈ V, H d = H₀ d + β) → H '' V = (fun d ↦ H₀ d + β) '' V :=
    fun H H₀ hH ↦ by ext x; simp only [Set.mem_image]; exact exists_congr fun d ↦
      and_congr_right fun hd ↦ by rw [hH d hd]
  rw [himg F F₀ hF, himg G G₀ hG, sSup_image_add_const F₀ hV hbddF₀ β,
    sSup_image_add_const G₀ hV hbddG₀ β]; ring

private lemma sSup_sub_sSup_const_mul {α : Type*} (F G F₀ G₀ : α → ℝ) (V : Set α) {α₀ : ℝ}
    (hα : 0 ≤ α₀) (hF : F = fun d ↦ α₀ * F₀ d) (hG : G = fun d ↦ α₀ * G₀ d) :
    sSup (F '' V) - sSup (G '' V) = α₀ * (sSup (F₀ '' V) - sSup (G₀ '' V)) := by
  rw [hF, hG, sSup_image_const_mul F₀ V hα, sSup_image_const_mul G₀ V hα, mul_sub]

private lemma integral_add_const_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (β : ℝ) :
    (∫ x, (f x + β) ∂μ) = (∫ x, f x ∂μ) + β := by
  rw [integral_add hf (integrable_const β), integral_const, probReal_univ, one_smul]

private lemma bddAbove_integral_of_le {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (F : β → ℝ) (g : β → α → ℝ) (hF : ∀ d, F d = ∫ x, g d x ∂μ)
    {b : ℝ} (hg : ∀ d x, g d x ≤ b) (V : Set β) : BddAbove (F '' V) :=
  ⟨max b 0 * μ.real Set.univ, fun _ ⟨d, _, hx⟩ ↦
    hx ▸ (hF d).trans_le (integral_le_max_zero_mul_univ μ _ (hg d))⟩

variable {X Y Z C : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Boundedness above of informed decoder utilities under a pointwise utility upper bound. -/
theorem bddAbove_decoderUtility_of_le {u : Y × C → ℝ} {b : ℝ} (hu : ∀ y c, u (y, c) ≤ b)
    (μ : Measure (Y × Z)) [IsFiniteMeasure μ] (V : Set (Option Z → C)) :
    BddAbove (decoderUtility u μ '' V) :=
  bddAbove_integral_of_le μ _ _ (decoderUtility_def u μ) (fun d p ↦ hu p.1 (d (some p.2))) V

/-- Boundedness above of baseline decoder utilities under a pointwise utility upper bound. -/
theorem bddAbove_decoderUtilityBase_of_le {u : Y × C → ℝ} {b : ℝ} (hu : ∀ y c, u (y, c) ≤ b)
    (μ : Measure (Y × Z)) [IsFiniteMeasure μ] (V : Set (Option Z → C)) :
    BddAbove (decoderUtilityBase u μ '' V) :=
  bddAbove_integral_of_le μ _ _ (decoderUtilityBase_def u μ) (fun d p ↦ hu p.1 (d none)) V

/-- Boundedness above of conditional informed decoder utilities under a utility upper bound. -/
theorem bddAbove_condDecoderUtility_of_le {u : Y × C → ℝ} {b : ℝ} (hu : ∀ y c, u (y, c) ≤ b)
    (μ : Measure (X × (Y × Z))) [IsFiniteMeasure μ] (V : Set (X × Option Z → C)) :
    BddAbove (condDecoderUtility u μ '' V) := bddAbove_integral_of_le μ _ _
  (condDecoderUtility_def u μ) (fun d p ↦ hu p.2.1 (d (p.1, some p.2.2))) V

/-- Boundedness above of conditional baseline decoder utilities under a utility upper bound. -/
theorem bddAbove_condDecoderUtilityBase_of_le {u : Y × C → ℝ} {b : ℝ} (hu : ∀ y c, u (y, c) ≤ b)
    (μ : Measure (X × (Y × Z))) [IsFiniteMeasure μ] (V : Set (X × Option Z → C)) :
    BddAbove (condDecoderUtilityBase u μ '' V) := bddAbove_integral_of_le μ _ _
  (condDecoderUtilityBase_def u μ) (fun d p ↦ hu p.2.1 (d (p.1, none))) V

/-- Range bound `genVUtilityBase u μ V ∈ [a, b]` when `u` takes values in `[a, b]`. -/
theorem genVUtilityBase_mem_Icc {u : Y × C → ℝ} {a b : ℝ} (hu : ∀ y c, u (y, c) ∈ Set.Icc a b)
    {μ : Measure (Y × Z)} [IsProbabilityMeasure μ] {V : Set (Option Z → C)} (hV : V.Nonempty)
    (hint : ∀ d ∈ V, Integrable (fun p : Y × Z ↦ u (p.1, d none)) μ) :
    genVUtilityBase u μ V ∈ Set.Icc a b := sSup_image_mem_Icc_of_forall μ _ _
  (decoderUtilityBase_def u μ) hV hint fun d _ p ↦ hu p.1 (d none)

/-- Range bound `genVUtility u μ V ∈ [a, b]` when `u` takes values in `[a, b]`. -/
theorem genVUtility_mem_Icc {u : Y × C → ℝ} {a b : ℝ} (hu : ∀ y c, u (y, c) ∈ Set.Icc a b)
    {μ : Measure (Y × Z)} [IsProbabilityMeasure μ] {V : Set (Option Z → C)} (hV : V.Nonempty)
    (hint : ∀ d ∈ V, Integrable (fun p : Y × Z ↦ u (p.1, d (some p.2))) μ) :
    genVUtility u μ V ∈ Set.Icc a b := sSup_image_mem_Icc_of_forall μ _ _
  (decoderUtility_def u μ) hV hint fun d _ p ↦ hu p.1 (d (some p.2))

/-- Range bound `genVInfo u μ V ∈ [-(b - a), b - a]` when `u` takes values in `[a, b]`. -/
theorem genVInfo_mem_Icc {u : Y × C → ℝ} {a b : ℝ} (hu : ∀ y c, u (y, c) ∈ Set.Icc a b)
    {μ : Measure (Y × Z)} [IsProbabilityMeasure μ] {V : Set (Option Z → C)} (hV : V.Nonempty)
    (hint_base : ∀ d ∈ V, Integrable (fun p : Y × Z ↦ u (p.1, d none)) μ)
    (hint : ∀ d ∈ V, Integrable (fun p : Y × Z ↦ u (p.1, d (some p.2))) μ) :
    genVInfo u μ V ∈ Set.Icc (-(b - a)) (b - a) :=
  sub_mem_Icc_of_mem_Icc (genVUtility_mem_Icc hu hV hint) (genVUtilityBase_mem_Icc hu hV hint_base)

/-- Range bound `condGenVUtilityBase u μ V ∈ [a, b]` when `u` takes values in `[a, b]`. -/
theorem condGenVUtilityBase_mem_Icc {u : Y × C → ℝ} {a b : ℝ}
    (hu : ∀ y c, u (y, c) ∈ Set.Icc a b) {μ : Measure (X × (Y × Z))} [IsProbabilityMeasure μ]
    {V : Set (X × Option Z → C)} (hV : V.Nonempty)
    (hint : ∀ d ∈ V, Integrable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, none))) μ) :
    condGenVUtilityBase u μ V ∈ Set.Icc a b := sSup_image_mem_Icc_of_forall μ _ _
  (condDecoderUtilityBase_def u μ) hV hint fun d _ p ↦ hu p.2.1 (d (p.1, none))

/-- Range bound `condGenVUtility u μ V ∈ [a, b]` when `u` takes values in `[a, b]`. -/
theorem condGenVUtility_mem_Icc {u : Y × C → ℝ} {a b : ℝ}
    (hu : ∀ y c, u (y, c) ∈ Set.Icc a b) {μ : Measure (X × (Y × Z))} [IsProbabilityMeasure μ]
    {V : Set (X × Option Z → C)} (hV : V.Nonempty)
    (hint : ∀ d ∈ V, Integrable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, some p.2.2))) μ) :
    condGenVUtility u μ V ∈ Set.Icc a b := sSup_image_mem_Icc_of_forall μ _ _
  (condDecoderUtility_def u μ) hV hint fun d _ p ↦ hu p.2.1 (d (p.1, some p.2.2))

/-- Range bound `condGenVInfo u μ V ∈ [-(b - a), b - a]` when `u` takes values in `[a, b]`. -/
theorem condGenVInfo_mem_Icc {u : Y × C → ℝ} {a b : ℝ} (hu : ∀ y c, u (y, c) ∈ Set.Icc a b)
    {μ : Measure (X × (Y × Z))} [IsProbabilityMeasure μ] {V : Set (X × Option Z → C)}
    (hV : V.Nonempty)
    (hint_base : ∀ d ∈ V, Integrable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, none))) μ)
    (hint : ∀ d ∈ V, Integrable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, some p.2.2))) μ) :
    condGenVInfo u μ V ∈ Set.Icc (-(b - a)) (b - a) :=
  sub_mem_Icc_of_mem_Icc (condGenVUtility_mem_Icc hu hV hint)
    (condGenVUtilityBase_mem_Icc hu hV hint_base)

private lemma sSup_image_mono {α : Type*} (F : α → ℝ) {V W : Set α} (hV : V.Nonempty) (hVW : V ⊆ W)
    (hbdd : BddAbove (F '' W)) : sSup (F '' V) ≤ sSup (F '' W) :=
  csSup_le_csSup hbdd (hV.image _) (Set.image_mono hVW)

/-- Monotonicity of informed generalized $\mathcal{V}$-utility in the decoder family. -/
theorem genVUtility_mono {u : Y × C → ℝ} {μ : Measure (Y × Z)} {V W : Set (Option Z → C)}
    (hV : V.Nonempty) (hVW : V ⊆ W) (hbdd : BddAbove (decoderUtility u μ '' W)) :
    genVUtility u μ V ≤ genVUtility u μ W := sSup_image_mono _ hV hVW hbdd

/-- Monotonicity of baseline generalized $\mathcal{V}$-utility in the decoder family. -/
theorem genVUtilityBase_mono {u : Y × C → ℝ} {μ : Measure (Y × Z)} {V W : Set (Option Z → C)}
    (hV : V.Nonempty) (hVW : V ⊆ W) (hbdd : BddAbove (decoderUtilityBase u μ '' W)) :
    genVUtilityBase u μ V ≤ genVUtilityBase u μ W := sSup_image_mono _ hV hVW hbdd

/-- Monotonicity of conditional informed generalized $\mathcal{V}$-utility in the decoder family. -/
theorem condGenVUtility_mono {u : Y × C → ℝ} {μ : Measure (X × (Y × Z))}
    {V W : Set (X × Option Z → C)} (hV : V.Nonempty) (hVW : V ⊆ W)
    (hbdd : BddAbove (condDecoderUtility u μ '' W)) :
    condGenVUtility u μ V ≤ condGenVUtility u μ W := sSup_image_mono _ hV hVW hbdd

/-- Monotonicity of conditional baseline generalized $\mathcal{V}$-utility in the decoder family. -/
theorem condGenVUtilityBase_mono {u : Y × C → ℝ} {μ : Measure (X × (Y × Z))}
    {V W : Set (X × Option Z → C)} (hV : V.Nonempty) (hVW : V ⊆ W)
    (hbdd : BddAbove (condDecoderUtilityBase u μ '' W)) :
    condGenVUtilityBase u μ V ≤ condGenVUtilityBase u μ W := sSup_image_mono _ hV hVW hbdd

private lemma decoderUtilityBase_image_subset_of_hasOptionalIgnorance {u : Y × C → ℝ}
    {μ : Measure (Y × Z)} {V : Set (Option Z → C)} (hopt : HasOptionalIgnorance V) :
    decoderUtilityBase u μ '' V ⊆ decoderUtility u μ '' V := by
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨d', hd', hprop⟩ := hopt d hd (d none) ⟨none, rfl⟩
  exact ⟨d', hd', by simp only [decoderUtility_def, decoderUtilityBase_def, (hprop _).1]⟩

/-- Nonnegativity of generalized $\mathcal{V}$-information under optional ignorance. -/
theorem genVInfo_nonneg {u : Y × C → ℝ} {μ : Measure (Y × Z)} {V : Set (Option Z → C)}
    (hV : V.Nonempty) (hopt : HasOptionalIgnorance V)
    (hbdd : BddAbove (decoderUtility u μ '' V)) : 0 ≤ genVInfo u μ V :=
  sub_nonneg.2 (csSup_le_csSup hbdd (hV.image _)
    (decoderUtilityBase_image_subset_of_hasOptionalIgnorance hopt))

private lemma condDecoderUtilityBase_image_subset_of_hasCondOptionalIgnorance {u : Y × C → ℝ}
    {μ : Measure (X × (Y × Z))} {V : Set (X × Option Z → C)}
    (hopt : HasCondOptionalIgnorance V) :
    condDecoderUtilityBase u μ '' V ⊆ condDecoderUtility u μ '' V := by
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨d', hd', hprop⟩ := hopt d hd none
  exact ⟨d', hd', by
    simp only [condDecoderUtility_def, condDecoderUtilityBase_def]
    congr 1 with p; rw [(hprop p.1 p.2.2).1]⟩

/-- Nonnegativity of conditional generalized $\mathcal{V}$-information under conditional optional
ignorance. -/
theorem condGenVInfo_nonneg {u : Y × C → ℝ} {μ : Measure (X × (Y × Z))}
    {V : Set (X × Option Z → C)} (hV : V.Nonempty) (hopt : HasCondOptionalIgnorance V)
    (hbdd : BddAbove (condDecoderUtility u μ '' V)) : 0 ≤ condGenVInfo u μ V :=
  sub_nonneg.2 (csSup_le_csSup hbdd (hV.image _)
    (condDecoderUtilityBase_image_subset_of_hasCondOptionalIgnorance hopt))

/-- Positive homogeneity of generalized $\mathcal{V}$-information under nonnegative scaling. -/
theorem genVInfo_const_mul {u : Y × C → ℝ} {α : ℝ} (hα : 0 ≤ α) (μ : Measure (Y × Z))
    (V : Set (Option Z → C)) : genVInfo (fun p ↦ α * u p) μ V = α * genVInfo u μ V :=
  sSup_sub_sSup_const_mul _ _ (decoderUtility u μ) (decoderUtilityBase u μ) V hα
    (by ext d; simp [decoderUtility_def, integral_const_mul])
    (by ext d; simp [decoderUtilityBase_def, integral_const_mul])

/-- Shift invariance of generalized $\mathcal{V}$-information under adding a constant to `u`. -/
theorem genVInfo_add_const {u : Y × C → ℝ} (β : ℝ) {μ : Measure (Y × Z)}
    [IsProbabilityMeasure μ] {V : Set (Option Z → C)} (hV : V.Nonempty)
    (hint_base : ∀ d ∈ V, Integrable (fun p : Y × Z ↦ u (p.1, d none)) μ)
    (hint : ∀ d ∈ V, Integrable (fun p : Y × Z ↦ u (p.1, d (some p.2))) μ)
    (hbdd_base : BddAbove (decoderUtilityBase u μ '' V))
    (hbdd : BddAbove (decoderUtility u μ '' V)) :
    genVInfo (fun p ↦ u p + β) μ V = genVInfo u μ V := sSup_sub_sSup_add_const _ _
  (decoderUtility u μ) (decoderUtilityBase u μ) hV hbdd hbdd_base β
  (fun d hd ↦ integral_add_const_prob μ (hint d hd) β)
  (fun d hd ↦ integral_add_const_prob μ (hint_base d hd) β)

/-- Positive homogeneity of conditional generalized $\mathcal{V}$-information under nonnegative
scaling. -/
theorem condGenVInfo_const_mul {u : Y × C → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (μ : Measure (X × (Y × Z))) (V : Set (X × Option Z → C)) :
    condGenVInfo (fun p ↦ α * u p) μ V = α * condGenVInfo u μ V :=
  sSup_sub_sSup_const_mul _ _ (condDecoderUtility u μ) (condDecoderUtilityBase u μ) V hα
    (by ext d; simp [condDecoderUtility_def, integral_const_mul])
    (by ext d; simp [condDecoderUtilityBase_def, integral_const_mul])

/-- Shift invariance of conditional generalized $\mathcal{V}$-information under adding a constant
to `u`. -/
theorem condGenVInfo_add_const {u : Y × C → ℝ} (β : ℝ) {μ : Measure (X × (Y × Z))}
    [IsProbabilityMeasure μ] {V : Set (X × Option Z → C)} (hV : V.Nonempty)
    (hint_base : ∀ d ∈ V, Integrable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, none))) μ)
    (hint : ∀ d ∈ V, Integrable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, some p.2.2))) μ)
    (hbdd_base : BddAbove (condDecoderUtilityBase u μ '' V))
    (hbdd : BddAbove (condDecoderUtility u μ '' V)) :
    condGenVInfo (fun p ↦ u p + β) μ V = condGenVInfo u μ V := sSup_sub_sSup_add_const _ _
  (condDecoderUtility u μ) (condDecoderUtilityBase u μ) hV hbdd hbdd_base β
  (fun d hd ↦ integral_add_const_prob μ (hint d hd) β)
  (fun d hd ↦ integral_add_const_prob μ (hint_base d hd) β)

/-- Canonical reduction of conditional generalized $\mathcal{V}$-information to unconditional
generalized $\mathcal{V}$-information when the side context is `Unit`. -/
theorem condGenVInfo_unit_eq_genVInfo (u : Y × C → ℝ) (μ : Measure (Unit × (Y × Z)))
    (V : Set (Unit × Option Z → C)) :
    condGenVInfo u μ V =
      genVInfo u (μ.map Prod.snd)
        ((fun d : Unit × Option Z → C ↦ fun w : Option Z ↦ d ((), w)) '' V) := by
  let e : Y × Z ≃ᵐ Unit × (Y × Z) :=
    { toFun := fun q ↦ ((), q), invFun := Prod.snd, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨⟩, _⟩ ↦ rfl, measurable_toFun := measurable_const.prodMk measurable_id,
      measurable_invFun := measurable_snd }
  have hμ : μ = (μ.map Prod.snd).map e := by
    rw [Measure.map_map e.measurable measurable_snd]
    exact ((congrArg (μ.map ·) (funext fun ⟨⟨⟩, _⟩ ↦ rfl)).trans Measure.map_id).symm
  have himg_eq : ∀ (F : (Unit × Option Z → C) → ℝ) (G : (Option Z → C) → ℝ),
      (∀ d, F d = G fun w ↦ d ((), w)) →
      F '' V = G '' ((fun d : Unit × Option Z → C ↦ fun w : Option Z ↦ d ((), w)) '' V) := by
    intro F G hFG; ext x; simp only [Set.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun d ↦ and_congr_right fun _ ↦ by rw [hFG d]
  have hint_eq : ∀ f : Unit × (Y × Z) → ℝ, (∫ p, f p ∂μ) = ∫ q, f ((), q) ∂(μ.map Prod.snd) := by
    intro f; conv_lhs => rw [hμ]
    rw [e.measurableEmbedding.integral_map]; rfl
  rw [condGenVInfo_def, condGenVUtility_def, condGenVUtilityBase_def,
    himg_eq (condDecoderUtility u μ) (decoderUtility u (μ.map Prod.snd)) (fun d ↦ hint_eq _),
    himg_eq (condDecoderUtilityBase u μ) (decoderUtilityBase u (μ.map Prod.snd))
      (fun d ↦ hint_eq _), genVInfo_def, genVUtility_def, genVUtilityBase_def]

end StructuralProperties

/-! ### Vanishing under statistical and conditional independence -/

section IndependenceVanishing

variable {X Y Z C Ω : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace Ω]

/-- Vanishing of generalized $\mathcal{V}$-information under a product probability measure
`μY.prod μZ` when `V` satisfies optional ignorance. -/
theorem genVInfo_eq_zero_of_prod {u : Y × C → ℝ} {μY : Measure Y} {μZ : Measure Z}
    [IsProbabilityMeasure μY] [IsProbabilityMeasure μZ] {V : Set (Option Z → C)}
    (hV : V.Nonempty) (hopt : HasOptionalIgnorance V)
    (hint : ∀ d ∈ V, Integrable (fun p : Y × Z ↦ u (p.1, d (some p.2))) (μY.prod μZ))
    (hbdd : BddAbove (decoderUtility u (μY.prod μZ) '' V)) :
    genVInfo u (μY.prod μZ) V = 0 := by
  have hbdd_base := hbdd.mono (decoderUtilityBase_image_subset_of_hasOptionalIgnorance hopt)
  refine le_antisymm ?_ (genVInfo_nonneg hV hopt hbdd)
  rw [genVInfo_def, sub_nonpos]
  refine csSup_le (hV.image _) fun _ ⟨d, hd, hx⟩ ↦ ?_
  rw [← hx]
  have hf := hint d hd
  have hpt : ∀ z : Z, ∫ y : Y, u (y, d (some z)) ∂μY ≤ genVUtilityBase u (μY.prod μZ) V := by
    intro z; obtain ⟨d', hd', hprop⟩ := hopt d hd (d (some z)) ⟨some z, rfl⟩
    have hf' : Integrable (fun p : Y × Z ↦ u (p.1, d' none)) (μY.prod μZ) := by
      rw [show (fun p : Y × Z ↦ u (p.1, d' none)) = fun p ↦ u (p.1, d' (some p.2)) from
        funext fun p ↦ by rw [(hprop p.2).1, (hprop p.2).2]]; exact hint d' hd'
    have hbase_eq : decoderUtilityBase u (μY.prod μZ) d' = ∫ y : Y, u (y, d (some z)) ∂μY := by
      rw [decoderUtilityBase_def, integral_prod _ hf']
      exact integral_congr_ae (ae_of_all μY fun y ↦ by
        dsimp only; rw [integral_const, probReal_univ, one_smul, (hprop z).2])
    exact hbase_eq ▸ le_csSup hbdd_base ⟨d', hd', rfl⟩
  rw [decoderUtility_def, integral_prod_symm _ hf]; exact (integral_mono hf.integral_prod_right
    (integrable_const _) hpt).trans_eq (by rw [integral_const, probReal_univ, one_smul])

/-- Vanishing of generalized $\mathcal{V}$-information when `Yrv` and `Zrv` are independent
random variables (`IndepFun Yrv Zrv P`). -/
theorem genVInfoRV_eq_zero_of_indepFun {u : Y × C → ℝ} {Yrv : Ω → Y} {Zrv : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Yrv P) (hZ : AEMeasurable Zrv P) (hindep : IndepFun Yrv Zrv P)
    {V : Set (Option Z → C)} (hV : V.Nonempty) (hopt : HasOptionalIgnorance V)
    (hint : ∀ d ∈ V, Integrable (fun p : Y × Z ↦ u (p.1, d (some p.2)))
      (P.map fun ω ↦ (Yrv ω, Zrv ω)))
    (hbdd : BddAbove (decoderUtility u (P.map fun ω ↦ (Yrv ω, Zrv ω)) '' V)) :
    genVInfoRV u Yrv Zrv P V = 0 := by
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  rw [genVInfoRV_def, hindep.map_prod_eq_prod_map_map hY hZ]
  rw [hindep.map_prod_eq_prod_map_map hY hZ] at hint hbdd
  exact genVInfo_eq_zero_of_prod hV hopt hint hbdd

/-- Vanishing of conditional generalized $\mathcal{V}$-information when `(X, Y)` is independent
of `Z` and `V` satisfies conditional optional ignorance. -/
theorem condGenVInfo_eq_zero_of_prod {u : Y × C → ℝ} {μXY : Measure (X × Y)}
    {μZ : Measure Z} [IsProbabilityMeasure μXY] [IsProbabilityMeasure μZ]
    {V : Set (X × Option Z → C)} (hV : V.Nonempty) (hopt : HasCondOptionalIgnorance V)
    (hint : ∀ d ∈ V, Integrable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, some p.2.2)))
      ((μXY.prod μZ).map MeasurableEquiv.prodAssoc))
    (hbdd : BddAbove (condDecoderUtility u
      ((μXY.prod μZ).map MeasurableEquiv.prodAssoc) '' V)) :
    condGenVInfo u ((μXY.prod μZ).map MeasurableEquiv.prodAssoc) V = 0 := by
  let assoc : (X × Y) × Z ≃ᵐ X × (Y × Z) := MeasurableEquiv.prodAssoc
  set μ : Measure (X × (Y × Z)) := (μXY.prod μZ).map assoc
  have hbdd_base := hbdd.mono (condDecoderUtilityBase_image_subset_of_hasCondOptionalIgnorance hopt)
  refine le_antisymm ?_ (condGenVInfo_nonneg hV hopt hbdd)
  rw [condGenVInfo_def, sub_nonpos]
  refine csSup_le (hV.image _) fun _ ⟨d, hd, hx⟩ ↦ ?_
  rw [← hx]
  have hf : Integrable (fun q : (X × Y) × Z ↦ u (q.1.2, d (q.1.1, some q.2)))
      (μXY.prod μZ) := assoc.measurableEmbedding.integrable_map_iff.mp (hint d hd)
  have hpt : ∀ z : Z, ∫ xy : X × Y, u (xy.2, d (xy.1, some z)) ∂μXY ≤
      condGenVUtilityBase u μ V := by
    intro z
    obtain ⟨d', hd', hprop⟩ := hopt d hd (some z)
    have hf' : Integrable (fun p : X × (Y × Z) ↦ u (p.2.1, d' (p.1, none))) μ := by
      rw [show (fun p : X × (Y × Z) ↦ u (p.2.1, d' (p.1, none))) =
        fun p ↦ u (p.2.1, d' (p.1, some p.2.2)) from
        funext fun p ↦ by rw [(hprop p.1 p.2.2).1, (hprop p.1 p.2.2).2]]; exact hint d' hd'
    have hf'_assoc : Integrable (fun q : (X × Y) × Z ↦ u (q.1.2, d' (q.1.1, none)))
        (μXY.prod μZ) := assoc.measurableEmbedding.integrable_map_iff.mp hf'
    have hbase_eq : condDecoderUtilityBase u μ d' =
        ∫ xy : X × Y, u (xy.2, d (xy.1, some z)) ∂μXY := by
      rw [condDecoderUtilityBase_def, assoc.measurableEmbedding.integral_map]
      change ∫ q : (X × Y) × Z, u (q.1.2, d' (q.1.1, none)) ∂(μXY.prod μZ) = _
      rw [integral_prod _ hf'_assoc]
      exact integral_congr_ae (ae_of_all μXY fun xy ↦ by
        dsimp only; rw [integral_const, probReal_univ, one_smul, (hprop xy.1 z).2])
    exact hbase_eq ▸ le_csSup hbdd_base ⟨d', hd', rfl⟩
  rw [condDecoderUtility_def, assoc.measurableEmbedding.integral_map]
  change ∫ q : (X × Y) × Z, u (q.1.2, d (q.1.1, some q.2)) ∂(μXY.prod μZ) ≤ _
  rw [integral_prod_symm _ hf]; exact (integral_mono hf.integral_prod_right
    (integrable_const _) hpt).trans_eq (by rw [integral_const, probReal_univ, one_smul])

/-- Vanishing of conditional generalized $\mathcal{V}$-information when `(Xrv, Yrv)` is
independent of `Zrv` (`IndepFun (fun ω ↦ (Xrv ω, Yrv ω)) Zrv P`). -/
theorem condGenVInfoRV_eq_zero_of_indepFun_prod {u : Y × C → ℝ}
    {Xrv : Ω → X} {Yrv : Ω → Y} {Zrv : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable Xrv P) (hY : AEMeasurable Yrv P) (hZ : AEMeasurable Zrv P)
    (hindep : IndepFun (fun ω ↦ (Xrv ω, Yrv ω)) Zrv P)
    {V : Set (X × Option Z → C)} (hV : V.Nonempty) (hopt : HasCondOptionalIgnorance V)
    (hint : ∀ d ∈ V, Integrable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, some p.2.2)))
      (P.map fun ω ↦ (Xrv ω, Yrv ω, Zrv ω)))
    (hbdd : BddAbove (condDecoderUtility u (P.map fun ω ↦ (Xrv ω, Yrv ω, Zrv ω)) '' V)) :
    condGenVInfoRV u Xrv Yrv Zrv P V = 0 := by
  let assoc : (X × Y) × Z ≃ᵐ X × (Y × Z) := MeasurableEquiv.prodAssoc
  have hXY := hX.prodMk hY
  have hlaw : P.map (fun ω ↦ (Xrv ω, Yrv ω, Zrv ω)) =
      ((P.map fun ω ↦ (Xrv ω, Yrv ω)).prod (P.map Zrv)).map assoc := by
    rw [show (fun ω ↦ (Xrv ω, Yrv ω, Zrv ω)) = assoc ∘ (fun ω ↦ ((Xrv ω, Yrv ω), Zrv ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable assoc.measurable.aemeasurable (hXY.prodMk hZ),
      hindep.map_prod_eq_prod_map_map hXY hZ]
  have _ := (Measure.isProbabilityMeasure_map_iff hXY).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  rw [condGenVInfoRV_def, hlaw]; rw [hlaw] at hint hbdd
  exact condGenVInfo_eq_zero_of_prod hV hopt hint hbdd

private lemma measureReal_map_singleton_fintype {α β : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → β} (hf : Measurable f) (b : β) :
    (μ.map f).real {b} = ∑ a : α, (f ⁻¹' {b}).indicator (fun a ↦ μ.real {a}) a := by
  classical
  rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton b), ← measureReal_def,
    ← mul_one (μ.real _), ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator (hf (measurableSet_singleton b)), integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [smul_eq_mul, Set.indicator_apply, Set.indicator_apply]; by_cases ha : f a = b <;> simp [ha]

/-- Vanishing of conditional generalized $\mathcal{V}$-information on finite singleton alphabets
when `Y` and `Z` are conditionally independent given `X` and `V` satisfies both conditional
optional ignorance and strong conditional optional ignorance. -/
theorem condGenVInfo_eq_zero_of_condIndep_fintype [Finite X] [Finite Y] [Finite Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    {u : Y × C → ℝ} {μ : Measure (X × (Y × Z))} [IsProbabilityMeasure μ]
    (hci : ∀ (x : X) (y : Y) (z : Z),
      μ.real {(x, (y, z))} * (μ.map Prod.fst).real {x} =
        (μ.map fun p : X × (Y × Z) ↦ (p.1, p.2.1)).real {(x, y)} *
          (μ.map fun p : X × (Y × Z) ↦ (p.1, p.2.2)).real {(x, z)})
    {V : Set (X × Option Z → C)} (hV : V.Nonempty)
    (hopt : HasCondOptionalIgnorance V) (hsopt : HasStrongCondOptionalIgnorance V)
    (hbdd : BddAbove (condDecoderUtility u μ '' V)) :
    condGenVInfo u μ V = 0 := by
  classical
  cases nonempty_fintype X; cases nonempty_fintype Y; cases nonempty_fintype Z
  have : Nonempty Z := isEmpty_or_nonempty Z |>.elim (fun hZ ↦ absurd (measure_univ (μ := μ))
    (by rw [@Measure.eq_zero_of_isEmpty _ _ ⟨fun p ↦ hZ.false p.2.2⟩ μ]; exact zero_ne_one)) id
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hbdd_base := hbdd.mono (condDecoderUtilityBase_image_subset_of_hasCondOptionalIgnorance hopt)
  refine le_antisymm ?_ (condGenVInfo_nonneg hV hopt hbdd)
  rw [condGenVInfo_def, sub_nonpos]
  refine csSup_le (hV.image _) fun _ ⟨d, hd, hx⟩ ↦ ?_
  rw [← hx]
  let fX : X × (Y × Z) → X := Prod.fst
  let fXY : X × (Y × Z) → X × Y := fun p ↦ (p.1, p.2.1)
  let fXZ : X × (Y × Z) → X × Z := fun p ↦ (p.1, p.2.2)
  have hfX : Measurable fX := measurable_fst
  have hfXY : Measurable fXY := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hfXZ : Measurable fXZ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let pX : X → ℝ := fun x ↦ (μ.map fX).real {x}
  let pXY : X → Y → ℝ := fun x y ↦ (μ.map fXY).real {(x, y)}
  let pXZ : X → Z → ℝ := fun x z ↦ (μ.map fXZ).real {(x, z)}
  have hpX_eq (x : X) : pX x = ∑ y : Y, ∑ z : Z, μ.real {(x, (y, z))} := by
    dsimp only [pX]; rw [measureReal_map_singleton_fintype μ hfX x]; simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [fX, hx']) (by simp)]; simp [fX]
  have hpXY_eq (x : X) (y : Y) : pXY x y = ∑ z : Z, μ.real {(x, (y, z))} := by
    dsimp only [pXY]; rw [measureReal_map_singleton_fintype μ hfXY (x, y)]
    simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by
      simp [fXY, hx']) (by simp), Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [fXY, hy'])
      (by simp)]; simp [fXY]
  have hpXZ_eq (x : X) (z : Z) : pXZ x z = ∑ y : Y, μ.real {(x, (y, z))} := by
    dsimp only [pXZ]; rw [measureReal_map_singleton_fintype μ hfXZ (x, z)]
    simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by
      simp [fXZ, hx']) (by simp)]; exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Finset.sum_eq_single z (fun z' _ hz' ↦ by simp [fXZ, hz']) (by simp)]; simp [fXZ]
  let score : X → Z → ℝ := fun x z ↦ ∑ y : Y, pXY x y * u (y, d (x, some z))
  have hex : ∀ x : X, ∃ z₁ : Z, ∀ z : Z, score x z ≤ score x z₁ := fun x ↦
    let ⟨z₁, _, hz₁⟩ := Finset.exists_max_image Finset.univ (score x) Finset.univ_nonempty
    ⟨z₁, fun z ↦ hz₁ z (Finset.mem_univ z)⟩
  let g : X → Z := fun x ↦ (hex x).choose
  obtain ⟨d', hd', hprop⟩ := hsopt d hd g fun s _ ↦ (g ⁻¹' s).to_countable.measurableSet
  have hle_d' : condDecoderUtility u μ d ≤ condDecoderUtilityBase u μ d' := by
    rw [condDecoderUtility_def, condDecoderUtilityBase_def, integral_fintype Integrable.of_finite,
      integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rcases (measureReal_nonneg (μ := μ.map fX) (s := {x})).eq_or_lt with hpX0 | hpXpos
    · have hterm0 : ∀ y : Y, ∀ z : Z, μ.real {(x, (y, z))} = 0 := fun y z ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ measureReal_nonneg)).mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            measureReal_nonneg)).mp ((hpX_eq x).symm.trans hpX0.symm) y (Finset.mem_univ y)) z
          (Finset.mem_univ z)
      simp [hterm0]
    · have hsum_z : ∑ z : Z, pXZ x z = pX x := by
        simp_rw [hpXZ_eq x]; rw [Finset.sum_comm, ← hpX_eq x]
      have hlhs : ∑ y : Y, ∑ z : Z, μ.real {(x, (y, z))} * u (y, d (x, some z)) =
          ∑ z : Z, (pXZ x z / pX x) * score x z := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_; dsimp only [score]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
          rw [show μ.real {(x, (y, z))} = (pXZ x z / pX x) * pXY x y by
            rw [div_mul_eq_mul_div, mul_comm (pXZ x z), ← hci x y z,
              mul_div_cancel_right₀ _ hpXpos.ne'], mul_assoc]
      have hrhs : ∑ y : Y, ∑ z : Z, μ.real {(x, (y, z))} * u (y, d' (x, none)) =
          score x (g x) := by
        dsimp only [score]; exact Finset.sum_congr rfl fun y _ ↦ by
          rw [(hprop x z₀).2, ← Finset.sum_mul, hpXY_eq x y]
      rw [hlhs, hrhs]; exact (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
        ((hex x).choose_spec z) (div_nonneg measureReal_nonneg hpXpos.le)).trans_eq
        (by rw [← Finset.sum_mul, ← Finset.sum_div, hsum_z, div_self hpXpos.ne', one_mul])
  exact hle_d'.trans (le_csSup hbdd_base ⟨d', hd', rfl⟩)

end IndependenceVanishing

/-! ### Binary classification and total variation -/

section BinaryClassification

/-- Classification accuracy utility $u(y, c) = \mathbf{1}[y = c]$ on `Y × Y`. -/
def accuracyUtility {Y : Type*} [DecidableEq Y] (p : Y × Y) : ℝ :=
  if p.1 = p.2 then 1 else 0

/-- Definitional unfolding of `accuracyUtility`. -/
theorem accuracyUtility_def {Y : Type*} [DecidableEq Y] (p : Y × Y) :
    accuracyUtility p = if p.1 = p.2 then 1 else 0 := by rfl

/-- Pointwise evaluation of `accuracyUtility` on a pair `(y, c)`. -/
@[simp, grind =]
theorem accuracyUtility_apply {Y : Type*} [DecidableEq Y] (y c : Y) :
    accuracyUtility (y, c) = if y = c then 1 else 0 := by rfl

/-- Joint probability measure $\frac{1}{2}(\delta_{\mathrm{false}} \otimes P_0 +
\delta_{\mathrm{true}} \otimes P_1)$ on `Bool × Z` with uniform binary prior and class-conditional
laws `P₀` and `P₁`. -/
noncomputable def binaryJointMeasure {Z : Type*} [MeasurableSpace Z]
    (P₀ P₁ : Measure Z) : Measure (Bool × Z) :=
  ((2 : ℝ≥0∞)⁻¹) • ((Measure.dirac false).prod P₀ + (Measure.dirac true).prod P₁)

/-- Definitional unfolding of `binaryJointMeasure`. -/
theorem binaryJointMeasure_def {Z : Type*} [MeasurableSpace Z] (P₀ P₁ : Measure Z) :
    binaryJointMeasure P₀ P₁ =
      ((2 : ℝ≥0∞)⁻¹) • ((Measure.dirac false).prod P₀ + (Measure.dirac true).prod P₁) := by rfl

/-- When `P₀` and `P₁` are probability measures on `Z`, `binaryJointMeasure P₀ P₁` is a
probability measure on `Bool × Z`. -/
theorem isProbabilityMeasure_binaryJointMeasure {Z : Type*} [MeasurableSpace Z]
    (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    IsProbabilityMeasure (binaryJointMeasure P₀ P₁) where
  measure_univ := by
    simp [binaryJointMeasure_def, measure_univ, smul_eq_mul, ENNReal.inv_two_add_inv_two]

attribute [instance] isProbabilityMeasure_binaryJointMeasure

private lemma integral_binaryJointMeasure {Z : Type*} [MeasurableSpace Z]
    (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (f : Bool × Z → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ p, |f p| ≤ B) :
    ∫ p, f p ∂(binaryJointMeasure P₀ P₁) =
      (1 / 2 : ℝ) * ((∫ z, f (false, z) ∂P₀) + (∫ z, f (true, z) ∂P₁)) := by
  have hint : ∀ (b : Bool) (P : Measure Z) [IsFiniteMeasure P],
      Integrable f ((Measure.dirac b).prod P) := fun _ _ ↦ Integrable.of_bound
    hf.aestronglyMeasurable B (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hB p))
  rw [binaryJointMeasure_def, integral_smul_measure, integral_add_measure (hint false P₀)
    (hint true P₁), integral_prod _ (hint false P₀), integral_prod _ (hint true P₁),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, one_div]

private lemma measurable_accuracyUtility_bool :
    Measurable (accuracyUtility : Bool × Bool → ℝ) := by
  classical
  exact measurable_const.piecewise
    (Set.to_countable {p : Bool × Bool | p.1 = p.2}).measurableSet measurable_const

private lemma abs_accuracyUtility_le_one {Y : Type*} [DecidableEq Y] (p : Y × Y) :
    |accuracyUtility p| ≤ 1 := by rw [accuracyUtility_def]; split_ifs <;> norm_num

private lemma upperBounds_measureReal_sub {Z : Type*} [MeasurableSpace Z]
    (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    probTvDist P₀ P₁ ∈
      upperBounds ((fun A : Set Z ↦ P₁.real A - P₀.real A) '' {A : Set Z | MeasurableSet A}) :=
  fun _ ⟨_, hA, hx⟩ ↦ hx ▸ (le_abs_self _).trans
    ((abs_sub_comm _ _).trans_le (abs_measureReal_sub_le_probTvDist P₀ P₁ hA))

private lemma sSup_measureReal_sub_eq_probTvDist {Z : Type*} [MeasurableSpace Z]
    (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    sSup ((fun A : Set Z ↦ P₁.real A - P₀.real A) '' {A : Set Z | MeasurableSet A}) =
      probTvDist P₀ P₁ := by
  let S : Set ℝ := (fun A : Set Z ↦ P₁.real A - P₀.real A) '' {A : Set Z | MeasurableSet A}
  have hS_ne : S.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hS_bdd : BddAbove S := ⟨probTvDist P₀ P₁, upperBounds_measureReal_sub P₀ P₁⟩
  refine le_antisymm (csSup_le hS_ne (upperBounds_measureReal_sub P₀ P₁)) ?_
  have hS_nn : 0 ≤ sSup S :=
    (by simp : (0 : ℝ) = P₁.real ∅ - P₀.real ∅) ▸ le_csSup hS_bdd ⟨∅, MeasurableSet.empty, by simp⟩
  have hetv : etvDist P₁ P₀ ≤ 2 * ENNReal.ofReal (sSup S) := by
    rw [etvDist_eq_two_mul_iSup_sub (by simp)]
    refine mul_le_mul_right (iSup₂_le fun A hA ↦ ?_) 2
    rcases le_total (P₁ A) (P₀ A) with hle | hle
    · rw [tsub_eq_zero_of_le hle]; exact zero_le
    · rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_sub _ measureReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (le_csSup hS_bdd ⟨A, hA, rfl⟩)
  have htv : tvDist P₁ P₀ ≤ 2 * sSup S := by
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hS_nn] at hr
  rw [probTvDist_comm, probTvDist_def]; linarith

/-- Baseline generalized $\mathcal{V}$-utility for binary classification with accuracy utility
under a uniform prior equals `1 / 2`. -/
theorem binaryAccuracy_genVUtilityBase_eq_half {Z : Type*} [MeasurableSpace Z]
    (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    genVUtilityBase accuracyUtility (binaryJointMeasure P₀ P₁)
      {d : Option Z → Bool | Measurable d} = 1 / 2 := by
  have hval : ∀ d : Option Z → Bool,
      decoderUtilityBase accuracyUtility (binaryJointMeasure P₀ P₁) d = 1 / 2 := fun d ↦ by
    rw [decoderUtilityBase_def, integral_binaryJointMeasure P₀ P₁
      (fun p ↦ accuracyUtility (p.1, d none))
      (measurable_accuracyUtility_bool.comp (measurable_fst.prodMk measurable_const))
      (fun p ↦ abs_accuracyUtility_le_one (p.1, d none))]
    dsimp only
    rw [integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul]
    cases hd : d none <;> simp [accuracyUtility_apply]
  have himg : decoderUtilityBase accuracyUtility (binaryJointMeasure P₀ P₁) ''
      {d : Option Z → Bool | Measurable d} = {1 / 2} := by
    ext x; simp only [Set.mem_image, hval, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨fun _ ↦ false, measurable_const, hx.symm⟩⟩
  rw [genVUtilityBase_def, himg, csSup_singleton]

/-- Informed generalized $\mathcal{V}$-utility for binary classification with accuracy utility
over all measurable decoders equals `1 / 2 + (1 / 2) * probTvDist P₀ P₁`. -/
theorem binaryAccuracy_genVUtility_eq_half_add_half_probTvDist {Z : Type*} [MeasurableSpace Z]
    (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    genVUtility accuracyUtility (binaryJointMeasure P₀ P₁)
      {d : Option Z → Bool | Measurable d} = 1 / 2 + (1 / 2) * probTvDist P₀ P₁ := by
  classical
  let V : Set (Option Z → Bool) := {d : Option Z → Bool | Measurable d}
  let S : Set ℝ := (fun A : Set Z ↦ P₁.real A - P₀.real A) '' {A : Set Z | MeasurableSet A}
  have heval_set : ∀ {A : Set Z} (hA : MeasurableSet A) (d : Option Z → Bool)
      (hd : Measurable d) (hAeq : ∀ z : Z, d (some z) = true ↔ z ∈ A),
      decoderUtility accuracyUtility (binaryJointMeasure P₀ P₁) d =
        1 / 2 + (1 / 2) * (P₁.real A - P₀.real A) := by
    intro A hA d hd hAeq
    have hmeas : Measurable (fun p : Bool × Z ↦ accuracyUtility (p.1, d (some p.2))) :=
      measurable_accuracyUtility_bool.comp
        (measurable_fst.prodMk (hd.comp (Option.measurable_some.comp measurable_snd)))
    rw [decoderUtility_def, integral_binaryJointMeasure P₀ P₁ _ hmeas
      (fun p ↦ abs_accuracyUtility_le_one (p.1, d (some p.2)))]
    have hdb : ∀ z : Z, d (some z) = decide (z ∈ A) := fun z ↦ by
      by_cases hz : z ∈ A; · simp [hz, (hAeq z).mpr hz]
      · cases hdz : d (some z) with | false => simp [hz] | true => exact absurd ((hAeq z).mp hdz) hz
    have hacc : ∀ b : Bool, (fun z : Z ↦ accuracyUtility (b, d (some z))) =
        (if b then A else Aᶜ).indicator (fun _ ↦ (1 : ℝ)) := fun b ↦ by
      ext z; rw [accuracyUtility_apply, hdb z, Set.indicator_apply]
      cases b <;> by_cases hz : z ∈ A <;> simp [hz]
    have hcompl : P₀.real Aᶜ = 1 - P₀.real A := by
      have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ := P₀) hA)
      rw [ENNReal.toReal_add (measure_ne_top P₀ A) (measure_ne_top P₀ Aᶜ), measure_univ,
        ENNReal.toReal_one] at h; change P₀.real A + P₀.real Aᶜ = 1 at h; linarith
    have hf0 := hacc false; have hf1 := hacc true
    simp only [Bool.false_eq_true, ↓reduceIte] at hf0 hf1
    rw [hf0, hf1, integral_indicator hA.compl, integral_indicator hA, setIntegral_const,
      setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hcompl]; ring
  have himg : decoderUtility accuracyUtility (binaryJointMeasure P₀ P₁) '' V =
      (fun r : ℝ ↦ 1 / 2 + (1 / 2) * r) '' S := by
    ext x; simp only [Set.mem_image, S, Set.mem_ofPred_eq, exists_exists_and_eq_and]; constructor
    · rintro ⟨d, hd, rfl⟩
      have hA : MeasurableSet {z : Z | d (some z) = true} :=
        (hd.comp Option.measurable_some) (measurableSet_singleton true)
      exact ⟨_, hA, (heval_set hA d hd (fun _ ↦ Iff.rfl)).symm⟩
    · rintro ⟨A, hA, rfl⟩
      have hdA : Measurable (fun w : Option Z ↦ match w with
          | some z => A.piecewise (fun _ ↦ true) (fun _ ↦ false) z | none => false) := by
        rw [Option.measurable_iff]; exact measurable_const.piecewise hA measurable_const
      exact ⟨_, hdA, heval_set hA _ hdA (fun z ↦ by by_cases hz : z ∈ A <;> simp [hz])⟩
  have hS_ne : S.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hS_bdd : BddAbove S := ⟨probTvDist P₀ P₁, upperBounds_measureReal_sub P₀ P₁⟩
  have haff : sSup ((fun r : ℝ ↦ 1 / 2 + (1 / 2) * r) '' S) = 1 / 2 + (1 / 2) * sSup S := by
    let T : Set ℝ := (fun r : ℝ ↦ (1 / 2 : ℝ) * r) '' S
    rw [(by ext x; simp only [Set.mem_image, T, id_eq, exists_exists_and_eq_and]; exact
        exists_congr fun r ↦ and_congr_right fun _ ↦ by rw [add_comm] :
        (fun r : ℝ ↦ 1 / 2 + (1 / 2) * r) '' S = (fun x : ℝ ↦ id x + 1 / 2) '' T),
      sSup_image_add_const id (hS_ne.image _) (let ⟨M, hM⟩ := hS_bdd; ⟨(1 / 2) * M,
        by rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hr) (by norm_num)⟩)
        (1 / 2), Set.image_id, add_comm]
    congr 1; simpa [T] using sSup_image_const_mul (fun r : ℝ ↦ r) S (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [genVUtility_def, himg, haff, sSup_measureReal_sub_eq_probTvDist P₀ P₁]

/-- Generalized $\mathcal{V}$-information for binary classification with accuracy utility over all
measurable decoders equals half the normalized total-variation distance
`(1 / 2) * probTvDist P₀ P₁`. -/
theorem binaryAccuracy_genVInfo_eq_half_probTvDist {Z : Type*} [MeasurableSpace Z]
    (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    genVInfo accuracyUtility (binaryJointMeasure P₀ P₁)
      {d : Option Z → Bool | Measurable d} = (1 / 2) * probTvDist P₀ P₁ := by
  rw [genVInfo_def, binaryAccuracy_genVUtility_eq_half_add_half_probTvDist P₀ P₁,
    binaryAccuracy_genVUtilityBase_eq_half P₀ P₁]; ring

end BinaryClassification

end PaperLib.InformationTheory
