module

public import PaperLib.MeasureTheory.Capacity.ChoquetIntegral
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Charge
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Integral
public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.Monotone

/-!
# Choquet Capacities, Comonotonic Additivity, Schmeidler–Lovász Equivalence, and Core Representation

This module develops normalized real-valued Choquet capacities on measurable spaces together with
the asymmetric Choquet integral, comonotonic additivity, the Schmeidler–Lovász characterization of
submodularity (2-alternation) and supermodularity (2-monotonicity), and Schmeidler's additive core
representation theorem over bounded finitely additive charges under standard Lean axioms.

## Main declarations

- `PaperLib.MeasureTheory.CapacitySelection.ChoquetCapacity`: normalized monotone set capacities
  `ν : Set Ω → ℝ` with `ν ∅ = 0`, `ν Set.univ = 1`, probability-measure and bounded-charge
  constructors, Dirac capacities, and conjugate dual `ν.dual A = 1 - ν Aᶜ`.
- `PaperLib.MeasureTheory.CapacitySelection.IsSubmodularCapacity`,
  `PaperLib.MeasureTheory.CapacitySelection.IsSupermodularCapacity`: 2-alternating and 2-monotone
  capacities, duality equivalences (`isSubmodularCapacity_dual_iff`,
  `isSupermodularCapacity_dual_iff`), and bridge `.toMeasureTheory`.
- `PaperLib.MeasureTheory.CapacitySelection.AreComonotonic`: comonotonicity of real-valued
  functions.
- `PaperLib.MeasureTheory.CapacitySelection.choquetIntegral`: asymmetric Choquet layer-cake
  integral, equivalence with `MeasureTheory.choquetIntegral` via
  `Antitone.countable_not_continuousAt`, duality
  `choquetIntegral ν (-f) = -choquetIntegral ν.dual f`, and comonotonic additivity.
- `PaperLib.MeasureTheory.CapacitySelection.lovasz_schmeidler_subadditive_iff_submodular`,
  `PaperLib.MeasureTheory.CapacitySelection.lovasz_schmeidler_superadditive_iff_supermodular`:
  Schmeidler–Lovász characterizations of submodularity and supermodularity.
- `PaperLib.MeasureTheory.CapacitySelection.additiveCore`,
  `PaperLib.MeasureTheory.CapacitySelection.lowerAdditiveCore`,
  `PaperLib.MeasureTheory.CapacitySelection.integral_le_choquetIntegral_of_mem_additiveCore`,
  `PaperLib.MeasureTheory.CapacitySelection.exists_mem_additiveCore_integral_eq_choquetIntegral`,
  `PaperLib.MeasureTheory.CapacitySelection.choquetIntegral_eq_sup_core_additive`,
  `PaperLib.MeasureTheory.CapacitySelection.choquetIntegral_eq_inf_lowerCore_additive`:
  Schmeidler's core representation and dual attainment for submodular and supermodular capacities.
- Concrete non-vacuity and sharpness witnesses on `Bool` and `Fin 3`.

## References

- D. Schmeidler, *Integral representation without additivity*, Proc. Amer. Math. Soc. 97 (1986),
  DOI `10.1090/s0002-9939-1986-0835875-8`.
- D. Schmeidler, *Subjective probability and expected utility without additivity*, Econometrica 57
  (1989), DOI `10.2307/1911053`.
- L. S. Shapley, *Cores of convex games*, Internat. J. Game Theory 1 (1971),
  DOI `10.1007/bf01753431`.
- D. Denneberg, *Non-Additive Measure and Integral*, Kluwer, 1994, DOI `10.1007/978-94-017-2434-0`.
- I. Gilboa and D. Schmeidler, *Additive representations of non-additive measures and the Choquet
  integral*, Ann. Oper. Res. 52 (1994), DOI `10.1007/bf02032160`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace PaperLib.MeasureTheory.CapacitySelection

open _root_.MeasureTheory hiding IsSubmodularCapacity isSubmodularCapacity_def
  isSubmodularCapacity_iff choquetIntegral choquetIntegral_def choquetIntegral_zero
  choquetIntegral_const choquetIntegral_add_const choquetIntegral_smul_of_nonneg
  choquetIntegral_mono choquetIntegral_nonneg abs_choquetIntegral_sub_le

/-! ### 1. Normalized Choquet Capacities and Conjugate Duality -/

/-- A normalized monotone Choquet capacity on a measurable space `(Ω, Σ)`. -/
structure ChoquetCapacity (Ω : Type*) [MeasurableSpace Ω] where
  /-- The underlying set function `Set Ω → ℝ`. -/
  toFun : Set Ω → ℝ
  /-- The empty set has capacity `0`. -/
  map_empty' : toFun ∅ = 0
  /-- The whole space has normalized capacity `1`. -/
  map_univ' : toFun Set.univ = 1
  /-- Monotonicity on measurable sets. -/
  mono' : ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → toFun A ≤ toFun B

namespace ChoquetCapacity

section Basic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Coercion viewing a `ChoquetCapacity` as a set function `Set Ω → ℝ`. -/
instance instFunLike : FunLike (ChoquetCapacity Ω) (Set Ω) ℝ where
  coe := ChoquetCapacity.toFun
  coe_injective | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

/-- Coercion of a `ChoquetCapacity.mk` constructor returns the underlying function. -/
@[simp]
theorem coe_mk (f : Set Ω → ℝ) (h0 : f ∅ = 0) (h1 : f Set.univ = 1)
    (hm : ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → f A ≤ f B) :
    ⇑(mk f h0 h1 hm : ChoquetCapacity Ω) = f := by
  rfl

/-- The underlying `toFun` field equals the `FunLike` coercion. -/
@[simp]
theorem toFun_eq_coe (ν : ChoquetCapacity Ω) : ν.toFun = ⇑ν :=
  rfl

/-- Two Choquet capacities are equal if and only if they agree on every subset. -/
@[ext]
theorem ext {ν₁ ν₂ : ChoquetCapacity Ω} (h : ∀ A : Set Ω, ν₁ A = ν₂ A) : ν₁ = ν₂ :=
  DFunLike.ext _ _ h

/-- A normalized Choquet capacity vanishes on the empty set. -/
@[simp]
theorem map_empty (ν : ChoquetCapacity Ω) : ν ∅ = 0 :=
  ν.map_empty'

/-- A normalized Choquet capacity assigns value `1` to `Set.univ`. -/
@[simp]
theorem map_univ (ν : ChoquetCapacity Ω) : ν Set.univ = 1 :=
  ν.map_univ'

/-- Monotonicity of a Choquet capacity on measurable sets. -/
theorem mono (ν : ChoquetCapacity Ω) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) : ν A ≤ ν B :=
  ν.mono' hA hB hAB

/-- A Choquet capacity is nonnegative on every measurable set. -/
theorem nonneg (ν : ChoquetCapacity Ω) {A : Set Ω} (hA : MeasurableSet A) : 0 ≤ ν A := by
  simpa only [ν.map_empty] using ν.mono MeasurableSet.empty hA (Set.empty_subset A)

/-- A Choquet capacity is bounded above by `1` on every measurable set. -/
theorem le_one (ν : ChoquetCapacity Ω) {A : Set Ω} (hA : MeasurableSet A) : ν A ≤ 1 := by
  simpa only [ν.map_univ] using ν.mono hA MeasurableSet.univ (Set.subset_univ A)

/-- A space carrying a normalized Choquet capacity is necessarily nonempty. -/
theorem nonempty (ν : ChoquetCapacity Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h01 : (0 : ℝ) = 1 := by
    rw [← ν.map_empty, ← ν.map_univ, Set.univ_eq_empty_iff.mpr h]
  norm_num at h01

/-- View a `ChoquetCapacity` as a `MeasureTheory.IsMonotoneCapacity`. -/
theorem isMonotoneCapacity (ν : ChoquetCapacity Ω) :
    _root_.MeasureTheory.IsMonotoneCapacity ⇑ν :=
  ⟨ν.map_empty, fun _ _ hA hB hAB ↦ ν.mono hA hB hAB⟩

/-- The Choquet capacity induced by a probability measure. -/
def ofProbabilityMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] : ChoquetCapacity Ω where
  toFun A := μ.real A
  map_empty' := measureReal_empty
  map_univ' := by simp [Measure.real]
  mono' _ _ _ _ hAB := measureReal_mono hAB

/-- Evaluation of `ChoquetCapacity.ofProbabilityMeasure μ` at a set `A`. -/
@[simp]
theorem ofProbabilityMeasure_apply (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) :
    ofProbabilityMeasure μ A = μ.real A := by rw [ofProbabilityMeasure]; rfl

/-- The Choquet capacity induced by a nonnegative normalized bounded charge. -/
def ofBoundedCharge (μ : BoundedCharge Ω) (h0 : 0 ≤ μ) (h1 : μ Set.univ = 1) :
    ChoquetCapacity Ω where
  toFun A := μ A
  map_empty' := μ.apply_empty
  map_univ' := h1
  mono' _ _ hA hB hAB := BoundedCharge.mono_of_nonneg h0 hA hB hAB

/-- Evaluation of `ChoquetCapacity.ofBoundedCharge μ h0 h1` at a set `A`. -/
@[simp]
theorem ofBoundedCharge_apply (μ : BoundedCharge Ω) (h0 : 0 ≤ μ)
    (h1 : μ Set.univ = 1) (A : Set Ω) : ofBoundedCharge μ h0 h1 A = μ A := by
  rw [ofBoundedCharge]; rfl

/-- The Dirac capacity concentrated at a point `ω : Ω`. -/
def dirac (ω : Ω) : ChoquetCapacity Ω where
  toFun A := A.indicator 1 ω
  map_empty' := by simp
  map_univ' := by simp
  mono' _ _ _ _ hAB := Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) ω

/-- Evaluation of the Dirac capacity `dirac ω` at a set `A`. -/
@[simp]
theorem dirac_apply (ω : Ω) (A : Set Ω) : dirac ω A = A.indicator 1 ω := by rw [dirac]; rfl

/-- The Dirac capacity at `ω` takes value `1` on sets containing `ω`. -/
theorem dirac_apply_of_mem (ω : Ω) {A : Set Ω} (hω : ω ∈ A) : dirac ω A = 1 := by
  simp [hω]

/-- The Dirac capacity at `ω` takes value `0` on sets not containing `ω`. -/
theorem dirac_apply_of_notMem (ω : Ω) {A : Set Ω} (hω : ω ∉ A) : dirac ω A = 0 := by
  simp [hω]

/-- The conjugate (dual) capacity `ν.dual A = 1 - ν Aᶜ`. -/
def dual (ν : ChoquetCapacity Ω) : ChoquetCapacity Ω where
  toFun A := 1 - ν Aᶜ
  map_empty' := by simp
  map_univ' := by simp
  mono' _ _ hA hB hAB :=
    sub_le_sub_left (ν.mono hB.compl hA.compl (Set.compl_subset_compl.mpr hAB)) 1

/-- Evaluation formula for the conjugate dual capacity `ν.dual`. -/
@[simp]
theorem dual_apply (ν : ChoquetCapacity Ω) (A : Set Ω) : ν.dual A = 1 - ν Aᶜ := by
  rw [dual]; rfl

/-- Conjugate duality is an involution: `ν.dual.dual = ν`. -/
@[simp]
theorem dual_dual (ν : ChoquetCapacity Ω) : ν.dual.dual = ν := by
  ext A
  simp

/-- Every Dirac capacity is self-dual. -/
@[simp]
theorem dual_dirac (ω : Ω) : (dirac ω).dual = dirac ω := by
  ext A
  by_cases hω : ω ∈ A <;> simp [hω]

end Basic

end ChoquetCapacity

/-! ### 2. Submodular (2-Alternating) and Supermodular (2-Monotone) Capacities -/

section Modularity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A Choquet capacity `ν` is *submodular* (2-alternating) if
`ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B` for all measurable `A, B`. -/
def IsSubmodularCapacity (ν : ChoquetCapacity Ω) : Prop :=
  ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B

/-- Characterization of submodularity of a Choquet capacity `ν` on measurable pairs. -/
@[grind =]
theorem isSubmodularCapacity_iff {ν : ChoquetCapacity Ω} :
    IsSubmodularCapacity ν ↔
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B := by
  rw [IsSubmodularCapacity]

/-- Projection form of the submodular inequality for measurable sets `A, B`. -/
theorem IsSubmodularCapacity.submodular {ν : ChoquetCapacity Ω} (hν : IsSubmodularCapacity ν)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B :=
  hν hA hB

/-- Bridge from `PaperLib.MeasureTheory.CapacitySelection.IsSubmodularCapacity` to
`MeasureTheory.IsSubmodularCapacity`. -/
theorem IsSubmodularCapacity.toMeasureTheory {ν : ChoquetCapacity Ω}
    (hν : IsSubmodularCapacity ν) : _root_.MeasureTheory.IsSubmodularCapacity ⇑ν :=
  ⟨ν.isMonotoneCapacity, fun _ _ hA hB ↦ hν hA hB⟩

/-- A Choquet capacity `ν` is *supermodular* (2-monotone) if
`ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B)` for all measurable `A, B`. -/
def IsSupermodularCapacity (ν : ChoquetCapacity Ω) : Prop :=
  ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B)

/-- Characterization of supermodularity of a Choquet capacity `ν` on measurable pairs. -/
@[grind =]
theorem isSupermodularCapacity_iff {ν : ChoquetCapacity Ω} :
    IsSupermodularCapacity ν ↔
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B) := by
  rw [IsSupermodularCapacity]

/-- Projection form of the supermodular inequality for measurable sets `A, B`. -/
theorem IsSupermodularCapacity.supermodular {ν : ChoquetCapacity Ω}
    (hν : IsSupermodularCapacity ν) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B) :=
  hν hA hB

/-- Conjugate duality exchanges submodularity and supermodularity: `ν.dual` is submodular if and
only if `ν` is supermodular. -/
theorem isSubmodularCapacity_dual_iff (ν : ChoquetCapacity Ω) :
    IsSubmodularCapacity ν.dual ↔ IsSupermodularCapacity ν := by
  constructor
  · intro h A B hA hB
    have hdual := h hA.compl hB.compl
    simp only [ChoquetCapacity.dual_apply, Set.compl_union, Set.compl_inter, compl_compl] at hdual
    linarith
  · intro h A B hA hB
    have hsup := h hA.compl hB.compl
    simp only [ChoquetCapacity.dual_apply, Set.compl_union, Set.compl_inter]
    linarith

/-- Conjugate duality exchanges supermodularity and submodularity: `ν.dual` is supermodular if and
only if `ν` is submodular. -/
theorem isSupermodularCapacity_dual_iff (ν : ChoquetCapacity Ω) :
    IsSupermodularCapacity ν.dual ↔ IsSubmodularCapacity ν := by
  constructor
  · intro h
    rw [← ν.dual_dual]
    exact (isSubmodularCapacity_dual_iff ν.dual).mpr h
  · intro h
    have hsub : IsSubmodularCapacity ν.dual.dual := by simpa only [ChoquetCapacity.dual_dual]
    exact (isSubmodularCapacity_dual_iff ν.dual).mp hsub

/-- Every probability measure induces a submodular Choquet capacity. -/
theorem isSubmodularCapacity_ofProbabilityMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsSubmodularCapacity (ChoquetCapacity.ofProbabilityMeasure μ) := fun _ _ _ hB ↦ by
  simp only [ChoquetCapacity.ofProbabilityMeasure_apply]
  exact le_of_eq (measureReal_union_add_inter hB)

/-- Every probability measure induces a supermodular Choquet capacity. -/
theorem isSupermodularCapacity_ofProbabilityMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsSupermodularCapacity (ChoquetCapacity.ofProbabilityMeasure μ) := fun _ _ _ hB ↦ by
  simp only [ChoquetCapacity.ofProbabilityMeasure_apply]
  exact le_of_eq (measureReal_union_add_inter hB).symm

/-- Every nonnegative normalized bounded charge induces a submodular Choquet capacity. -/
theorem isSubmodularCapacity_ofBoundedCharge (μ : BoundedCharge Ω) (h0 : 0 ≤ μ)
    (h1 : μ Set.univ = 1) :
    IsSubmodularCapacity (ChoquetCapacity.ofBoundedCharge μ h0 h1) := fun _ _ hA hB ↦ by
  simp only [ChoquetCapacity.ofBoundedCharge_apply]
  exact le_of_eq (μ.apply_union_add_inter hA hB)

/-- Every nonnegative normalized bounded charge induces a supermodular Choquet capacity. -/
theorem isSupermodularCapacity_ofBoundedCharge (μ : BoundedCharge Ω) (h0 : 0 ≤ μ)
    (h1 : μ Set.univ = 1) :
    IsSupermodularCapacity (ChoquetCapacity.ofBoundedCharge μ h0 h1) := fun _ _ hA hB ↦ by
  simp only [ChoquetCapacity.ofBoundedCharge_apply]
  exact le_of_eq (μ.apply_union_add_inter hA hB).symm

/-- Every Dirac capacity is submodular. -/
theorem isSubmodularCapacity_dirac (ω : Ω) :
    IsSubmodularCapacity (ChoquetCapacity.dirac ω) := fun A B _ _ ↦ by
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

/-- Every Dirac capacity is supermodular. -/
theorem isSupermodularCapacity_dirac (ω : Ω) :
    IsSupermodularCapacity (ChoquetCapacity.dirac ω) := fun A B _ _ ↦ by
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

end Modularity

/-! ### 3. Comonotonic Functions -/

section Comonotonic

variable {Ω : Type*}

/-- Two real-valued functions `f, g : Ω → ℝ` are *comonotonic* if
`(f ω₁ - f ω₂) * (g ω₁ - g ω₂) ≥ 0` for all `ω₁, ω₂ : Ω`. -/
def AreComonotonic (f g : Ω → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Ω, 0 ≤ (f ω₁ - f ω₂) * (g ω₁ - g ω₂)

/-- Pointwise product characterization of comonotonicity. -/
@[grind =]
theorem areComonotonic_iff {f g : Ω → ℝ} :
    AreComonotonic f g ↔ ∀ ω₁ ω₂ : Ω, 0 ≤ (f ω₁ - f ω₂) * (g ω₁ - g ω₂) := by
  rw [AreComonotonic]

/-- Comonotonicity is symmetric. -/
theorem AreComonotonic.symm {f g : Ω → ℝ} (h : AreComonotonic f g) : AreComonotonic g f :=
  fun ω₁ ω₂ ↦ mul_comm (g ω₁ - g ω₂) (f ω₁ - f ω₂) ▸ h ω₁ ω₂

/-- Every function is comonotonic with itself. -/
theorem areComonotonic_self (f : Ω → ℝ) : AreComonotonic f f :=
  fun ω₁ ω₂ ↦ mul_self_nonneg (f ω₁ - f ω₂)

/-- Every constant function on the left is comonotonic with any function. -/
theorem areComonotonic_const_left (c : ℝ) (g : Ω → ℝ) : AreComonotonic (fun _ ↦ c) g :=
  fun _ _ ↦ by simp

/-- Every function is comonotonic with any constant function on the right. -/
theorem areComonotonic_const_right (f : Ω → ℝ) (c : ℝ) : AreComonotonic f (fun _ ↦ c) :=
  fun _ _ ↦ by simp

end Comonotonic

/-! ### 4. Asymmetric Choquet Integral and Equivalence with `MeasureTheory.choquetIntegral` -/

section ChoquetIntegral

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The asymmetric Choquet layer-cake integral of `f : Ω → ℝ` with respect to a normalized
Choquet capacity `ν`:
`(∫ t in Set.Ioi 0, ν {ω | t < f ω}) + ∫ t in Set.Iic 0, (ν {ω | t < f ω} - 1)`. -/
def choquetIntegral (ν : ChoquetCapacity Ω) (f : Ω → ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), ν {ω | t < f ω}) +
    ∫ t in Set.Iic (0 : ℝ), (ν {ω | t < f ω} - 1)

/-- Unfolding formula for the asymmetric Choquet integral `choquetIntegral ν f`. -/
theorem choquetIntegral_def (ν : ChoquetCapacity Ω) (f : Ω → ℝ) :
    choquetIntegral ν f =
      (∫ t in Set.Ioi (0 : ℝ), ν {ω | t < f ω}) +
        ∫ t in Set.Iic (0 : ℝ), (ν {ω | t < f ω} - 1) := by
  rw [choquetIntegral]

/-- For a nonnegative function `0 ≤ f`, the negative-axis integral vanishes and the Choquet
integral reduces to `∫ t in Set.Ioi 0, ν {ω | t < f ω}`. -/
theorem choquetIntegral_eq_integral_Ioi_of_nonneg (ν : ChoquetCapacity Ω) {f : Ω → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) :
    choquetIntegral ν f = ∫ t in Set.Ioi (0 : ℝ), ν {ω | t < f ω} := by
  have hae : (fun t : ℝ ↦ ν {ω | t < f ω} - 1) =ᵐ[volume.restrict (Set.Iic (0 : ℝ))] 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hne] with t ht0 htne
    have hlt : t < 0 := lt_of_le_of_ne ht0 htne
    have huniv : {ω : Ω | t < f ω} = Set.univ := by
      ext ω; simp [lt_of_lt_of_le hlt (hf0 ω)]
    simp [huniv]
  rw [choquetIntegral_def, integral_eq_zero_of_ae hae, add_zero]

/-- On measurable functions, the strict-level Choquet integral agrees with
`MeasureTheory.choquetIntegral ⇑ν f` because the antitone tail `t ↦ ν {ω | t ≤ f ω}` has at most
countably many discontinuities. -/
theorem choquetIntegral_eq_measureTheory (ν : ChoquetCapacity Ω) {f : Ω → ℝ}
    (hf : Measurable f) :
    choquetIntegral ν f = _root_.MeasureTheory.choquetIntegral ⇑ν f := by
  let φ : ℝ → ℝ := fun t ↦ ν {ω | t ≤ f ω}
  have hφ_anti : Antitone φ := fun s t hst ↦
    ν.mono (measurableSet_le measurable_const hf) (measurableSet_le measurable_const hf)
      fun ω hω ↦ show s ≤ f ω from le_trans hst hω
  have hcnt : ({t : ℝ | ¬ ContinuousAt φ t}).Countable := hφ_anti.countable_not_continuousAt
  have hae : ∀ᵐ t ∂volume, ν {ω | t < f ω} = φ t := by
    filter_upwards [hcnt.ae_notMem volume] with t ht
    have hcont : ContinuousAt φ t := not_not.mp ht
    have hle : ν {ω | t < f ω} ≤ φ t :=
      ν.mono (measurableSet_lt measurable_const hf) (measurableSet_le measurable_const hf)
        fun ω hω ↦ show t ≤ f ω from le_of_lt hω
    have hge : φ t ≤ ν {ω | t < f ω} := by
      have hEv : ∀ᶠ u in 𝓝[>] t, φ u ≤ ν {ω | t < f ω} :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦
          ν.mono (measurableSet_le measurable_const hf) (measurableSet_lt measurable_const hf)
            fun ω hω ↦ show t < f ω from lt_of_lt_of_le hu hω
      exact le_of_tendsto (hcont.mono_left nhdsWithin_le_nhds) hEv
    exact le_antisymm hle hge
  have hae_pos :
      (fun t : ℝ ↦ ν {ω | t < f ω}) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] φ :=
    ae_restrict_of_ae hae
  have hae_neg :
      (fun t : ℝ ↦ ν {ω | t < f ω} - 1) =ᵐ[volume.restrict (Set.Iic (0 : ℝ))]
        fun t ↦ φ t - ν Set.univ := by
    filter_upwards [ae_restrict_of_ae hae] with t ht
    rw [ht, ν.map_univ]
  rw [choquetIntegral_def, _root_.MeasureTheory.choquetIntegral_def,
    integral_congr_ae hae_pos, integral_congr_ae hae_neg]

/-- The Choquet integral of the zero function is `0`. -/
@[simp]
theorem choquetIntegral_zero (ν : ChoquetCapacity Ω) : choquetIntegral ν 0 = 0 := by
  rw [choquetIntegral_eq_measureTheory ν measurable_zero]
  exact _root_.MeasureTheory.choquetIntegral_zero ν.isMonotoneCapacity

/-- The Choquet integral of a constant function `c` is `c`. -/
@[simp]
theorem choquetIntegral_const (ν : ChoquetCapacity Ω) (c : ℝ) :
    choquetIntegral ν (fun _ ↦ c) = c := by
  rw [choquetIntegral_eq_measureTheory ν measurable_const,
    _root_.MeasureTheory.choquetIntegral_const ν.isMonotoneCapacity c, ν.map_univ, mul_one]

/-- The Choquet integral of the indicator `A.indicator 1` equals `ν A`. -/
@[simp]
theorem choquetIntegral_indicator (ν : ChoquetCapacity Ω) (A : Set Ω) :
    choquetIntegral ν (A.indicator 1) = ν A := by
  have hnn : ∀ ω, 0 ≤ A.indicator (1 : Ω → ℝ) ω :=
    fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  rw [choquetIntegral_eq_integral_Ioi_of_nonneg ν hnn]
  have hfun : EqOn (fun t : ℝ ↦ ν {ω | t < A.indicator 1 ω})
      ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ ν A)) (Set.Ioi 0) := by
    intro t ht
    by_cases ht1 : t < 1
    · have hset : {ω : Ω | t < A.indicator 1 ω} = A := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω, ht1, ht.le]
      simp [hset, Set.mem_Ioo.mpr ⟨ht, ht1⟩]
    · have hle : 1 ≤ t := le_of_not_gt ht1
      have hset : {ω : Ω | t < A.indicator 1 ω} = ∅ := by
        ext ω
        by_cases hω : ω ∈ A
        · simpa [hω] using hle
        · simpa [hω] using zero_le_one.trans hle
      simp [hset, show t ∉ Set.Ioo (0 : ℝ) 1 from fun h ↦ absurd h.2 ht1]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun,
    setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le zero_le_one]
  ring

private lemma integral_Ioi_Ioo_add_Ico (a b : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ a) t +
      (Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ b) t) = a + b := by
  have hint1 : IntegrableOn ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ a)) (Set.Ioi 0) volume :=
    ((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mpr
      (MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ioo]))).integrableOn
  have hint2 : IntegrableOn ((Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ b)) (Set.Ioi 0) volume :=
    ((MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr
      (MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ico]))).integrableOn
  have hsub : Set.Ico (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  rw [integral_add hint1 hint2, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le zero_le_one, setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico_of_le (by norm_num)]
  ring

/-- The Choquet integral of `A.indicator 1 + B.indicator 1` equals `ν (A ∪ B) + ν (A ∩ B)`. -/
theorem choquetIntegral_indicator_add_indicator (ν : ChoquetCapacity Ω) (A B : Set Ω) :
    choquetIntegral ν (A.indicator 1 + B.indicator 1) = ν (A ∪ B) + ν (A ∩ B) := by
  have hnn : ∀ ω, 0 ≤ (A.indicator (1 : Ω → ℝ) + B.indicator (1 : Ω → ℝ)) ω := fun ω ↦
    add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  rw [choquetIntegral_eq_integral_Ioi_of_nonneg ν hnn]
  have hfun : EqOn (fun t : ℝ ↦ ν {ω | t < (A.indicator (1 : Ω → ℝ) + B.indicator (1 : Ω → ℝ)) ω})
      (fun t ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ ν (A ∪ B)) t +
        (Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ ν (A ∩ B)) t) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    by_cases ht1 : t < 1
    · have hnot2 : t ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ absurd h.1 (not_le_of_gt ht1)
      have hset : {ω : Ω | t < (A.indicator (1 : Ω → ℝ) + B.indicator (1 : Ω → ℝ)) ω} = A ∪ B := by
        ext ω; by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB] <;> linarith [ht.le]
      rw [hset]; simp [Set.mem_Ioo.mpr ⟨ht, ht1⟩, hnot2]
    · have h1le : 1 ≤ t := le_of_not_gt ht1
      have hnot1 : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ absurd h.2 ht1
      by_cases ht2 : t < 2
      · have hset :
            {ω : Ω | t < (A.indicator (1 : Ω → ℝ) + B.indicator (1 : Ω → ℝ)) ω} = A ∩ B := by
          ext ω; by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB] <;> linarith
        rw [hset]; simp [hnot1, Set.mem_Ico.mpr ⟨h1le, ht2⟩]
      · have hnot2 : t ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ absurd h.2 ht2
        have hset : {ω : Ω | t < (A.indicator (1 : Ω → ℝ) + B.indicator (1 : Ω → ℝ)) ω} = ∅ := by
          ext ω; by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB] <;> linarith
        rw [hset]; simp [hnot1, hnot2]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_Ioi_Ioo_add_Ico]

/-- Translation invariance of the Choquet integral on bounded measurable functions. -/
theorem choquetIntegral_add_const (ν : ChoquetCapacity Ω) {f : Ω → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ ω, |f ω| ≤ M) (c : ℝ) :
    choquetIntegral ν (fun ω ↦ f ω + c) = choquetIntegral ν f + c := by
  have hm : Measurable fun ω ↦ f ω + c := hf.add measurable_const
  rw [choquetIntegral_eq_measureTheory ν hm, choquetIntegral_eq_measureTheory ν hf,
    _root_.MeasureTheory.choquetIntegral_add_const ν.isMonotoneCapacity hf hfb c,
    ν.map_univ, mul_one]

/-- Positive homogeneity of the Choquet integral for scalars `c ≥ 0`. -/
theorem choquetIntegral_smul_of_nonneg (ν : ChoquetCapacity Ω) {f : Ω → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ ω, |f ω| ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    choquetIntegral ν (fun ω ↦ c * f ω) = c * choquetIntegral ν f := by
  have hm : Measurable fun ω ↦ c * f ω := measurable_const.mul hf
  rw [choquetIntegral_eq_measureTheory ν hm, choquetIntegral_eq_measureTheory ν hf,
    _root_.MeasureTheory.choquetIntegral_smul_of_nonneg ν.isMonotoneCapacity hf hfb hc]

/-- Monotonicity of the Choquet integral for bounded measurable functions `f ≤ g`. -/
theorem choquetIntegral_mono (ν : ChoquetCapacity Ω) {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfb : ∃ M, ∀ ω, |f ω| ≤ M) (hgb : ∃ M, ∀ ω, |g ω| ≤ M)
    (hfg : f ≤ g) : choquetIntegral ν f ≤ choquetIntegral ν g := by
  rw [choquetIntegral_eq_measureTheory ν hf, choquetIntegral_eq_measureTheory ν hg]
  exact _root_.MeasureTheory.choquetIntegral_mono ν.isMonotoneCapacity hf hg hfb hgb hfg

/-- Nonnegativity of the Choquet integral for nonnegative measurable functions. -/
theorem choquetIntegral_nonneg (ν : ChoquetCapacity Ω) {f : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) : 0 ≤ choquetIntegral ν f := by
  rw [choquetIntegral_eq_measureTheory ν hf]
  exact _root_.MeasureTheory.choquetIntegral_nonneg ν.isMonotoneCapacity hf hf0

/-- Uniform `1`-Lipschitz stability of the Choquet integral under `|f ω - g ω| ≤ ε`. -/
theorem abs_choquetIntegral_sub_le (ν : ChoquetCapacity Ω) {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfb : ∃ M, ∀ ω, |f ω| ≤ M) (hgb : ∃ M, ∀ ω, |g ω| ≤ M)
    {ε : ℝ} (hfg : ∀ ω, |f ω - g ω| ≤ ε) :
    |choquetIntegral ν f - choquetIntegral ν g| ≤ ε := by
  rw [choquetIntegral_eq_measureTheory ν hf, choquetIntegral_eq_measureTheory ν hg]
  simpa only [ν.map_univ, mul_one] using
    _root_.MeasureTheory.abs_choquetIntegral_sub_le ν.isMonotoneCapacity hf hg hfb hgb hfg

/-- Asymmetric duality identity: `choquetIntegral ν (-f) = -choquetIntegral ν.dual f`. -/
theorem choquetIntegral_neg_eq_neg_dual (ν : ChoquetCapacity Ω) {f : Ω → ℝ} (hf : Measurable f) :
    choquetIntegral ν (-f) = -choquetIntegral ν.dual f := by
  rw [choquetIntegral_eq_measureTheory ν hf.neg,
    _root_.MeasureTheory.choquetIntegral_def, ν.map_univ]
  have hset : ∀ t : ℝ, {ω : Ω | (-t) ≤ (-f) ω} = ({ω : Ω | t < f ω}ᶜ) := fun t ↦ by
    ext ω; simp [not_lt]
  have h1 : (∫ s in Set.Ioi (0 : ℝ), ν {ω | s ≤ (-f) ω}) =
      - ∫ t in Set.Iic (0 : ℝ), (ν.dual {ω | t < f ω} - 1) := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun s : ℝ ↦ ν {ω | s ≤ (-f) ω})
    rw [neg_zero] at hcomp; rw [← hcomp]
    have hfun : (fun t : ℝ ↦ ν {ω | (-t) ≤ (-f) ω}) =
        fun t ↦ -(ν.dual {ω | t < f ω} - 1) := funext fun t ↦ by
      rw [hset t, ChoquetCapacity.dual_apply]; ring
    rw [hfun, integral_neg]
  have h2 : (∫ s in Set.Iic (0 : ℝ), (ν {ω | s ≤ (-f) ω} - 1)) =
      - ∫ t in Set.Ioi (0 : ℝ), ν.dual {ω | t < f ω} := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ ↦ ν {ω | s ≤ (-f) ω} - 1)
    rw [neg_zero] at hcomp; rw [← hcomp]
    have hfun : (fun t : ℝ ↦ ν {ω | (-t) ≤ (-f) ω} - 1) =
        fun t ↦ - ν.dual {ω | t < f ω} := funext fun t ↦ by
      rw [hset t, ChoquetCapacity.dual_apply]; ring
    rw [hfun, integral_neg]
  rw [h1, h2, choquetIntegral_def]
  ring

/-- On probability measures, `choquetIntegral` agrees with the Bochner integral. -/
theorem choquetIntegral_eq_integral_of_probabilityMeasure (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ ω, |f ω| ≤ M) :
    choquetIntegral (ChoquetCapacity.ofProbabilityMeasure μ) f = ∫ ω, f ω ∂μ := by
  rw [choquetIntegral_eq_measureTheory _ hf]
  exact _root_.MeasureTheory.choquetIntegral_eq_integral_of_measure μ hf hfb

end ChoquetIntegral

private lemma indicator_bdd {Ω : Type*} (A : Set Ω) :
    ∃ M, ∀ ω, |A.indicator (1 : Ω → ℝ) ω| ≤ M :=
  ⟨1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩

/-! ### 5. Comonotonic Additivity and Schmeidler–Lovász Equivalences -/

section SchmeidlerLovasz

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Comonotonic additivity**: for any Choquet capacity `ν` and bounded measurable comonotonic
functions `f, g : Ω → ℝ`, `choquetIntegral ν (f + g) = choquetIntegral ν f + choquetIntegral ν g`.
-/
theorem choquetIntegral_comonotonic_add (ν : ChoquetCapacity Ω) {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfb : ∃ M, ∀ ω, |f ω| ≤ M) (hgb : ∃ M, ∀ ω, |g ω| ≤ M)
    (hcom : AreComonotonic f g) :
    choquetIntegral ν (f + g) = choquetIntegral ν f + choquetIntegral ν g := by
  rw [choquetIntegral_eq_measureTheory ν (hf.add hg),
    choquetIntegral_eq_measureTheory ν hf, choquetIntegral_eq_measureTheory ν hg]
  exact _root_.MeasureTheory.choquetIntegral_add_of_comonotone
    ν.isMonotoneCapacity hf hg hfb hgb hcom

/-- **Schmeidler–Lovász submodularity equivalence**: a Choquet capacity `ν` is submodular
(2-alternating) if and only if `choquetIntegral ν` is subadditive on bounded measurable functions.
-/
theorem lovasz_schmeidler_subadditive_iff_submodular (ν : ChoquetCapacity Ω) :
    IsSubmodularCapacity ν ↔
      ∀ f g : Ω → ℝ, Measurable f → Measurable g →
        (∃ M, ∀ ω, |f ω| ≤ M) → (∃ M, ∀ ω, |g ω| ≤ M) →
        choquetIntegral ν (f + g) ≤ choquetIntegral ν f + choquetIntegral ν g := by
  constructor
  · intro hν f g hf hg hfb hgb
    rw [choquetIntegral_eq_measureTheory ν (hf.add hg),
      choquetIntegral_eq_measureTheory ν hf, choquetIntegral_eq_measureTheory ν hg]
    exact _root_.MeasureTheory.choquetIntegral_add_le hν.toMeasureTheory hf hg hfb hgb
  · intro hsub A B hA hB
    have hle := hsub (A.indicator 1) (B.indicator 1)
      (measurable_const.indicator hA) (measurable_const.indicator hB)
      (indicator_bdd A) (indicator_bdd B)
    simpa only [choquetIntegral_indicator, choquetIntegral_indicator_add_indicator] using hle

/-- **Schmeidler–Lovász supermodularity equivalence**: a Choquet capacity `ν` is supermodular
(2-monotone) if and only if `choquetIntegral ν` is superadditive on bounded measurable functions.
-/
theorem lovasz_schmeidler_superadditive_iff_supermodular (ν : ChoquetCapacity Ω) :
    IsSupermodularCapacity ν ↔
      ∀ f g : Ω → ℝ, Measurable f → Measurable g →
        (∃ M, ∀ ω, |f ω| ≤ M) → (∃ M, ∀ ω, |g ω| ≤ M) →
        choquetIntegral ν f + choquetIntegral ν g ≤ choquetIntegral ν (f + g) := by
  constructor
  · intro hν f g hf hg hfb hgb
    have hdual : IsSubmodularCapacity ν.dual := (isSubmodularCapacity_dual_iff ν).mpr hν
    have hnb1 : ∃ M, ∀ ω, |(-f) ω| ≤ M := by
      rcases hfb with ⟨M, hM⟩; exact ⟨M, fun ω ↦ by simpa using hM ω⟩
    have hnb2 : ∃ M, ∀ ω, |(-g) ω| ≤ M := by
      rcases hgb with ⟨M, hM⟩; exact ⟨M, fun ω ↦ by simpa using hM ω⟩
    have hsub := (lovasz_schmeidler_subadditive_iff_submodular ν.dual).mp hdual (-f) (-g)
      hf.neg hg.neg hnb1 hnb2
    have hfg : -f + -g = -(f + g) := by ext ω; simp; ring
    rw [hfg, choquetIntegral_neg_eq_neg_dual ν.dual (hf.add hg),
      choquetIntegral_neg_eq_neg_dual ν.dual hf,
      choquetIntegral_neg_eq_neg_dual ν.dual hg, ν.dual_dual] at hsub
    linarith
  · intro hsup A B hA hB
    have hge := hsup (A.indicator 1) (B.indicator 1)
      (measurable_const.indicator hA) (measurable_const.indicator hB)
      (indicator_bdd A) (indicator_bdd B)
    simpa only [choquetIntegral_indicator, choquetIntegral_indicator_add_indicator] using hge

end SchmeidlerLovasz

/-! ### 6. Additive Core and Schmeidler's Dual Core Representation -/

section CoreRepresentation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The upper additive core of `ν`: finitely additive probability charges dominated by `ν` on all
measurable sets. -/
def additiveCore (ν : ChoquetCapacity Ω) : Set (BoundedCharge Ω) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1 ∧ ∀ A : Set Ω, MeasurableSet A → μ A ≤ ν A}

/-- Membership characterization for `additiveCore ν`. -/
@[grind =]
theorem mem_additiveCore_iff {ν : ChoquetCapacity Ω} {μ : BoundedCharge Ω} :
    μ ∈ additiveCore ν ↔ 0 ≤ μ ∧ μ Set.univ = 1 ∧ ∀ A : Set Ω, MeasurableSet A → μ A ≤ ν A := by
  rw [additiveCore]; rfl

/-- The lower additive core of `ν`: finitely additive probability charges dominating `ν` on all
measurable sets. -/
def lowerAdditiveCore (ν : ChoquetCapacity Ω) : Set (BoundedCharge Ω) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1 ∧ ∀ A : Set Ω, MeasurableSet A → ν A ≤ μ A}

/-- Membership characterization for `lowerAdditiveCore ν`. -/
@[grind =]
theorem mem_lowerAdditiveCore_iff {ν : ChoquetCapacity Ω} {μ : BoundedCharge Ω} :
    μ ∈ lowerAdditiveCore ν ↔
      0 ≤ μ ∧ μ Set.univ = 1 ∧ ∀ A : Set Ω, MeasurableSet A → ν A ≤ μ A := by
  rw [lowerAdditiveCore]; rfl

/-- Core duality: `μ ∈ lowerAdditiveCore ν ↔ μ ∈ additiveCore ν.dual`. -/
theorem mem_lowerAdditiveCore_iff_mem_additiveCore_dual {ν : ChoquetCapacity Ω}
    {μ : BoundedCharge Ω} :
    μ ∈ lowerAdditiveCore ν ↔ μ ∈ additiveCore ν.dual := by
  simp only [mem_lowerAdditiveCore_iff, mem_additiveCore_iff, ChoquetCapacity.dual_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun h1 ↦ ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · have hc := h Aᶜ hA.compl
    rw [μ.apply_compl hA, h1] at hc
    linarith
  · have hc := h Aᶜ hA.compl
    rw [μ.apply_compl hA, h1, compl_compl] at hc
    linarith

/-- Membership in `additiveCore ν.dual` is equivalent to membership in `lowerAdditiveCore ν`. -/
theorem mem_additiveCore_dual_iff {ν : ChoquetCapacity Ω}
    {μ : BoundedCharge Ω} :
    μ ∈ additiveCore ν.dual ↔ μ ∈ lowerAdditiveCore ν :=
  mem_lowerAdditiveCore_iff_mem_additiveCore_dual.symm

private lemma simpleFunc_bdd (f : _root_.MeasureTheory.SimpleFunc Ω ℝ) : ∃ M, ∀ ω, |f ω| ≤ M := by
  obtain ⟨M, hM⟩ := (f.map norm).exists_forall_le
  exact ⟨M, fun ω ↦ hM ω⟩

private lemma bbm_bdd (f : _root_.MeasureTheory.BoundedBorelMap Ω ℝ) : ∃ M, ∀ ω, |f ω| ≤ M :=
  ⟨‖f‖, fun ω ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ω⟩

private lemma choquetIntegral_dual_neg (ν : ChoquetCapacity Ω)
    (f : _root_.MeasureTheory.BoundedBorelMap Ω ℝ) :
    choquetIntegral ν.dual (⇑(-f)) = -choquetIntegral ν f := by
  change choquetIntegral ν.dual (-⇑f) = -choquetIntegral ν f
  rw [choquetIntegral_neg_eq_neg_dual ν.dual f.measurable, ν.dual_dual]

private lemma simpleFunc_nonneg_integral_le_choquetIntegral (ν : ChoquetCapacity Ω)
    {μ : BoundedCharge Ω} (hμ : μ ∈ additiveCore ν) :
    ∀ n : ℕ, ∀ h : _root_.MeasureTheory.SimpleFunc Ω ℝ, (∀ ω, 0 ≤ h ω) →
      (h.range.filter (0 < ·)).card ≤ n →
      μ.integral (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap h) ≤
        choquetIntegral ν h := by
  intro n
  induction n with
  | zero =>
    intro h hh0 hcard
    have hzero : h = 0 := by
      ext ω; by_contra hne
      have hmem : h ω ∈ h.range.filter (0 < ·) :=
        Finset.mem_filter.mpr ⟨h.mem_range_self ω, lt_of_le_of_ne (hh0 ω) (Ne.symm hne)⟩
      simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at hmem
    subst hzero
    have hmap : PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap
        (0 : _root_.MeasureTheory.SimpleFunc Ω ℝ) = 0 := by ext ω; simp
    rw [hmap, μ.integral_zero]
    exact le_of_eq (choquetIntegral_zero ν).symm
  | succ n ih =>
    intro h hh0 hcard
    by_cases hne : (h.range.filter (0 < ·)).Nonempty
    · let S := h.range.filter (0 < ·)
      let c : ℝ := S.min' hne
      have hc_mem : c ∈ S := Finset.min'_mem S hne
      have hc_pos : 0 < c := (Finset.mem_filter.mp hc_mem).2
      let A : Set Ω := {ω | c ≤ h ω}
      have hA : MeasurableSet A := measurableSet_le measurable_const h.measurable
      let indA : _root_.MeasureTheory.SimpleFunc Ω ℝ :=
        _root_.MeasureTheory.SimpleFunc.piecewise A hA (_root_.MeasureTheory.SimpleFunc.const Ω 1)
          (_root_.MeasureTheory.SimpleFunc.const Ω 0)
      let cIndA : _root_.MeasureTheory.SimpleFunc Ω ℝ := c • indA
      let h' : _root_.MeasureTheory.SimpleFunc Ω ℝ := h - cIndA
      have hA_val : ∀ ω, h ω = 0 ∨ ω ∈ A := fun ω ↦ by
        by_cases hω : ω ∈ A
        · exact Or.inr hω
        · refine Or.inl (le_antisymm ?_ (hh0 ω))
          by_contra hlt
          push Not at hlt
          exact hω (Finset.min'_le S (h ω) (Finset.mem_filter.mpr ⟨h.mem_range_self ω, hlt⟩))
      have hh'_nn : ∀ ω, 0 ≤ h' ω := fun ω ↦ by
        rcases hA_val ω with h0 | hω
        · have hnot : ω ∉ A := fun hm ↦ by simp [A, h0] at hm; linarith
          simp [h', cIndA, indA, h0, hnot]
        · have hc_le : c ≤ h ω := hω
          simpa [h', cIndA, indA, hω] using hc_le
      have hz : ∀ ω, ω ∉ A → h' ω = 0 := fun ω hnot ↦ by
        rcases hA_val ω with h0 | hω
        · simp [h', cIndA, indA, h0, hnot]
        · exact absurd hω hnot
      have hdecomp : h = cIndA + h' := by ext ω; simp [h']
      have hcom : AreComonotonic (⇑cIndA) (⇑h') := fun ω₁ ω₂ ↦ by
        have h1 : cIndA ω₁ = if ω₁ ∈ A then c else 0 := by
          by_cases hω : ω₁ ∈ A <;> simp [cIndA, indA, hω]
        have h2 : cIndA ω₂ = if ω₂ ∈ A then c else 0 := by
          by_cases hω : ω₂ ∈ A <;> simp [cIndA, indA, hω]
        rw [h1, h2]
        by_cases hm1 : ω₁ ∈ A <;> by_cases hm2 : ω₂ ∈ A
        · simp [hm1, hm2]
        · simp only [hm1, hm2, ↓reduceIte, sub_zero, hz ω₂ hm2]
          exact mul_nonneg hc_pos.le (hh'_nn ω₁)
        · simp only [hm1, hm2, ↓reduceIte, zero_sub, hz ω₁ hm1]
          nlinarith [hh'_nn ω₂]
        · simp [hm1, hm2]
      have hcard' : (h'.range.filter (0 < ·)).card ≤ n := by
        let S' := h'.range.filter (0 < ·)
        change S'.card ≤ n
        have hinj : Set.InjOn (fun v : ℝ ↦ v + c) (S' : Set ℝ) := fun x _ y _ hxy ↦ by linarith
        have hmaps : Set.MapsTo (fun v : ℝ ↦ v + c)
            (S' : Set ℝ) ((S.erase c : Finset ℝ) : Set ℝ) := by
          intro v hv
          rw [Finset.mem_coe, Finset.mem_filter] at hv
          rcases _root_.MeasureTheory.SimpleFunc.mem_range.1 hv.1 with ⟨ω, rfl⟩
          have hω : ω ∈ A := by
            by_contra hnot
            rw [hz ω hnot] at hv
            linarith [hv.2]
          have hv_eq : h' ω + c = h ω := by simp [h', cIndA, indA, hω]
          dsimp only
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, hv_eq]
          exact ⟨by linarith [hv.2], h.mem_range_self ω, by linarith [hv.2]⟩
        have hle_card : S'.card ≤ (S.erase c).card := Finset.card_le_card_of_injOn _ hmaps hinj
        have hlt_card : (S.erase c).card < S.card := Finset.card_erase_lt_of_mem hc_mem
        exact Nat.le_of_lt_succ ((hle_card.trans_lt hlt_card).trans_le hcard)
      have ih' := ih h' hh'_nn hcard'
      have hch_eq : choquetIntegral ν h = choquetIntegral ν cIndA + choquetIntegral ν h' := by
        conv_lhs => rw [hdecomp]
        exact choquetIntegral_comonotonic_add ν cIndA.measurable h'.measurable
          (simpleFunc_bdd cIndA) (simpleFunc_bdd h') hcom
      have hcIndA_fun : ⇑cIndA = fun ω ↦ c * (A.indicator (1 : Ω → ℝ) ω) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [cIndA, indA, hω]
      have hch_cIndA : choquetIntegral ν cIndA = c * ν A := by
        have hind_meas : Measurable (A.indicator (1 : Ω → ℝ)) := measurable_const.indicator hA
        rw [hcIndA_fun, choquetIntegral_smul_of_nonneg ν hind_meas
          (indicator_bdd A) hc_pos.le, choquetIntegral_indicator]
      have hμ_eq : μ.integral (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap h) =
          c * μ A + μ.integral (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap h') := by
        have hmap : PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap h =
            PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap cIndA +
              PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap h' := by
          ext ω; simp [hdecomp]
        have hcIndA_map : PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap cIndA =
            c • PaperLib.MeasureTheory.BoundedBorelMap.indicator A hA := by
          ext ω; by_cases hω : ω ∈ A <;> simp [cIndA, indA, hω]
        rw [hmap, μ.integral_add, hcIndA_map, μ.integral_smul, μ.integral_indicator hA]
      have hμA : μ A ≤ ν A := (mem_additiveCore_iff.mp hμ).2.2 A hA
      have hc_le : c * μ A ≤ c * ν A := mul_le_mul_of_nonneg_left hμA hc_pos.le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcard0 : (h.range.filter (0 < ·)).card = 0 := by simp [hne]
      exact ih h hh0 (by omega)

private lemma simpleFunc_integral_le_choquetIntegral (ν : ChoquetCapacity Ω)
    {μ : BoundedCharge Ω} (hμ : μ ∈ additiveCore ν)
    (g : _root_.MeasureTheory.SimpleFunc Ω ℝ) :
    μ.integral (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap g) ≤
      choquetIntegral ν g := by
  let C : ℝ := ‖PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap g‖
  let h : _root_.MeasureTheory.SimpleFunc Ω ℝ := g + _root_.MeasureTheory.SimpleFunc.const Ω C
  have hh0 : ∀ ω, 0 ≤ h ω := fun ω ↦ by
    have hle := (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap g).norm_coe_le_norm ω
    rw [Real.norm_eq_abs, PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap_apply] at hle
    simp only [h, add_apply, _root_.MeasureTheory.SimpleFunc.const_apply]
    linarith [(abs_le.mp hle).1]
  have hle := simpleFunc_nonneg_integral_le_choquetIntegral ν hμ
    (h.range.filter (0 < ·)).card h hh0 le_rfl
  have hch : choquetIntegral ν h = choquetIntegral ν g + C := by
    have hfun : ⇑h = fun ω ↦ g ω + C := rfl
    rw [hfun, choquetIntegral_add_const ν g.measurable (simpleFunc_bdd g) C]
  have hμ_eq : μ.integral (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap h) =
      μ.integral (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap g) + C := by
    have hmap : PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap h =
        PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap g +
          _root_.MeasureTheory.BoundedBorelMap.const C := by
      ext ω; simp [h]
    rw [hmap, μ.integral_add, μ.integral_const, (mem_additiveCore_iff.mp hμ).2.1, mul_one]
  linarith

/-- Any charge `μ` in the additive core of `ν` satisfies `μ.integral f ≤ choquetIntegral ν f`
for all bounded Borel maps `f : BoundedBorelMap Ω ℝ`. -/
theorem integral_le_choquetIntegral_of_mem_additiveCore (ν : ChoquetCapacity Ω)
    {μ : BoundedCharge Ω} (hμ : μ ∈ additiveCore ν)
    (f : _root_.MeasureTheory.BoundedBorelMap Ω ℝ) :
    μ.integral f ≤ choquetIntegral ν f := by
  have hcont_lhs :
      Continuous fun h : _root_.MeasureTheory.BoundedBorelMap Ω ℝ ↦ μ.integral h := by
    have heq : (fun h : _root_.MeasureTheory.BoundedBorelMap Ω ℝ ↦ μ.integral h) = ⇑μ.toDualCLM :=
      funext fun h ↦ μ.integral_def h
    rw [heq]
    exact μ.toDualCLM.continuous
  have hcont_rhs :
      Continuous fun h : _root_.MeasureTheory.BoundedBorelMap Ω ℝ ↦ choquetIntegral ν h := by
    refine ((lipschitzWith_iff_dist_le_mul (K := 1)).mpr fun h₁ h₂ ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_choquetIntegral_sub_le ν h₁.measurable h₂.measurable
      (bbm_bdd h₁) (bbm_bdd h₂) fun ω ↦ by
        simpa [Real.norm_eq_abs] using (h₁ - h₂).norm_coe_le_norm ω
  have hclosed : IsClosed {h : _root_.MeasureTheory.BoundedBorelMap Ω ℝ | μ.integral h ≤
      choquetIntegral ν h} :=
    isClosed_le hcont_lhs hcont_rhs
  have hrange : Set.range (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMapLM (X := Ω)) ⊆
      {h : _root_.MeasureTheory.BoundedBorelMap Ω ℝ | μ.integral h ≤ choquetIntegral ν h} := by
    rintro _ ⟨g, rfl⟩
    simp only [Set.mem_ofPred_eq, PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMapLM_apply]
    have hcoe : ⇑(PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap g) = ⇑g :=
      funext (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap_apply g)
    rw [hcoe]
    exact simpleFunc_integral_le_choquetIntegral ν hμ g
  have hsub := hclosed.closure_subset_iff.mpr hrange
  rw [PaperLib.MeasureTheory.SimpleFunc.denseRange_toBoundedBorelMapLM.closure_range] at hsub
  exact hsub (Set.mem_univ f)

/-- Dual lower-core bound: any charge `μ ∈ lowerAdditiveCore ν` satisfies
`choquetIntegral ν f ≤ μ.integral f` for all `f : BoundedBorelMap Ω ℝ`. -/
theorem choquetIntegral_le_integral_of_mem_lowerAdditiveCore (ν : ChoquetCapacity Ω)
    {μ : BoundedCharge Ω} (hμ : μ ∈ lowerAdditiveCore ν)
    (f : _root_.MeasureTheory.BoundedBorelMap Ω ℝ) :
    choquetIntegral ν f ≤ μ.integral f := by
  have hμ' : μ ∈ additiveCore ν.dual := mem_lowerAdditiveCore_iff_mem_additiveCore_dual.mp hμ
  have hle := integral_le_choquetIntegral_of_mem_additiveCore ν.dual hμ' (-f)
  rw [μ.integral_neg, choquetIntegral_dual_neg] at hle
  linarith

/-- **Schmeidler's core attainment theorem**: if `ν` is a submodular Choquet capacity and
`f : BoundedBorelMap Ω ℝ`, then there exists `μ ∈ additiveCore ν` satisfying
`μ.integral f = choquetIntegral ν f`. -/
theorem exists_mem_additiveCore_integral_eq_choquetIntegral {ν : ChoquetCapacity Ω}
    (hν : IsSubmodularCapacity ν) (f : _root_.MeasureTheory.BoundedBorelMap Ω ℝ) :
    ∃ μ ∈ additiveCore ν, μ.integral f = choquetIntegral ν f := by
  let N : _root_.MeasureTheory.BoundedBorelMap Ω ℝ → ℝ := fun h ↦ choquetIntegral ν h
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ h, N (c • h) = c * N h := fun c hc h ↦ by
    change choquetIntegral ν (fun ω ↦ c * h ω) = c * choquetIntegral ν h
    exact choquetIntegral_smul_of_nonneg ν h.measurable (bbm_bdd h) hc.le
  have hN_add : ∀ h₁ h₂, N (h₁ + h₂) ≤ N h₁ + N h₂ := fun h₁ h₂ ↦ by
    change choquetIntegral ν (⇑h₁ + ⇑h₂) ≤ choquetIntegral ν h₁ + choquetIntegral ν h₂
    exact (lovasz_schmeidler_subadditive_iff_submodular ν).mp hν h₁ h₂ h₁.measurable h₂.measurable
      (bbm_bdd h₁) (bbm_bdd h₂)
  have hN_zero : N 0 = 0 := by
    change choquetIntegral ν (0 : Ω → ℝ) = 0
    exact choquetIntegral_zero ν
  have hH : ∀ c : ℝ, c • f = 0 → c • N f = 0 := fun c hc ↦ by
    rcases smul_eq_zero.mp hc with rfl | hf0
    · simp
    · simp [hf0, hN_zero]
  let p : _root_.MeasureTheory.BoundedBorelMap Ω ℝ →ₗ.[ℝ] ℝ :=
    LinearPMap.mkSpanSingleton' f (N f) hH
  have hp_le : ∀ x : p.domain, p x ≤ N x := fun x ↦ by
    have hx : (x : _root_.MeasureTheory.BoundedBorelMap Ω ℝ) ∈ ℝ ∙ f := by
      simpa only [p, LinearPMap.domain_mkSpanSingleton] using x.2
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, hc⟩
    have hpx : p x = c * N f := by
      have hx' : x = ⟨c • f, by simpa only [p, LinearPMap.domain_mkSpanSingleton] using hc ▸ hx⟩ :=
        Subtype.ext hc.symm
      rw [hx', LinearPMap.mkSpanSingleton'_apply]
      simp
    rw [hpx, ← hc]
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · have hd : 0 < -c := neg_pos.mpr hc_neg
      have h0 : 0 ≤ N f + N (-f) := by
        have hsub := hN_add f (-f)
        rw [add_neg_cancel, hN_zero] at hsub
        exact hsub
      have hneg_smul : c • f = (-c) • (-f) := by ext ω; simp
      rw [hneg_smul, hN_hom (-c) hd (-f)]
      nlinarith
    · simp [hN_zero]
    · exact le_of_eq (hN_hom c hc_pos f).symm
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear p N hN_hom hN_add hp_le
  have hN_le_norm : ∀ h : _root_.MeasureTheory.BoundedBorelMap Ω ℝ, N h ≤ ‖h‖ := fun h ↦ by
    have hle : choquetIntegral ν h ≤ choquetIntegral ν (fun _ ↦ ‖h‖) :=
      choquetIntegral_mono ν h.measurable measurable_const (bbm_bdd h)
        ⟨‖h‖, fun _ ↦ abs_of_nonneg (norm_nonneg h) |>.le⟩
        fun ω ↦ by simpa [Real.norm_eq_abs] using (abs_le.mp (h.norm_coe_le_norm ω)).2
    simpa only [choquetIntegral_const] using hle
  let φ : StrongDual ℝ (_root_.MeasureTheory.BoundedBorelMap Ω ℝ) :=
    g.mkContinuous 1 fun h ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_le]
      refine ⟨?_, (hg_le h).trans (hN_le_norm h)⟩
      have hneg := (hg_le (-h)).trans (hN_le_norm (-h))
      rw [map_neg, norm_neg] at hneg
      linarith
  let μ : BoundedCharge Ω := BoundedCharge.dualEquiv.symm φ
  have hμ_le : ∀ A : Set Ω, MeasurableSet A → μ A ≤ ν A := fun A hA ↦ by
    rw [BoundedCharge.dualEquiv_symm_apply φ hA]
    have hle := hg_le (PaperLib.MeasureTheory.BoundedBorelMap.indicator A hA)
    have hInd_coe : ⇑(PaperLib.MeasureTheory.BoundedBorelMap.indicator A hA) = A.indicator 1 :=
      funext (PaperLib.MeasureTheory.BoundedBorelMap.indicator_apply A hA)
    have hNind : N (PaperLib.MeasureTheory.BoundedBorelMap.indicator A hA) = ν A := by
      dsimp only [N]; rw [hInd_coe, choquetIntegral_indicator]
    simpa only [φ, LinearMap.mkContinuous_apply, hNind] using hle
  have hμ_nonneg : 0 ≤ μ := by
    rw [BoundedCharge.nonneg_iff]
    intro A hA
    have hneg_le : -μ A ≤ 0 := by
      rw [BoundedCharge.dualEquiv_symm_apply φ hA]
      have hle := hg_le (-PaperLib.MeasureTheory.BoundedBorelMap.indicator A hA)
      have hNegInd : ⇑(-PaperLib.MeasureTheory.BoundedBorelMap.indicator A hA) =
          -(A.indicator (1 : Ω → ℝ)) := by
        ext ω; simp [PaperLib.MeasureTheory.BoundedBorelMap.indicator_apply]
      have hN_le : N (-PaperLib.MeasureTheory.BoundedBorelMap.indicator A hA) ≤ 0 := by
        dsimp only [N]
        rw [hNegInd, ← choquetIntegral_zero ν]
        exact choquetIntegral_mono ν (measurable_const.indicator hA).neg measurable_const
          ⟨1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩ ⟨0, fun _ ↦ by simp⟩ fun ω ↦ by
            by_cases hω : ω ∈ A <;> simp [hω]
      have hφ_neg : -φ (PaperLib.MeasureTheory.BoundedBorelMap.indicator A hA) =
          g (-PaperLib.MeasureTheory.BoundedBorelMap.indicator A hA) := by simp [φ, map_neg]
      rw [hφ_neg]
      exact hle.trans hN_le
    linarith
  have hμ_univ : μ Set.univ = 1 := by
    refine le_antisymm ?_ ?_
    · simpa only [ν.map_univ] using hμ_le Set.univ MeasurableSet.univ
    · have hle :=
        hg_le (-PaperLib.MeasureTheory.BoundedBorelMap.indicator Set.univ MeasurableSet.univ)
      have hNegUniv : ⇑(-PaperLib.MeasureTheory.BoundedBorelMap.indicator
          (Set.univ : Set Ω) MeasurableSet.univ) = fun _ ↦ (-1 : ℝ) := by
        ext ω
        rw [_root_.MeasureTheory.BoundedBorelMap.neg_apply,
          PaperLib.MeasureTheory.BoundedBorelMap.indicator_apply]
        simp
      have hN_univ :
          N (-PaperLib.MeasureTheory.BoundedBorelMap.indicator Set.univ MeasurableSet.univ) =
            -1 := by
        dsimp only [N]; rw [hNegUniv, choquetIntegral_const]
      have hφ_neg : -μ Set.univ =
          g (-PaperLib.MeasureTheory.BoundedBorelMap.indicator Set.univ MeasurableSet.univ) := by
        rw [BoundedCharge.dualEquiv_symm_apply φ MeasurableSet.univ]
        simp [φ, map_neg]
      linarith
  refine ⟨μ, mem_additiveCore_iff.mpr ⟨hμ_nonneg, hμ_univ, hμ_le⟩, ?_⟩
  rw [← BoundedCharge.dualEquiv_apply μ f]
  have hgf : g f = N f := by
    have hf_mem : f ∈ p.domain := by
      rw [LinearPMap.domain_mkSpanSingleton]
      exact Submodule.mem_span_singleton_self f
    simpa only [p, LinearPMap.mkSpanSingleton'_apply_self] using hg_ext ⟨f, hf_mem⟩
  change (BoundedCharge.dualEquiv (BoundedCharge.dualEquiv.symm φ)) f = N f
  rw [BoundedCharge.dualEquiv.apply_symm_apply φ]
  exact hgf

/-- Dual attainment for supermodular capacities: if `ν` is supermodular and
`f : BoundedBorelMap Ω ℝ`, then there exists `μ ∈ lowerAdditiveCore ν` attaining
`μ.integral f = choquetIntegral ν f`. -/
theorem exists_mem_lowerAdditiveCore_integral_eq_choquetIntegral {ν : ChoquetCapacity Ω}
    (hν : IsSupermodularCapacity ν) (f : _root_.MeasureTheory.BoundedBorelMap Ω ℝ) :
    ∃ μ ∈ lowerAdditiveCore ν, μ.integral f = choquetIntegral ν f := by
  have hdual : IsSubmodularCapacity ν.dual := (isSubmodularCapacity_dual_iff ν).mpr hν
  obtain ⟨μ, hμ, heq⟩ := exists_mem_additiveCore_integral_eq_choquetIntegral hdual (-f)
  refine ⟨μ, mem_lowerAdditiveCore_iff_mem_additiveCore_dual.mpr hμ, ?_⟩
  rw [μ.integral_neg, choquetIntegral_dual_neg] at heq
  linarith

/-- Every submodular Choquet capacity has nonempty upper additive core. -/
theorem nonempty_additiveCore_of_isSubmodularCapacity {ν : ChoquetCapacity Ω}
    (hν : IsSubmodularCapacity ν) : (additiveCore ν).Nonempty := by
  obtain ⟨μ, hμ, _⟩ := exists_mem_additiveCore_integral_eq_choquetIntegral hν 0
  exact ⟨μ, hμ⟩

/-- Every supermodular Choquet capacity has nonempty lower additive core. -/
theorem nonempty_lowerAdditiveCore_of_isSupermodularCapacity {ν : ChoquetCapacity Ω}
    (hν : IsSupermodularCapacity ν) : (lowerAdditiveCore ν).Nonempty := by
  obtain ⟨μ, hμ, _⟩ := exists_mem_lowerAdditiveCore_integral_eq_choquetIntegral hν 0
  exact ⟨μ, hμ⟩

/-- **Schmeidler's core representation theorem** (submodular case): for a submodular Choquet
capacity `ν` and `f : BoundedBorelMap Ω ℝ`,
`choquetIntegral ν f = sSup ((fun μ : BoundedCharge Ω ↦ μ.integral f) '' additiveCore ν)`. -/
theorem choquetIntegral_eq_sup_core_additive {ν : ChoquetCapacity Ω}
    (hν : IsSubmodularCapacity ν) (f : _root_.MeasureTheory.BoundedBorelMap Ω ℝ) :
    choquetIntegral ν f =
      sSup ((fun μ : BoundedCharge Ω ↦ μ.integral f) '' additiveCore ν) := by
  obtain ⟨μ₀, hμ₀, heq⟩ := exists_mem_additiveCore_integral_eq_choquetIntegral hν f
  have hbdd : BddAbove ((fun μ : BoundedCharge Ω ↦ μ.integral f) '' additiveCore ν) :=
    ⟨choquetIntegral ν f, by
      rintro _ ⟨μ, hμ, rfl⟩
      exact integral_le_choquetIntegral_of_mem_additiveCore ν hμ f⟩
  refine le_antisymm ?_ (csSup_le ⟨μ₀.integral f, μ₀, hμ₀, rfl⟩ ?_)
  · exact heq ▸ le_csSup hbdd ⟨μ₀, hμ₀, rfl⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact integral_le_choquetIntegral_of_mem_additiveCore ν hμ f

private lemma set_of_exists_bbm_eq {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖f ω‖ ≤ M) (C : Set (BoundedCharge Ω)) :
    let F₀ := _root_.MeasureTheory.BoundedBorelMap.ofFunction f hf hb
    {x : ℝ | ∃ μ ∈ C, ∃ F : _root_.MeasureTheory.BoundedBorelMap Ω ℝ,
      (F : Ω → ℝ) = f ∧ μ.integral F = x} =
      (fun μ : BoundedCharge Ω ↦ μ.integral F₀) '' C := by
  intro F₀
  have hF₀ : (F₀ : Ω → ℝ) = f :=
    funext (_root_.MeasureTheory.BoundedBorelMap.ofFunction_apply f hf hb)
  ext x
  constructor
  · rintro ⟨μ, hμ, F, hF, rfl⟩
    refine ⟨μ, hμ, congrArg μ.integral (_root_.MeasureTheory.BoundedBorelMap.ext fun ω ↦ ?_)⟩
    simpa [hF₀] using (congrFun hF ω).symm
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨μ, hμ, F₀, hF₀, rfl⟩

omit [MeasurableSpace Ω] in
private lemma bdd_norm_of_bdd_abs {f : Ω → ℝ} (hfb : ∃ M, ∀ ω, |f ω| ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖f ω‖ ≤ M := by
  rcases hfb with ⟨M, hM⟩
  exact ⟨max M 0, le_max_right _ _, fun ω ↦ by
    rw [Real.norm_eq_abs]; exact (hM ω).trans (le_max_left _ _)⟩

/-- Companion bounded-measurable formulation of Schmeidler's core representation theorem for
submodular capacities. -/
theorem choquetIntegral_eq_sup_core_additive_of_measurable {ν : ChoquetCapacity Ω}
    (hν : IsSubmodularCapacity ν) {f : Ω → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ ω, |f ω| ≤ M) :
    choquetIntegral ν f =
      sSup {x : ℝ | ∃ μ ∈ additiveCore ν, ∃ F : _root_.MeasureTheory.BoundedBorelMap Ω ℝ,
        (F : Ω → ℝ) = f ∧ μ.integral F = x} := by
  let hb := bdd_norm_of_bdd_abs hfb
  let F₀ := _root_.MeasureTheory.BoundedBorelMap.ofFunction f hf hb
  have hF₀ : (F₀ : Ω → ℝ) = f :=
    funext (_root_.MeasureTheory.BoundedBorelMap.ofFunction_apply f hf hb)
  rw [set_of_exists_bbm_eq hf hb (additiveCore ν)]
  conv_lhs => rw [← hF₀]
  exact choquetIntegral_eq_sup_core_additive hν F₀

/-- **Schmeidler's lower-core representation theorem** (supermodular case): for a supermodular
Choquet capacity `ν` and `f : BoundedBorelMap Ω ℝ`,
`choquetIntegral ν f = sInf ((fun μ : BoundedCharge Ω ↦ μ.integral f) '' lowerAdditiveCore ν)`. -/
theorem choquetIntegral_eq_inf_lowerCore_additive {ν : ChoquetCapacity Ω}
    (hν : IsSupermodularCapacity ν) (f : _root_.MeasureTheory.BoundedBorelMap Ω ℝ) :
    choquetIntegral ν f =
      sInf ((fun μ : BoundedCharge Ω ↦ μ.integral f) '' lowerAdditiveCore ν) := by
  obtain ⟨μ₀, hμ₀, heq⟩ := exists_mem_lowerAdditiveCore_integral_eq_choquetIntegral hν f
  have hbdd : BddBelow
      ((fun μ : BoundedCharge Ω ↦ μ.integral f) '' lowerAdditiveCore ν) :=
    ⟨choquetIntegral ν f, by
      rintro _ ⟨μ, hμ, rfl⟩
      exact choquetIntegral_le_integral_of_mem_lowerAdditiveCore ν hμ f⟩
  refine le_antisymm (le_csInf ⟨μ₀.integral f, μ₀, hμ₀, rfl⟩ ?_) ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    exact choquetIntegral_le_integral_of_mem_lowerAdditiveCore ν hμ f
  · exact heq ▸ csInf_le hbdd ⟨μ₀, hμ₀, rfl⟩

/-- Companion bounded-measurable formulation of Schmeidler's lower-core representation theorem for
supermodular capacities. -/
theorem choquetIntegral_eq_inf_lowerCore_additive_of_measurable {ν : ChoquetCapacity Ω}
    (hν : IsSupermodularCapacity ν) {f : Ω → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ ω, |f ω| ≤ M) :
    choquetIntegral ν f =
      sInf {x : ℝ | ∃ μ ∈ lowerAdditiveCore ν, ∃ F : _root_.MeasureTheory.BoundedBorelMap Ω ℝ,
        (F : Ω → ℝ) = f ∧ μ.integral F = x} := by
  let hb := bdd_norm_of_bdd_abs hfb
  let F₀ := _root_.MeasureTheory.BoundedBorelMap.ofFunction f hf hb
  have hF₀ : (F₀ : Ω → ℝ) = f :=
    funext (_root_.MeasureTheory.BoundedBorelMap.ofFunction_apply f hf hb)
  rw [set_of_exists_bbm_eq hf hb (lowerAdditiveCore ν)]
  conv_lhs => rw [← hF₀]
  exact choquetIntegral_eq_inf_lowerCore_additive hν F₀

end CoreRepresentation

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma bool_subset_cases (A : Set Bool) :
    A = ∅ ∨ A = {false} ∨ A = {true} ∨ A = Set.univ := by
  by_cases hf : false ∈ A <;> by_cases ht : true ∈ A
  · exact Or.inr (Or.inr (Or.inr (by ext b; cases b <;> simp [hf, ht])))
  · exact Or.inr (Or.inl (by ext b; cases b <;> simp [hf, ht]))
  · exact Or.inr (Or.inr (Or.inl (by ext b; cases b <;> simp [hf, ht])))
  · exact Or.inl (by ext b; cases b <;> simp [hf, ht])

/-- Symmetric `3 / 4`-capacity on `Bool`: `∅ ↦ 0`, singletons `↦ 3 / 4`, `Set.univ ↦ 1`. -/
def boolSymmetricCapacity : ChoquetCapacity Bool where
  toFun A := @ite ℝ (A = ∅) (Classical.propDecidable _) 0
    (@ite ℝ (A = Set.univ) (Classical.propDecidable _) 1 (3 / 4 : ℝ))
  map_empty' := by simp
  map_univ' := by
    have hne : (Set.univ : Set Bool) ≠ ∅ := Set.univ_nonempty.ne_empty
    split_ifs <;> simp_all
  mono' A B _ _ hAB := by
    rcases bool_subset_cases A with rfl | rfl | rfl | rfl <;>
      rcases bool_subset_cases B with rfl | rfl | rfl | rfl <;>
      simp_all [Set.subset_def] <;> split_ifs <;> simp_all [Set.ext_iff] <;> norm_num

/-- Evaluation formula for `boolSymmetricCapacity`. -/
theorem boolSymmetricCapacity_apply (A : Set Bool) :
    boolSymmetricCapacity A =
      @ite ℝ (A = ∅) (Classical.propDecidable _) 0
        (@ite ℝ (A = Set.univ) (Classical.propDecidable _) 1 (3 / 4 : ℝ)) := by
  rw [boolSymmetricCapacity]
  rfl

private lemma boolSymmetricCapacity_of_ne {A : Set Bool} (h0 : A ≠ ∅) (hu : A ≠ Set.univ) :
    boolSymmetricCapacity A = 3 / 4 := by
  rw [boolSymmetricCapacity_apply]
  split_ifs <;> simp_all

private lemma boolSymmetricCapacity_singleton (b : Bool) :
    boolSymmetricCapacity {b} = 3 / 4 :=
  boolSymmetricCapacity_of_ne (Set.singleton_ne_empty b) fun h ↦ by
    have : (!b) ∈ ({b} : Set Bool) := h ▸ Set.mem_univ (!b)
    cases b <;> simp at this

/-- The symmetric `3 / 4`-capacity on `Bool` is submodular. -/
theorem isSubmodularCapacity_boolSymmetricCapacity :
    IsSubmodularCapacity boolSymmetricCapacity := by
  intro A B _ _
  have hpair (b₁ b₂ : Bool) (hne : b₁ ≠ b₂) :
      ({b₁} ∪ {b₂} : Set Bool) = Set.univ ∧ ({b₁} ∩ {b₂} : Set Bool) = ∅ :=
    ⟨by ext b; cases b <;> cases b₁ <;> cases b₂ <;> simp_all,
     by ext b; cases b <;> cases b₁ <;> cases b₂ <;> simp_all⟩
  rcases bool_subset_cases A with rfl | rfl | rfl | rfl
  · rw [Set.empty_union, Set.empty_inter, add_comm]
  · rcases bool_subset_cases B with rfl | rfl | rfl | rfl
    · rw [Set.union_empty, Set.inter_empty]
    · rw [Set.union_self, Set.inter_self]
    · obtain ⟨hu, hi⟩ := hpair false true Bool.false_ne_true
      rw [hu, hi, boolSymmetricCapacity.map_univ, boolSymmetricCapacity.map_empty,
        boolSymmetricCapacity_singleton, boolSymmetricCapacity_singleton]; norm_num
    · rw [Set.union_univ, Set.inter_univ, add_comm]
  · rcases bool_subset_cases B with rfl | rfl | rfl | rfl
    · rw [Set.union_empty, Set.inter_empty]
    · obtain ⟨hu, hi⟩ := hpair true false Bool.false_ne_true.symm
      rw [hu, hi, boolSymmetricCapacity.map_univ, boolSymmetricCapacity.map_empty,
        boolSymmetricCapacity_singleton, boolSymmetricCapacity_singleton]; norm_num
    · rw [Set.union_self, Set.inter_self]
    · rw [Set.union_univ, Set.inter_univ, add_comm]
  · rw [Set.univ_union, Set.univ_inter]

/-- The symmetric `3 / 4`-capacity on `Bool` is not supermodular. -/
theorem not_isSupermodularCapacity_boolSymmetricCapacity :
    ¬ IsSupermodularCapacity boolSymmetricCapacity := by
  intro hsup
  have h := hsup (measurableSet_singleton false) (measurableSet_singleton true)
  have hu : ({false} ∪ {true} : Set Bool) = Set.univ := by ext b; cases b <;> simp
  have hi : ({false} ∩ {true} : Set Bool) = ∅ := by ext b; cases b <;> simp
  rw [hu, hi, boolSymmetricCapacity.map_univ, boolSymmetricCapacity.map_empty,
    boolSymmetricCapacity_singleton, boolSymmetricCapacity_singleton] at h
  norm_num at h

/-- Strict submodular, non-supermodular capacity witness on `Bool` with explicit core attainment. -/
theorem exists_strict_submodular_not_supermodular_bool :
    ∃ (ν : ChoquetCapacity Bool) (f : _root_.MeasureTheory.BoundedBorelMap Bool ℝ)
      (μ : BoundedCharge Bool),
      IsSubmodularCapacity ν ∧ ¬ IsSupermodularCapacity ν ∧
        μ ∈ additiveCore ν ∧ μ.integral f = choquetIntegral ν f := by
  let ν : ChoquetCapacity Bool := boolSymmetricCapacity
  let fFun : Bool → ℝ := fun b ↦ if b then 1 else 2
  let f : _root_.MeasureTheory.BoundedBorelMap Bool ℝ :=
    _root_.MeasureTheory.BoundedBorelMap.ofFunction fFun (measurable_of_finite fFun)
      ⟨2, by norm_num, fun b ↦ by cases b <;> norm_num [fFun]⟩
  let μ : BoundedCharge Bool :=
    (3 / 4 : ℝ) • BoundedCharge.dirac false + (1 / 4 : ℝ) • BoundedCharge.dirac true
  have hμ0 : 0 ≤ μ := by
    rw [BoundedCharge.nonneg_iff]
    intro A _
    have h1 := BoundedCharge.nonneg_apply (BoundedCharge.dirac_nonneg false) A
    have h2 := BoundedCharge.nonneg_apply (BoundedCharge.dirac_nonneg true) A
    simp only [μ, add_apply, smul_apply, smul_eq_mul]
    nlinarith
  have hμ1 : μ Set.univ = 1 := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul]
    rw [BoundedCharge.dirac_apply_of_mem false MeasurableSet.univ (Set.mem_univ _),
      BoundedCharge.dirac_apply_of_mem true MeasurableSet.univ (Set.mem_univ _)]
    norm_num
  have hμ_le : ∀ A : Set Bool, MeasurableSet A → μ A ≤ ν A := fun A hA ↦ by
    rcases bool_subset_cases A with rfl | rfl | rfl | rfl
    · rw [μ.apply_empty, ν.map_empty]
    · rw [show ν {false} = 3 / 4 from boolSymmetricCapacity_singleton false]
      simp only [μ, add_apply, smul_apply, smul_eq_mul,
        BoundedCharge.dirac_apply_of_mem false hA (Set.mem_singleton false),
        BoundedCharge.dirac_apply_of_notMem true
          (Set.mem_singleton_iff.not.mpr Bool.false_ne_true.symm)]
      norm_num
    · rw [show ν {true} = 3 / 4 from boolSymmetricCapacity_singleton true]
      simp only [μ, add_apply, smul_apply, smul_eq_mul,
        BoundedCharge.dirac_apply_of_notMem false
          (Set.mem_singleton_iff.not.mpr Bool.false_ne_true),
        BoundedCharge.dirac_apply_of_mem true hA (Set.mem_singleton true)]
      norm_num
    · rw [hμ1, ν.map_univ]
  have hff : f false = 2 := by
    rw [_root_.MeasureTheory.BoundedBorelMap.ofFunction_apply]; simp [fFun]
  have hft : f true = 1 := by
    rw [_root_.MeasureTheory.BoundedBorelMap.ofFunction_apply]; simp [fFun]
  have hμ_int : μ.integral f = 7 / 4 := by
    simp only [μ, BoundedCharge.add_integral,
      BoundedCharge.smul_integral, BoundedCharge.integral_dirac]
    rw [hff, hft]; norm_num
  have hch : choquetIntegral ν f = 7 / 4 := by
    have hnn : ∀ b : Bool, 0 ≤ f b := fun b ↦ by cases b <;> simp [hff, hft]
    rw [choquetIntegral_eq_integral_Ioi_of_nonneg ν hnn]
    have hfun : EqOn (fun t : ℝ ↦ ν {b | t < f b})
        (fun t ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t +
          (Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ (3 / 4 : ℝ)) t) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      by_cases ht1 : t < 1
      · have hset : {b : Bool | t < f b} = Set.univ := by
          ext b; cases b <;> simp [hff, hft] <;> linarith [ht.le]
        have hnot2 : t ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ absurd h.1 (not_le_of_gt ht1)
        rw [hset, ν.map_univ]
        simp [Set.mem_Ioo.mpr ⟨ht, ht1⟩, hnot2]
      · have h1le : 1 ≤ t := le_of_not_gt ht1
        have hnot1 : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ absurd h.2 ht1
        by_cases ht2 : t < 2
        · have hset : {b : Bool | t < f b} = {false} := by
            ext b; cases b <;> simp [hff, hft, ht2, h1le]
          rw [hset, show ν {false} = 3 / 4 from boolSymmetricCapacity_singleton false]
          simp [hnot1, Set.mem_Ico.mpr ⟨h1le, ht2⟩]
        · have hnot2 : t ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ absurd h.2 ht2
          have hset : {b : Bool | t < f b} = ∅ := by
            ext b; cases b <;> simp [hff, hft] <;> linarith
          rw [hset, ν.map_empty]
          simp [hnot1, hnot2]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_Ioi_Ioo_add_Ico]
    norm_num
  exact ⟨ν, f, μ, isSubmodularCapacity_boolSymmetricCapacity,
    not_isSupermodularCapacity_boolSymmetricCapacity,
    mem_additiveCore_iff.mpr ⟨hμ0, hμ1, hμ_le⟩, by rw [hμ_int, hch]⟩

/-- Strict supermodular, non-submodular conjugate capacity witness on `Bool` with explicit lower
core attainment. -/
theorem exists_strict_supermodular_not_submodular_bool :
    ∃ (ν : ChoquetCapacity Bool) (f : _root_.MeasureTheory.BoundedBorelMap Bool ℝ)
      (μ : BoundedCharge Bool),
      IsSupermodularCapacity ν ∧ ¬ IsSubmodularCapacity ν ∧
        μ ∈ lowerAdditiveCore ν ∧ μ.integral f = choquetIntegral ν f := by
  obtain ⟨ν₀, f₀, μ, hsub, hnsup, hcore, heq⟩ := exists_strict_submodular_not_supermodular_bool
  refine ⟨ν₀.dual, -f₀, μ, (isSupermodularCapacity_dual_iff ν₀).mpr hsub, ?_, ?_, ?_⟩
  · rwa [isSubmodularCapacity_dual_iff ν₀]
  · simpa only [mem_lowerAdditiveCore_iff_mem_additiveCore_dual, ChoquetCapacity.dual_dual]
      using hcore
  · rw [μ.integral_neg, choquetIntegral_dual_neg, heq]

/-- Monotone capacity on `Fin 3` that is neither submodular nor supermodular. -/
def fin3NonModCapacity : ChoquetCapacity (Fin 3) where
  toFun A :=
    max (@ite ℝ ((1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A) (Classical.propDecidable _) 1 0)
      (max (@ite ℝ ((0 : Fin 3) ∈ A) (Classical.propDecidable _) (1 / 2) 0)
        (@ite ℝ ((1 : Fin 3) ∈ A) (Classical.propDecidable _) (1 / 4) 0))
  map_empty' := by classical simp
  map_univ' := by classical norm_num
  mono' A B _ _ hAB := by
    classical
    refine max_le_max ?_ (max_le_max ?_ ?_)
    · by_cases hA : (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A
      · have hB : (1 : Fin 3) ∈ B ∧ (2 : Fin 3) ∈ B := ⟨hAB hA.1, hAB hA.2⟩
        simp [hA, hB]
      · split_ifs <;> norm_num
    · by_cases hA : (0 : Fin 3) ∈ A
      · have hB : (0 : Fin 3) ∈ B := hAB hA
        simp [hA, hB]
      · split_ifs <;> norm_num
    · by_cases hA : (1 : Fin 3) ∈ A
      · have hB : (1 : Fin 3) ∈ B := hAB hA
        simp [hA, hB]
      · split_ifs <;> norm_num

/-- Evaluation formula for `fin3NonModCapacity`. -/
theorem fin3NonModCapacity_apply (A : Set (Fin 3)) :
    fin3NonModCapacity A =
      max (@ite ℝ ((1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A) (Classical.propDecidable _) 1 0)
        (max (@ite ℝ ((0 : Fin 3) ∈ A) (Classical.propDecidable _) (1 / 2) 0)
          (@ite ℝ ((1 : Fin 3) ∈ A) (Classical.propDecidable _) (1 / 4) 0)) := by
  rw [fin3NonModCapacity]
  rfl

private lemma fin3NonModCapacity_pair12 : fin3NonModCapacity ({1, 2} : Set (Fin 3)) = 1 := by
  classical
  have h12 : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) ∧ (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by simp
  have h0 : (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3)) := by simp
  simp only [fin3NonModCapacity_apply, h12, h0, ↓reduceIte]; norm_num

private lemma fin3NonModCapacity_singleton1 : fin3NonModCapacity ({1} : Set (Fin 3)) = 1 / 4 := by
  classical
  have h2 : (2 : Fin 3) ∉ ({1} : Set (Fin 3)) := by simp
  have h0 : (0 : Fin 3) ∉ ({1} : Set (Fin 3)) := by simp
  have h1 : (1 : Fin 3) ∈ ({1} : Set (Fin 3)) := by simp
  simp only [fin3NonModCapacity_apply, h2, and_false, h0, h1, ↓reduceIte]; norm_num

private lemma fin3NonModCapacity_singleton2 : fin3NonModCapacity ({2} : Set (Fin 3)) = 0 := by
  classical
  have h0 : (0 : Fin 3) ∉ ({2} : Set (Fin 3)) := by simp
  have h1 : (1 : Fin 3) ∉ ({2} : Set (Fin 3)) := by simp
  simp only [fin3NonModCapacity_apply, h1, false_and, h0, ↓reduceIte]; norm_num

private lemma fin3NonModCapacity_pair01 : fin3NonModCapacity ({0, 1} : Set (Fin 3)) = 1 / 2 := by
  classical
  have h2 : (2 : Fin 3) ∉ ({0, 1} : Set (Fin 3)) := by simp
  have h0 : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  have h1 : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  simp only [fin3NonModCapacity_apply, h2, and_false, h0, h1, ↓reduceIte]; norm_num

private lemma fin3NonModCapacity_singleton0 : fin3NonModCapacity ({0} : Set (Fin 3)) = 1 / 2 := by
  classical
  have h0 : (0 : Fin 3) ∈ ({0} : Set (Fin 3)) := by simp
  have h1 : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by simp
  simp only [fin3NonModCapacity_apply, h1, false_and, h0, ↓reduceIte]; norm_num

/-- Witness of a normalized monotone capacity on `Fin 3` that is neither submodular nor
supermodular. -/
theorem exists_monotone_neither_submodular_nor_supermodular_fin3 :
    ∃ ν : ChoquetCapacity (Fin 3), ¬ IsSubmodularCapacity ν ∧ ¬ IsSupermodularCapacity ν := by
  refine ⟨fin3NonModCapacity, ?_, ?_⟩
  · intro hsub
    have h := hsub (measurableSet_singleton (1 : Fin 3)) (measurableSet_singleton (2 : Fin 3))
    have hu : ({1} ∪ {2} : Set (Fin 3)) = {1, 2} := rfl
    have hi : ({1} ∩ {2} : Set (Fin 3)) = ∅ := by ext i; fin_cases i <;> simp
    rw [hu, hi, fin3NonModCapacity_pair12, fin3NonModCapacity.map_empty,
      fin3NonModCapacity_singleton1, fin3NonModCapacity_singleton2] at h
    norm_num at h
  · intro hsup
    have h := hsup (measurableSet_singleton (0 : Fin 3)) (measurableSet_singleton (1 : Fin 3))
    have hu : ({0} ∪ {1} : Set (Fin 3)) = {0, 1} := rfl
    have hi : ({0} ∩ {1} : Set (Fin 3)) = ∅ := by ext i; fin_cases i <;> simp
    rw [hu, hi, fin3NonModCapacity_pair01, fin3NonModCapacity.map_empty,
      fin3NonModCapacity_singleton0, fin3NonModCapacity_singleton1] at h
    norm_num at h

end Witnesses

end PaperLib.MeasureTheory.CapacitySelection

end
