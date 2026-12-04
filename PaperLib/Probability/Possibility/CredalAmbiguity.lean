module

public import PaperLib.Probability.Decision.PossibilityMeasure.Basic
public import PaperLib.Probability.Decision.PossibilityMeasure.CredalSet
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Unit Possibility Distributions, Credal Ambiguity Envelopes, and Level-Cut Duality

This module develops the credal ambiguity theory of unit-valued and attained-mode normal
possibility distributions over general types and measurable spaces, building directly on
`PaperLib.ProbabilityTheory.possibilityMeasure`, `PaperLib.ProbabilityTheory.necessityMeasure`,
`PaperLib.ProbabilityTheory.closedPlausibilityCut`, and
`PaperLib.ProbabilityTheory.possibilityCredalSet` from
`PaperLib.Probability.Decision.PossibilityMeasure` together with
`PaperLib.Probability.ProbabilityMassFunction.Basic`:

1. **Unit and normal unit possibility distributions**:
   `ProbabilityTheory.IsUnitPossibilityDist`, `ProbabilityTheory.IsNormalUnitPossibilityDist`,
   dot-notation possibility/necessity calculus lemmas, and the closed-cut necessity lower bound
   `ProbabilityTheory.le_necessityMeasure_closedPlausibilityCut`.
2. **Credal ambiguity duality, exact envelopes, and closed-cut characterization**:
   necessity characterization `ProbabilityTheory.mem_possibilityCredalSet_iff_necessityMeasure_le`,
   two-sided bracketing `ProbabilityTheory.necessityMeasure_le_measureReal_le_possibilityMeasure`,
   Singleton-free Dirac nonemptiness `ProbabilityTheory.dirac_mem_possibilityCredalSet_of_isUnit`,
   convex mixture closure `ProbabilityTheory.convex_mix_mem_possibilityCredalSet`, exact upper and
   lower probability envelopes `ProbabilityTheory.sSup_measureReal_possibilityCredalSet` and
   `ProbabilityTheory.sInf_measureReal_possibilityCredalSet`, and closed-cut characterizations
   `ProbabilityTheory.mem_possibilityCredalSet_iff_forall_closedPlausibilityCut` and
   `ProbabilityTheory.mem_possibilityCredalSet_iff_support_and_Ioc_closedPlausibilityCut`.
3. **Finite-space discrete simplex bridge and witnesses**:
   `ProbabilityTheory.discreteConsistentProb`, equivalence with `possibilityCredalSet` via
   `IsProbDist.toPMF.toMeasure`, and concrete positive/negative witnesses on `Bool` and `Fin 3`.

## Main declarations

- `ProbabilityTheory.IsUnitPossibilityDist`, `ProbabilityTheory.IsNormalUnitPossibilityDist`,
  `ProbabilityTheory.le_necessityMeasure_closedPlausibilityCut`.
- `ProbabilityTheory.mem_possibilityCredalSet_iff_necessityMeasure_le`,
  `ProbabilityTheory.necessityMeasure_le_measureReal_le_possibilityMeasure`,
  `ProbabilityTheory.dirac_mem_possibilityCredalSet_of_isUnit`,
  `ProbabilityTheory.possibilityCredalSet_nonempty`,
  `ProbabilityTheory.convex_mix_mem_possibilityCredalSet`,
  `ProbabilityTheory.sSup_measureReal_possibilityCredalSet`,
  `ProbabilityTheory.sInf_measureReal_possibilityCredalSet`,
  `ProbabilityTheory.mem_possibilityCredalSet_iff_forall_closedPlausibilityCut`,
  `ProbabilityTheory.mem_possibilityCredalSet_iff_forall_closedPlausibilityCut_of_measurable`,
  `ProbabilityTheory.mem_possibilityCredalSet_iff_support_and_Ioc_closedPlausibilityCut`.
- `ProbabilityTheory.discreteConsistentProb`,
  `ProbabilityTheory.toMeasure_toPMF_mem_possibilityCredalSet_iff`.
- `ProbabilityTheory.exists_isNormalUnitPossibilityDist_bool`,
  `ProbabilityTheory.exists_not_isNormalUnitPossibilityDist_bool`,
  `ProbabilityTheory.exists_mem_and_not_mem_discreteConsistentProb_fin3`.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Unit Possibility Distributions and Possibility/Necessity Calculus -/

section PossibilityMeasures

variable {Ω : Type*}

/-- A real-valued function `π : Ω → ℝ` is a *unit possibility distribution* if all of its values
lie in the unit interval `[0, 1]`. -/
def IsUnitPossibilityDist (π : Ω → ℝ) : Prop :=
  ∀ u : Ω, π u ∈ Set.Icc (0 : ℝ) 1

/-- Definitional equality for `ProbabilityTheory.IsUnitPossibilityDist`. -/
lemma isUnitPossibilityDist_def (π : Ω → ℝ) :
    IsUnitPossibilityDist π = (∀ u : Ω, π u ∈ Set.Icc (0 : ℝ) 1) := by rfl

/-- Characterization of `ProbabilityTheory.IsUnitPossibilityDist`. -/
@[simp, grind =]
lemma isUnitPossibilityDist_iff {π : Ω → ℝ} :
    IsUnitPossibilityDist π ↔ ∀ u : Ω, 0 ≤ π u ∧ π u ≤ 1 := by exact Iff.rfl

/-- Every value of a unit possibility distribution is nonnegative. -/
lemma IsUnitPossibilityDist.nonneg {π : Ω → ℝ} (hπ : IsUnitPossibilityDist π) (u : Ω) :
    0 ≤ π u := by exact (hπ u).1

/-- Every value of a unit possibility distribution is at most `1`. -/
lemma IsUnitPossibilityDist.le_one {π : Ω → ℝ} (hπ : IsUnitPossibilityDist π) (u : Ω) :
    π u ≤ 1 := by exact (hπ u).2

/-- A unit possibility distribution `π : Ω → ℝ` is *normal* if it attains the value `1` at some
point `u ∈ Ω`. -/
def IsNormalUnitPossibilityDist (π : Ω → ℝ) : Prop :=
  IsUnitPossibilityDist π ∧ ∃ u : Ω, π u = 1

/-- Definitional equality for `ProbabilityTheory.IsNormalUnitPossibilityDist`. -/
lemma isNormalUnitPossibilityDist_def (π : Ω → ℝ) :
    IsNormalUnitPossibilityDist π = (IsUnitPossibilityDist π ∧ ∃ u : Ω, π u = 1) := by rfl

/-- Characterization of `ProbabilityTheory.IsNormalUnitPossibilityDist`. -/
@[simp, grind =]
lemma isNormalUnitPossibilityDist_iff {π : Ω → ℝ} :
    IsNormalUnitPossibilityDist π ↔ IsUnitPossibilityDist π ∧ ∃ u : Ω, π u = 1 := by exact Iff.rfl

/-- Unpacks the underlying `IsUnitPossibilityDist` property from a normal unit possibility
distribution. -/
lemma IsNormalUnitPossibilityDist.isUnitPossibilityDist {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) :
    IsUnitPossibilityDist π := by exact hπ.1

/-- Unpacks nonnegativity from a normal unit possibility distribution. -/
lemma IsNormalUnitPossibilityDist.nonneg {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) (u : Ω) : 0 ≤ π u :=
  hπ.isUnitPossibilityDist.nonneg u

/-- Unpacks the upper bound `≤ 1` from a normal unit possibility distribution. -/
lemma IsNormalUnitPossibilityDist.le_one {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) (u : Ω) : π u ≤ 1 :=
  hπ.isUnitPossibilityDist.le_one u

/-- Unpacks a maximizing point `u` with `π u = 1` from a normal unit possibility distribution. -/
lemma IsNormalUnitPossibilityDist.exists_eq_one {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) : ∃ u : Ω, π u = 1 := by exact hπ.2

/-- For a normal unit possibility distribution, `sSup (Set.range π) = 1`. -/
lemma IsNormalUnitPossibilityDist.sSup_range {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) : sSup (Set.range π) = 1 := by
  obtain ⟨u, hu⟩ := hπ.exists_eq_one
  refine le_antisymm ?_ ?_
  · have : Nonempty Ω := ⟨u⟩
    exact csSup_le (Set.range_nonempty π) (by rintro _ ⟨v, rfl⟩; exact hπ.le_one v)
  · rw [← hu]
    exact le_csSup ⟨1, by rintro _ ⟨v, rfl⟩; exact hπ.le_one v⟩ (Set.mem_range_self u)

/-- For a unit possibility distribution `π`, the image `π '' A` is bounded above. -/
lemma IsUnitPossibilityDist.bddAbove_image {π : Ω → ℝ} (hπ : IsUnitPossibilityDist π)
    (A : Set Ω) : BddAbove (π '' A) :=
  bddAbove_image_of_le_one hπ.le_one A

/-- For a unit possibility distribution `π`, every element `u ∈ A` satisfies `π u ≤ Π(A)`. -/
lemma IsUnitPossibilityDist.le_possibilityMeasure_of_mem {π : Ω → ℝ}
    (hπ : IsUnitPossibilityDist π) {A : Set Ω} {u : Ω} (hu : u ∈ A) :
    π u ≤ possibilityMeasure π A :=
  PaperLib.ProbabilityTheory.le_possibilityMeasure_of_mem (hπ.bddAbove_image A) hu

/-- The possibility measure takes nonnegative values for every unit possibility distribution. -/
lemma IsUnitPossibilityDist.possibilityMeasure_nonneg {π : Ω → ℝ}
    (hπ : IsUnitPossibilityDist π) (A : Set Ω) : 0 ≤ possibilityMeasure π A :=
  PaperLib.ProbabilityTheory.possibilityMeasure_nonneg hπ.nonneg A

/-- The possibility measure is at most `1` for every unit possibility distribution. -/
lemma IsUnitPossibilityDist.possibilityMeasure_le_one {π : Ω → ℝ}
    (hπ : IsUnitPossibilityDist π) (A : Set Ω) : possibilityMeasure π A ≤ 1 :=
  PaperLib.ProbabilityTheory.possibilityMeasure_le_one hπ.le_one A

/-- The necessity measure takes nonnegative values for every unit possibility distribution. -/
lemma IsUnitPossibilityDist.necessityMeasure_nonneg {π : Ω → ℝ}
    (hπ : IsUnitPossibilityDist π) (A : Set Ω) : 0 ≤ necessityMeasure π A :=
  PaperLib.ProbabilityTheory.necessityMeasure_nonneg hπ.le_one A

/-- The necessity measure is at most `1` for every unit possibility distribution. -/
lemma IsUnitPossibilityDist.necessityMeasure_le_one {π : Ω → ℝ}
    (hπ : IsUnitPossibilityDist π) (A : Set Ω) : necessityMeasure π A ≤ 1 :=
  PaperLib.ProbabilityTheory.necessityMeasure_le_one hπ.nonneg A

/-- Monotonicity of `possibilityMeasure` under set inclusion for unit possibility distributions. -/
lemma IsUnitPossibilityDist.possibilityMeasure_mono {π : Ω → ℝ}
    (hπ : IsUnitPossibilityDist π) {A B : Set Ω} (hAB : A ⊆ B) :
    possibilityMeasure π A ≤ possibilityMeasure π B :=
  PaperLib.ProbabilityTheory.possibilityMeasure_mono hπ hAB

/-- Monotonicity of `necessityMeasure` under set inclusion for unit possibility distributions. -/
lemma IsUnitPossibilityDist.necessityMeasure_mono {π : Ω → ℝ}
    (hπ : IsUnitPossibilityDist π) {A B : Set Ω} (hAB : A ⊆ B) :
    necessityMeasure π A ≤ necessityMeasure π B :=
  PaperLib.ProbabilityTheory.necessityMeasure_mono hπ hAB

/-- Maxitivity of `possibilityMeasure`: `Π(A ∪ B) = max (Π(A)) (Π(B))`. -/
theorem IsUnitPossibilityDist.possibilityMeasure_union {π : Ω → ℝ}
    (hπ : IsUnitPossibilityDist π) (A B : Set Ω) :
    possibilityMeasure π (A ∪ B) = max (possibilityMeasure π A) (possibilityMeasure π B) :=
  PaperLib.ProbabilityTheory.possibilityMeasure_union hπ A B

/-- Minitivity of `necessityMeasure`: `N(A ∩ B) = min (N(A)) (N(B))`. -/
theorem IsUnitPossibilityDist.necessityMeasure_inter {π : Ω → ℝ}
    (hπ : IsUnitPossibilityDist π) (A B : Set Ω) :
    necessityMeasure π (A ∩ B) = min (necessityMeasure π A) (necessityMeasure π B) :=
  PaperLib.ProbabilityTheory.necessityMeasure_inter hπ A B

/-- If `π u = 1` and `u ∉ A`, then `N(A) = 0`. -/
lemma IsUnitPossibilityDist.necessityMeasure_eq_zero_of_notMem {π : Ω → ℝ}
    (hπ : IsUnitPossibilityDist π) {A : Set Ω} {u : Ω} (hu1 : π u = 1) (huA : u ∉ A) :
    necessityMeasure π A = 0 := by
  have hc : possibilityMeasure π Aᶜ = 1 :=
    le_antisymm (hπ.possibilityMeasure_le_one Aᶜ)
      (hu1 ▸ hπ.le_possibilityMeasure_of_mem (Set.mem_compl huA))
  rw [necessityMeasure_apply, hc, sub_self]

/-- For a normal unit possibility distribution, `Π(Set.univ) = 1`. -/
lemma IsNormalUnitPossibilityDist.possibilityMeasure_univ {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) : possibilityMeasure π Set.univ = 1 :=
  (PaperLib.ProbabilityTheory.possibilityMeasure_univ π).trans hπ.sSup_range

/-- For a normal unit possibility distribution, `N(∅) = 0`. -/
lemma IsNormalUnitPossibilityDist.necessityMeasure_empty {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) : necessityMeasure π ∅ = 0 :=
  PaperLib.ProbabilityTheory.necessityMeasure_empty hπ.sSup_range

/-- For a normal unit possibility distribution, `N(A) ≤ Π(A)` for every subset `A ⊆ Ω`. -/
theorem IsNormalUnitPossibilityDist.necessityMeasure_le_possibilityMeasure {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) (A : Set Ω) :
    necessityMeasure π A ≤ possibilityMeasure π A :=
  PaperLib.ProbabilityTheory.necessityMeasure_le_possibilityMeasure
    hπ.isUnitPossibilityDist hπ.sSup_range A

/-- For any function `π : Ω → ℝ` and `0 ≤ lam`, the necessity measure of the closed cut
`closedPlausibilityCut π lam = {u | lam ≤ π u}` satisfies
`1 - lam ≤ necessityMeasure π (closedPlausibilityCut π lam)`. -/
theorem le_necessityMeasure_closedPlausibilityCut {π : Ω → ℝ} {lam : ℝ}
    (h0 : 0 ≤ lam) : 1 - lam ≤ necessityMeasure π (closedPlausibilityCut π lam) := by
  rw [necessityMeasure_apply]
  have hle : possibilityMeasure π (closedPlausibilityCut π lam)ᶜ ≤ lam := by
    by_cases hne : (closedPlausibilityCut π lam)ᶜ.Nonempty
    · rw [possibilityMeasure_apply]
      refine csSup_le (hne.image π) ?_
      rintro _ ⟨u, hu, rfl⟩
      simp only [Set.mem_compl_iff, mem_closedPlausibilityCut_iff, not_le] at hu
      exact hu.le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, possibilityMeasure_empty]
      exact h0
  linarith

end PossibilityMeasures

/-! ### 2. Credal Ambiguity Sets, Exact Envelopes, and Closed-Cut Duality -/

section CredalAmbiguity

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isFiniteMeasure_ofReal_smul (μ : Measure Ω) [IsFiniteMeasure μ] (t : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal t • μ) := by
  refine ⟨?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

private lemma measureReal_nonneg' {μ : Measure Ω} {A : Set Ω} : 0 ≤ μ.real A :=
  ENNReal.toReal_nonneg

private lemma measureReal_le_one' {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω} :
    μ.real A ≤ 1 := by
  rw [Measure.real_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ A)).trans_eq measure_univ)

/-- A probability measure `P` belongs to `possibilityCredalSet π` if and only if
`necessityMeasure π A ≤ P.real A` for every measurable set `A`. -/
theorem mem_possibilityCredalSet_iff_necessityMeasure_le {π : Ω → ℝ} {P : Measure Ω} :
    P ∈ possibilityCredalSet π ↔
      IsProbabilityMeasure P ∧
        ∀ A : Set Ω, MeasurableSet A → necessityMeasure π A ≤ P.real A := by
  rw [mem_possibilityCredalSet_iff]
  refine and_congr_right fun hP ↦ ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · have huniv : P.real Set.univ = 1 := by simp [Measure.real_def]
    have hcomp := h Aᶜ hA.compl
    rw [measureReal_compl hA, huniv] at hcomp
    rw [necessityMeasure_apply]
    linarith
  · have huniv : P.real Set.univ = 1 := by simp [Measure.real_def]
    have hcomp := h Aᶜ hA.compl
    rw [necessityMeasure_apply, compl_compl, measureReal_compl hA, huniv] at hcomp
    linarith

/-- For any `P ∈ possibilityCredalSet π` and measurable set `A`,
`N(A) ≤ P.real A ≤ Π(A)`. -/
theorem necessityMeasure_le_measureReal_le_possibilityMeasure {π : Ω → ℝ} {P : Measure Ω}
    (hP : P ∈ possibilityCredalSet π) {A : Set Ω} (hA : MeasurableSet A) :
    necessityMeasure π A ≤ P.real A ∧ P.real A ≤ possibilityMeasure π A :=
  ⟨(mem_possibilityCredalSet_iff_necessityMeasure_le.mp hP).2 A hA,
    (mem_possibilityCredalSet_iff.mp hP).2 A hA⟩

/-- If `π` is a unit possibility distribution and `π u = 1`, then the Dirac measure
`Measure.dirac u` belongs to `possibilityCredalSet π` (without requiring
`MeasurableSingletonClass Ω`). -/
theorem dirac_mem_possibilityCredalSet_of_isUnit {π : Ω → ℝ} (hπ : IsUnitPossibilityDist π)
    {u : Ω} (hu : π u = 1) : Measure.dirac u ∈ possibilityCredalSet π := by
  refine mem_possibilityCredalSet_iff_necessityMeasure_le.mpr ⟨inferInstance, fun A hA ↦ ?_⟩
  by_cases huA : u ∈ A
  · rw [Measure.real_def, Measure.dirac_apply' u hA, Set.indicator_of_mem huA, Pi.one_apply,
      ENNReal.toReal_one]
    exact hπ.necessityMeasure_le_one A
  · rw [hπ.necessityMeasure_eq_zero_of_notMem hu huA]
    exact measureReal_nonneg'

/-- For every normal unit possibility distribution `π`, `possibilityCredalSet π` is nonempty. -/
theorem possibilityCredalSet_nonempty {π : Ω → ℝ} (hπ : IsNormalUnitPossibilityDist π) :
    (possibilityCredalSet π).Nonempty :=
  let ⟨u, hu⟩ := hπ.exists_eq_one
  ⟨Measure.dirac u, dirac_mem_possibilityCredalSet_of_isUnit hπ.isUnitPossibilityDist hu⟩

/-- Any convex combination `ENNReal.ofReal (1 - t) • P₁ + ENNReal.ofReal t • P₂` (`t ∈ [0, 1]`)
of measures in `possibilityCredalSet π` again belongs to `possibilityCredalSet π`. -/
theorem convex_mix_mem_possibilityCredalSet {π : Ω → ℝ} {P₁ P₂ : Measure Ω}
    (hP₁ : P₁ ∈ possibilityCredalSet π) (hP₂ : P₂ ∈ possibilityCredalSet π)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ENNReal.ofReal (1 - t) • P₁ + ENNReal.ofReal t • P₂ ∈ possibilityCredalSet π := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have : IsProbabilityMeasure P₁ := isProbabilityMeasure_of_mem_possibilityCredalSet hP₁
  have : IsProbabilityMeasure P₂ := isProbabilityMeasure_of_mem_possibilityCredalSet hP₂
  let P : Measure Ω := ENNReal.ofReal (1 - t) • P₁ + ENNReal.ofReal t • P₂
  have hProb : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1t ht0, sub_add_cancel, ENNReal.ofReal_one]
  refine mem_possibilityCredalSet_iff.mpr ⟨hProb, fun A hA ↦ ?_⟩
  have hS1 : (ENNReal.ofReal (1 - t) • P₁) A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ A)
  have hS2 : (ENNReal.ofReal t • P₂) A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₂ A)
  have hreal : P.real A = (1 - t) * P₁.real A + t * P₂.real A := by
    dsimp [P]
    rw [measureReal_add_apply hS1 hS2, measureReal_ennreal_smul_apply,
      measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal h1t, ENNReal.toReal_ofReal ht0]
  rw [hreal]
  nlinarith [(mem_possibilityCredalSet_iff.mp hP₁).2 A hA,
    (mem_possibilityCredalSet_iff.mp hP₂).2 A hA]

/-- Exact upper probability envelope: for any measurable space `Ω` and normal unit possibility
distribution `π`, the supremum of `P.real A` over `P ∈ possibilityCredalSet π` equals
`possibilityMeasure π A` for every measurable set `A`. -/
theorem sSup_measureReal_possibilityCredalSet {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) {A : Set Ω} (hA : MeasurableSet A) :
    sSup ((fun P : Measure Ω ↦ P.real A) '' possibilityCredalSet π) =
      possibilityMeasure π A := by
  have hne : (possibilityCredalSet π).Nonempty := possibilityCredalSet_nonempty hπ
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨P, hP, rfl⟩
    exact (necessityMeasure_le_measureReal_le_possibilityMeasure hP hA).2
  · by_cases hAne : A.Nonempty
    · obtain ⟨uStar, huStar⟩ := hπ.exists_eq_one
      have hbdd : BddAbove ((fun P : Measure Ω ↦ P.real A) '' possibilityCredalSet π) :=
        ⟨1, by rintro _ ⟨P, hP, rfl⟩
               exact ((mem_possibilityCredalSet_iff.mp hP).2 A hA).trans
                 (hπ.isUnitPossibilityDist.possibilityMeasure_le_one A)⟩
      rw [possibilityMeasure_apply]
      refine csSup_le (hAne.image π) ?_
      rintro _ ⟨u, huA, rfl⟩
      let Pu : Measure Ω :=
        ENNReal.ofReal (π u) • Measure.dirac u + ENNReal.ofReal (1 - π u) • Measure.dirac uStar
      have hfin_u : IsFiniteMeasure (ENNReal.ofReal (π u) • Measure.dirac u) :=
        isFiniteMeasure_ofReal_smul _ _
      have hfin_s : IsFiniteMeasure (ENNReal.ofReal (1 - π u) • Measure.dirac uStar) :=
        isFiniteMeasure_ofReal_smul _ _
      have hPu_mem : Pu ∈ possibilityCredalSet π := by
        have hProb : IsProbabilityMeasure Pu := by
          refine ⟨?_⟩
          simp only [Pu, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, measure_univ, mul_one]
          rw [← ENNReal.ofReal_add (hπ.nonneg u) (sub_nonneg.mpr (hπ.le_one u)),
            add_sub_cancel, ENNReal.ofReal_one]
        refine mem_possibilityCredalSet_iff.mpr ⟨hProb, fun B hB ↦ ?_⟩
        have hPuB : Pu.real B =
            π u * (Measure.dirac u).real B + (1 - π u) * (Measure.dirac uStar).real B := by
          dsimp [Pu]
          rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
            measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
            ENNReal.toReal_ofReal (hπ.nonneg u),
            ENNReal.toReal_ofReal (sub_nonneg.mpr (hπ.le_one u))]
        rw [hPuB]
        by_cases husB : uStar ∈ B
        · have hle1 : π u * (Measure.dirac u).real B ≤ π u * 1 :=
            mul_le_mul_of_nonneg_left measureReal_le_one' (hπ.nonneg u)
          have hle2 : (1 - π u) * (Measure.dirac uStar).real B ≤ (1 - π u) * 1 :=
            mul_le_mul_of_nonneg_left measureReal_le_one' (sub_nonneg.mpr (hπ.le_one u))
          have hle_sum : π u * (Measure.dirac u).real B +
              (1 - π u) * (Measure.dirac uStar).real B ≤ 1 := by linarith
          exact hle_sum.trans (huStar ▸ hπ.isUnitPossibilityDist.le_possibilityMeasure_of_mem husB)
        · have hs0 : (Measure.dirac uStar).real B = 0 := by
            simp [Measure.real_def, Measure.dirac_apply' uStar hB, husB]
          rw [hs0, mul_zero, add_zero]
          by_cases huB : u ∈ B
          · have hu1 : (Measure.dirac u).real B = 1 := by
              simp [Measure.real_def, Measure.dirac_apply' u hB, huB]
            rw [hu1, mul_one]
            exact hπ.isUnitPossibilityDist.le_possibilityMeasure_of_mem huB
          · have hu0 : (Measure.dirac u).real B = 0 := by
              simp [Measure.real_def, Measure.dirac_apply' u hB, huB]
            rw [hu0, mul_zero]
            exact hπ.isUnitPossibilityDist.possibilityMeasure_nonneg B
      have hPuA : π u ≤ Pu.real A := by
        have hPuA_eq : Pu.real A =
            π u * (Measure.dirac u).real A + (1 - π u) * (Measure.dirac uStar).real A := by
          dsimp [Pu]
          rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
            measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
            ENNReal.toReal_ofReal (hπ.nonneg u),
            ENNReal.toReal_ofReal (sub_nonneg.mpr (hπ.le_one u))]
        have hu1 : (Measure.dirac u).real A = 1 := by
          simp [Measure.real_def, Measure.dirac_apply' u hA, huA]
        rw [hPuA_eq, hu1, mul_one]
        exact le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.mpr (hπ.le_one u)) measureReal_nonneg')
      exact hPuA.trans (le_csSup hbdd ⟨Pu, hPu_mem, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hAne, possibilityMeasure_empty]
      obtain ⟨P₀, hP₀⟩ := hne
      have : IsProbabilityMeasure P₀ := isProbabilityMeasure_of_mem_possibilityCredalSet hP₀
      have h0 : P₀.real ∅ = 0 := by simp
      have hbdd : BddAbove ((fun P : Measure Ω ↦ P.real ∅) '' possibilityCredalSet π) :=
        ⟨0, by rintro _ ⟨P, _, rfl⟩; simp⟩
      simpa [h0] using le_csSup hbdd ⟨P₀, hP₀, rfl⟩

/-- Exact lower probability envelope: for any measurable space `Ω` and normal unit possibility
distribution `π`, the infimum of `P.real A` over `P ∈ possibilityCredalSet π` equals
`necessityMeasure π A` for every measurable set `A`. -/
theorem sInf_measureReal_possibilityCredalSet {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) {A : Set Ω} (hA : MeasurableSet A) :
    sInf ((fun P : Measure Ω ↦ P.real A) '' possibilityCredalSet π) =
      necessityMeasure π A := by
  have hne : (possibilityCredalSet π).Nonempty := possibilityCredalSet_nonempty hπ
  have hsup := sSup_measureReal_possibilityCredalSet hπ hA.compl
  refine le_antisymm ?_ (le_csInf (hne.image _) ?_)
  · rw [necessityMeasure_apply]
    by_contra hlt
    push Not at hlt
    have hgt : 1 - sInf ((fun P : Measure Ω ↦ P.real A) '' possibilityCredalSet π) <
        sSup ((fun P : Measure Ω ↦ P.real Aᶜ) '' possibilityCredalSet π) := by linarith
    have hge : sSup ((fun P : Measure Ω ↦ P.real Aᶜ) '' possibilityCredalSet π) ≤
        1 - sInf ((fun P : Measure Ω ↦ P.real A) '' possibilityCredalSet π) := by
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_possibilityCredalSet hP
      have hbddA : BddBelow ((fun P : Measure Ω ↦ P.real A) '' possibilityCredalSet π) :=
        ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact measureReal_nonneg'⟩
      have hPA : sInf ((fun P : Measure Ω ↦ P.real A) '' possibilityCredalSet π) ≤ P.real A :=
        csInf_le hbddA ⟨P, hP, rfl⟩
      have huniv : P.real Set.univ = 1 := by simp [Measure.real_def]
      change P.real Aᶜ ≤ 1 - sInf ((fun P : Measure Ω ↦ P.real A) '' possibilityCredalSet π)
      rw [measureReal_compl hA, huniv]
      linarith
    linarith
  · rintro _ ⟨P, hP, rfl⟩
    exact (mem_possibilityCredalSet_iff_necessityMeasure_le.mp hP).2 A hA

/-- Closed-cut characterization of `possibilityCredalSet π`: if `π` is a normal unit possibility
distribution and every closed cut `closedPlausibilityCut π lam` (`lam ∈ [0, 1]`) is measurable,
then `P ∈ possibilityCredalSet π` holds if and only if `P` is a probability measure satisfying
`1 - lam ≤ P.real (closedPlausibilityCut π lam)` for all `lam ∈ Set.Icc 0 1`. -/
theorem mem_possibilityCredalSet_iff_forall_closedPlausibilityCut {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π)
    (hmeas : ∀ lam ∈ Set.Icc (0 : ℝ) 1, MeasurableSet (closedPlausibilityCut π lam))
    {P : Measure Ω} :
    P ∈ possibilityCredalSet π ↔
      IsProbabilityMeasure P ∧
        ∀ lam ∈ Set.Icc (0 : ℝ) 1, 1 - lam ≤ P.real (closedPlausibilityCut π lam) := by
  rw [mem_possibilityCredalSet_iff_necessityMeasure_le]
  refine ⟨fun ⟨hP, hN⟩ ↦ ⟨hP, fun lam hlam ↦ ?_⟩, fun ⟨hP, hcut⟩ ↦ ⟨hP, fun A hA ↦ ?_⟩⟩
  · exact (le_necessityMeasure_closedPlausibilityCut hlam.1).trans (hN _ (hmeas lam hlam))
  · set μ : ℝ := possibilityMeasure π Aᶜ
    have hμ1 : μ ≤ 1 := hπ.isUnitPossibilityDist.possibilityMeasure_le_one Aᶜ
    rcases eq_or_lt_of_le hμ1 with hμ_eq1 | hμ_lt1
    · rw [necessityMeasure_apply, show possibilityMeasure π Aᶜ = μ from rfl, hμ_eq1, sub_self]
      exact measureReal_nonneg'
    · rw [necessityMeasure_apply, show possibilityMeasure π Aᶜ = μ from rfl]
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let lam : ℝ := min (μ + ε / 2) 1
      have hlam_gt : μ < lam := lt_min (by linarith) hμ_lt1
      have hμ0 : 0 ≤ μ := hπ.isUnitPossibilityDist.possibilityMeasure_nonneg Aᶜ
      have hlam_mem : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, min_le_right _ _⟩
      have hsub : closedPlausibilityCut π lam ⊆ A := by
        intro u hu
        by_contra huA
        have hle : π u ≤ μ := hπ.isUnitPossibilityDist.le_possibilityMeasure_of_mem huA
        have hge : lam ≤ π u := mem_closedPlausibilityCut_iff.mp hu
        linarith
      have hPcut : 1 - lam ≤ P.real (closedPlausibilityCut π lam) := hcut lam hlam_mem
      have hmono : P.real (closedPlausibilityCut π lam) ≤ P.real A := measureReal_mono hsub
      have hlam_le : lam ≤ μ + ε / 2 := min_le_left _ _
      linarith

/-- Measurability of `π` automatically yields the closed-cut characterization of
`possibilityCredalSet π`. -/
theorem mem_possibilityCredalSet_iff_forall_closedPlausibilityCut_of_measurable {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) (hmeas : Measurable π) {P : Measure Ω} :
    P ∈ possibilityCredalSet π ↔
      IsProbabilityMeasure P ∧
        ∀ lam ∈ Set.Icc (0 : ℝ) 1, 1 - lam ≤ P.real (closedPlausibilityCut π lam) :=
  mem_possibilityCredalSet_iff_forall_closedPlausibilityCut hπ
    (fun lam _ ↦ measurableSet_closedPlausibilityCut hmeas lam)

/-- Support-and-positive-cut characterization of `possibilityCredalSet π`: if `π` is a normal
measurable unit possibility distribution vanishing outside a measurable set `U`, then
`P ∈ possibilityCredalSet π` iff `P` is a probability measure satisfying `1 ≤ P.real U` and
`1 - lam ≤ P.real (closedPlausibilityCut π lam)` for all `lam ∈ Set.Ioc 0 1`. -/
theorem mem_possibilityCredalSet_iff_support_and_Ioc_closedPlausibilityCut {π : Ω → ℝ}
    (hπ : IsNormalUnitPossibilityDist π) (hmeas : Measurable π) {U : Set Ω}
    (hUm : MeasurableSet U) (hsupp : ∀ u, u ∉ U → π u = 0) {P : Measure Ω} :
    P ∈ possibilityCredalSet π ↔
      IsProbabilityMeasure P ∧
        1 ≤ P.real U ∧
        ∀ lam ∈ Set.Ioc (0 : ℝ) 1, 1 - lam ≤ P.real (closedPlausibilityCut π lam) := by
  rw [mem_possibilityCredalSet_iff_forall_closedPlausibilityCut_of_measurable hπ hmeas]
  constructor
  · rintro ⟨hP, hcut⟩
    refine ⟨hP, ?_, fun lam hlam ↦ hcut lam ⟨hlam.1.le, hlam.2⟩⟩
    have hPU : P.real Uᶜ ≤ 0 := by
      have hmem := (mem_possibilityCredalSet_iff_forall_closedPlausibilityCut_of_measurable
        hπ hmeas).mpr ⟨hP, hcut⟩
      have hle := (mem_possibilityCredalSet_iff.mp hmem).2 Uᶜ hUm.compl
      have hposs0 : possibilityMeasure π Uᶜ ≤ 0 := by
        by_cases hne : Uᶜ.Nonempty
        · rw [possibilityMeasure_apply]
          refine csSup_le (hne.image π) ?_
          rintro _ ⟨u, hu, rfl⟩
          exact (hsupp u hu).le
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, possibilityMeasure_empty]
      exact hle.trans hposs0
    have huniv : P.real Set.univ = 1 := by simp [Measure.real_def]
    have hcompl := measureReal_compl hUm (μ := P)
    rw [huniv] at hcompl
    linarith
  · rintro ⟨hP, hU, hcut⟩
    refine ⟨hP, fun lam hlam ↦ ?_⟩
    rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
    · have hsub : U ⊆ closedPlausibilityCut π 0 :=
        fun u _ ↦ mem_closedPlausibilityCut_iff.mpr (hπ.nonneg u)
      calc 1 - (0 : ℝ) = 1 := sub_zero 1
        _ ≤ P.real U := hU
        _ ≤ P.real (closedPlausibilityCut π 0) := measureReal_mono hsub
    · exact hcut lam ⟨hlam_pos, hlam.2⟩

end CredalAmbiguity

/-! ### 3. Discrete Simplex Consistency Bridge and Finite Witnesses -/

section DiscreteConsistency

variable {X : Type*} [Fintype X]

/-- The set of real-valued probability distributions `p : X → ℝ` on a finite type `X` that are
consistent with a possibility distribution `π : X → ℝ`: `IsProbDist p` together with
`necessityMeasure π (A : Set X) ≤ ∑ x ∈ A, p x` for every `A : Finset X`. -/
def discreteConsistentProb (π : X → ℝ) : Set (X → ℝ) :=
  {p : X → ℝ | IsProbDist p ∧ ∀ A : Finset X, necessityMeasure π (A : Set X) ≤ ∑ x ∈ A, p x}

/-- Definitional equality for `ProbabilityTheory.discreteConsistentProb`. -/
lemma discreteConsistentProb_def (π : X → ℝ) :
    discreteConsistentProb π =
      {p : X → ℝ | IsProbDist p ∧
        ∀ A : Finset X, necessityMeasure π (A : Set X) ≤ ∑ x ∈ A, p x} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.discreteConsistentProb`. -/
@[simp, grind =]
lemma mem_discreteConsistentProb_iff {π : X → ℝ} {p : X → ℝ} :
    p ∈ discreteConsistentProb π ↔
      IsProbDist p ∧ ∀ A : Finset X, necessityMeasure π (A : Set X) ≤ ∑ x ∈ A, p x := by
  exact Iff.rfl

/-- Equivalence between the necessity lower-bound and possibility upper-bound forms of
`discreteConsistentProb`. -/
theorem mem_discreteConsistentProb_iff_le_possibilityMeasure {π : X → ℝ}
    {p : X → ℝ} :
    p ∈ discreteConsistentProb π ↔
      IsProbDist p ∧ ∀ A : Finset X, ∑ x ∈ A, p x ≤ possibilityMeasure π (A : Set X) := by
  classical
  rw [mem_discreteConsistentProb_iff]
  refine and_congr_right fun hp ↦ ⟨fun h A ↦ ?_, fun h A ↦ ?_⟩
  · have hc := h Aᶜ
    have hsum : ∑ x ∈ A, p x + ∑ x ∈ Aᶜ, p x = 1 :=
      (Finset.sum_add_sum_compl A p).trans hp.sum_eq_one
    rw [Finset.coe_compl, necessityMeasure_apply, compl_compl] at hc
    linarith
  · have hc := h Aᶜ
    have hsum : ∑ x ∈ A, p x + ∑ x ∈ Aᶜ, p x = 1 :=
      (Finset.sum_add_sum_compl A p).trans hp.sum_eq_one
    rw [Finset.coe_compl] at hc
    rw [necessityMeasure_apply]
    linarith

/-- On a finite measurable type with measurable singletons, a probability distribution
`hp : IsProbDist p` induces a measure `hp.toPMF.toMeasure` in `possibilityCredalSet π` if and
only if `p ∈ discreteConsistentProb π`. -/
theorem toMeasure_toPMF_mem_possibilityCredalSet_iff [MeasurableSpace X]
    [MeasurableSingletonClass X] {π : X → ℝ} {p : X → ℝ} (hp : IsProbDist p) :
    hp.toPMF.toMeasure ∈ possibilityCredalSet π ↔ p ∈ discreteConsistentProb π := by
  classical
  have hreal (A : Finset X) : hp.toPMF.toMeasure.real (A : Set X) = ∑ x ∈ A, p x := by
    rw [Measure.real_def, PMF.toMeasure_apply_fintype]
    have hsum : (∑ x : X, (A : Set X).indicator (⇑hp.toPMF) x) = ∑ x ∈ A, hp.toPMF x := by
      simp only [Set.indicator_apply, Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum, ENNReal.toReal_sum (fun x _ ↦ hp.toPMF.apply_ne_top x)]
    exact Finset.sum_congr rfl fun x _ ↦ hp.toReal_toPMF_apply x
  rw [mem_possibilityCredalSet_iff_necessityMeasure_le, mem_discreteConsistentProb_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hp, fun A ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨PMF.toMeasure.isProbabilityMeasure _, fun S _ ↦ ?_⟩⟩
  · rw [← hreal A]
    exact h (A : Set X) A.measurableSet
  · let A : Finset X := S.toFinset
    have hSA : (A : Set X) = S := Set.coe_toFinset S
    rw [← hSA, hreal A]
    exact h A

end DiscreteConsistency

/-! ### 4. Concrete Positive and Negative Witnesses on `Bool` and `Fin 3` -/

section Witnesses

/-- Positive non-vacuity witness: on `Bool`, `π = fun b ↦ if b then 1 else 1 / 2` is a normal
unit possibility distribution whose uniform distribution belongs to `discreteConsistentProb π`. -/
theorem exists_isNormalUnitPossibilityDist_bool :
    ∃ π : Bool → ℝ, IsNormalUnitPossibilityDist π ∧
      (fun _ : Bool ↦ (1 / 2 : ℝ)) ∈ discreteConsistentProb π := by
  let π : Bool → ℝ := fun b ↦ if b then 1 else 1 / 2
  have hπ : IsUnitPossibilityDist π := fun b ↦ by cases b <;> norm_num [π]
  refine ⟨π, ⟨hπ, ⟨true, by simp [π]⟩⟩,
    ⟨⟨fun _ ↦ by norm_num, by simp⟩, fun A ↦ ?_⟩⟩
  rw [necessityMeasure_apply]
  by_cases ht : true ∈ A
  · by_cases hf : false ∈ A
    · have huniv : (A : Set Bool) = Set.univ := by
        ext b; cases b <;> simp [ht, hf]
      rw [huniv, compl_univ, possibilityMeasure_empty, sub_zero]
      have hA_eq : A = {true, false} := by ext b; cases b <;> simp [ht, hf]
      rw [hA_eq, Finset.sum_pair (by decide : true ≠ false)]
      norm_num
    · have hcompl : (A : Set Bool)ᶜ = {false} := by
        ext b; cases b <;> simp [ht, hf]
      have hposs : possibilityMeasure π (A : Set Bool)ᶜ = 1 / 2 := by
        rw [hcompl, possibilityMeasure_apply, Set.image_singleton, csSup_singleton]
        norm_num [π]
      have hA_eq : A = {true} := by ext b; cases b <;> simp [ht, hf]
      rw [hposs, hA_eq, Finset.sum_singleton]
      norm_num
  · have htc : true ∈ (A : Set Bool)ᶜ := by simpa using ht
    have h1 : possibilityMeasure π (A : Set Bool)ᶜ = 1 :=
      le_antisymm (hπ.possibilityMeasure_le_one _)
        (by simpa [π] using hπ.le_possibilityMeasure_of_mem htc)
    rw [h1, sub_self]
    exact Finset.sum_nonneg fun _ _ ↦ by norm_num

/-- Negative witness: the constant `1 / 2` function on `Bool` is a unit possibility distribution
that fails to be normal. -/
theorem exists_not_isNormalUnitPossibilityDist_bool :
    ∃ π : Bool → ℝ, IsUnitPossibilityDist π ∧ ¬ IsNormalUnitPossibilityDist π :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun ⟨_, ⟨_, hu⟩⟩ ↦ by norm_num at hu⟩

/-- Positive and negative membership witnesses for `discreteConsistentProb` on `Fin 3` with
`π = ![1, 1/2, 1/4]`: `(1/2, 1/4, 1/4)` belongs to `discreteConsistentProb π`, whereas
`(0, 1, 0)` violates `N({0}) = 1/2`. -/
theorem exists_mem_and_not_mem_discreteConsistentProb_fin3 :
    let π : Fin 3 → ℝ := ![1, 1 / 2, 1 / 4]
    let pGood : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let pBad : Fin 3 → ℝ := ![0, 1, 0]
    pGood ∈ discreteConsistentProb π ∧ pBad ∉ discreteConsistentProb π := by
  intro π pGood pBad
  have hπ : IsUnitPossibilityDist π := fun i ↦ by
    fin_cases i <;> simp [π] <;> norm_num
  refine ⟨⟨⟨fun i ↦ by fin_cases i <;> simp [pGood],
      by simp [pGood, Fin.sum_univ_three]; norm_num⟩, fun A ↦ ?_⟩, fun hbad ↦ ?_⟩
  · by_cases h0 : (0 : Fin 3) ∈ A
    · by_cases h1 : (1 : Fin 3) ∈ A
      · by_cases h2 : (2 : Fin 3) ∈ A
        · have huniv : A = Finset.univ := by
            ext x; fin_cases x <;> simp [h0, h1, h2]
          rw [huniv, necessityMeasure_apply, Finset.coe_univ, compl_univ,
            possibilityMeasure_empty, sub_zero]
          have hsum1 : ∑ x : Fin 3, pGood x = 1 := by
            simp [pGood, Fin.sum_univ_three]; norm_num
          linarith
        · have h2c : (2 : Fin 3) ∈ (A : Set (Fin 3))ᶜ := by simpa using h2
          have hposs : (1 / 4 : ℝ) ≤ possibilityMeasure π (A : Set (Fin 3))ᶜ := by
            simpa [π] using hπ.le_possibilityMeasure_of_mem h2c
          have h01 : (3 / 4 : ℝ) ≤ ∑ x ∈ A, pGood x := by
            calc (3 / 4 : ℝ) = pGood 0 + pGood 1 := by norm_num [pGood]
              _ = ∑ x ∈ ({0, 1} : Finset (Fin 3)), pGood x := by
                    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
              _ ≤ ∑ x ∈ A, pGood x := Finset.sum_le_sum_of_subset_of_nonneg
                    (fun x hx ↦ by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> assumption)
                    (fun x _ _ ↦ by fin_cases x <;> simp [pGood])
          rw [necessityMeasure_apply]
          linarith
      · have hc : (1 : Fin 3) ∈ (A : Set (Fin 3))ᶜ := by simpa using h1
        have hposs : (1 / 2 : ℝ) ≤ possibilityMeasure π (A : Set (Fin 3))ᶜ := by
          simpa [π] using hπ.le_possibilityMeasure_of_mem hc
        have h0le : (1 / 2 : ℝ) ≤ ∑ x ∈ A, pGood x := by
          have hle := Finset.single_le_sum (f := pGood)
            (fun x _ ↦ by fin_cases x <;> simp [pGood]) h0
          norm_num [pGood] at hle
          exact hle
        rw [necessityMeasure_apply]
        linarith
    · have hc : (0 : Fin 3) ∈ (A : Set (Fin 3))ᶜ := by simpa using h0
      have hposs : possibilityMeasure π (A : Set (Fin 3))ᶜ = 1 :=
        le_antisymm (hπ.possibilityMeasure_le_one _)
          (by simpa [π] using hπ.le_possibilityMeasure_of_mem hc)
      rw [necessityMeasure_apply, hposs, sub_self]
      exact Finset.sum_nonneg fun x _ ↦ by fin_cases x <;> simp [pGood]
  · have hA := hbad.2 ({0} : Finset (Fin 3))
    have hc : ({0} : Set (Fin 3))ᶜ = {1, 2} := by
      ext x; fin_cases x <;> simp
    rw [Finset.coe_singleton, necessityMeasure_apply, hc, possibilityMeasure_apply] at hA
    have himg : π '' ({1, 2} : Set (Fin 3)) = {1 / 2, 1 / 4} := by
      ext y
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, π]
      norm_num [eq_comm]
    rw [himg, csSup_pair] at hA
    norm_num [pBad] at hA

end Witnesses

end ProbabilityTheory
