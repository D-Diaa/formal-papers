module

public import PaperLib.Optimization.Convex.FairAggregation.Owa
public import PaperLib.Optimization.GameTheory.ConvexGame
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Belief Functions, Credal Cores, Choquet Expectations, and Dempster Mass Allocations

This module develops finite-carrier Dempster–Shafer belief functions, their associated credal
sets as cooperative cores of supermodular belief capacities, exact Choquet upper and lower
expectation formulas via Edmonds–Shapley greedy optimization, Dempster mass-splitting
allocations via homogeneous Farkas duality, and descending ordered weighted averaging (OWA)
representations of uniform-subset belief functions:

- **Mass functions, focal sets, belief, and plausibility**
  (`PaperLib.ProbabilityTheory.IsMassFunction`, `PaperLib.ProbabilityTheory.focalSets`,
  `PaperLib.ProbabilityTheory.maxFocalCard`, `PaperLib.ProbabilityTheory.beliefFn`,
  `PaperLib.ProbabilityTheory.plausibilityFn`): normalized nonnegative mass assignments on
  `Finset ι`, monotonicity, complement duality, and supermodularity of `beliefFn m` via
  `PaperLib.Optimization.PseudoBoolean.subset_indicator_add_le`.
- **Credal core and cooperative-game duality** (`PaperLib.ProbabilityTheory.beliefCredalSet`,
  `PaperLib.ProbabilityTheory.beliefCredalSet_eq_inCore`): exact identification of
  `beliefCredalSet m` with `{p | GameTheory.InCore (beliefFn m) p}`, yielding nonemptiness,
  convexity, closedness, compactness, and convex polyhedrality from
  `PaperLib.Optimization.GameTheory.ConvexGame`, alongside vacuous (`m Finset.univ = 1`) and
  Bayesian (`maxFocalCard m = 1`) specializations.
- **Upper and lower expectations and Dempster mass allocations**
  (`PaperLib.ProbabilityTheory.beliefUpperExpectation`,
  `PaperLib.ProbabilityTheory.beliefLowerExpectation`,
  `PaperLib.ProbabilityTheory.IsMassAllocation`): Choquet extremality identities
  `beliefUpperExpectation_eq_sum_sup'` and `beliefLowerExpectation_eq_sum_inf'`, together with
  Dempster's mass-splitting equivalence `mem_beliefCredalSet_iff_exists_isMassAllocation` proved
  via `Matrix.farkas_homogeneous`.
- **Descending OWA operator and uniform-subset mass functions**
  (`PaperLib.ProbabilityTheory.descOwa`, `PaperLib.ProbabilityTheory.uniformSubsetMass`):
  closed-form descending OWA expressions for upper and lower expectations of uniform `l`-subset
  mass functions.
- **Concrete benchmarks and sharpness witnesses** (`PaperLib.ProbabilityTheory.twoFocalMassFin3`):
  explicit `Fin 3` separation `1 / 2 < 11 / 2`, explicit mass-allocation witness, and sharpness
  of `1 ≤ l` at `l = 0`.

## Main declarations

- `PaperLib.ProbabilityTheory.IsMassFunction`, `PaperLib.ProbabilityTheory.focalSets`,
  `PaperLib.ProbabilityTheory.maxFocalCard`, `PaperLib.ProbabilityTheory.beliefFn`,
  `PaperLib.ProbabilityTheory.plausibilityFn`, `PaperLib.ProbabilityTheory.beliefFn_isSupermodular`,
  `PaperLib.ProbabilityTheory.IsMassFunction.beliefFn_le_plausibilityFn`.
- `PaperLib.ProbabilityTheory.beliefCredalSet`,
  `PaperLib.ProbabilityTheory.beliefCredalSet_eq_inCore`,
  `PaperLib.ProbabilityTheory.beliefCredalSet_nonempty`,
  `PaperLib.ProbabilityTheory.convex_beliefCredalSet`,
  `PaperLib.ProbabilityTheory.isClosed_beliefCredalSet`,
  `PaperLib.ProbabilityTheory.isCompact_beliefCredalSet`,
  `PaperLib.ProbabilityTheory.isConvexPolyhedron_beliefCredalSet`,
  `PaperLib.ProbabilityTheory.beliefCredalSet_of_univ_eq_one`,
  `PaperLib.ProbabilityTheory.beliefCredalSet_of_maxFocalCard_eq_one`.
- `PaperLib.ProbabilityTheory.beliefUpperExpectation`,
  `PaperLib.ProbabilityTheory.beliefLowerExpectation`,
  `PaperLib.ProbabilityTheory.beliefLowerExpectation_le_beliefUpperExpectation`,
  `PaperLib.ProbabilityTheory.beliefUpperExpectation_eq_sum_sup'`,
  `PaperLib.ProbabilityTheory.beliefLowerExpectation_eq_sum_inf'`,
  `PaperLib.ProbabilityTheory.IsMassAllocation`,
  `PaperLib.ProbabilityTheory.mem_beliefCredalSet_iff_exists_isMassAllocation`.
- `PaperLib.ProbabilityTheory.descOwa`, `PaperLib.ProbabilityTheory.uniformSubsetMass`,
  `PaperLib.ProbabilityTheory.isMassFunction_uniformSubsetMass`,
  `PaperLib.ProbabilityTheory.beliefUpperExpectation_uniformSubsetMass`,
  `PaperLib.ProbabilityTheory.beliefLowerExpectation_uniformSubsetMass`.
- `PaperLib.ProbabilityTheory.twoFocalMassFin3`,
  `PaperLib.ProbabilityTheory.isMassFunction_twoFocalMassFin3`,
  `PaperLib.ProbabilityTheory.beliefLowerExpectation_lt_beliefUpperExpectation_twoFocalMassFin3`,
  `PaperLib.ProbabilityTheory.exists_isMassAllocation_twoFocalMassFin3`,
  `PaperLib.ProbabilityTheory.not_isMassFunction_uniformSubsetMass_zero`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_beliefLowerExpectation_lt_beliefUpperExpectation`.
-/

public section

open scoped BigOperators Pointwise

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Mass functions, focal sets, belief, and plausibility -/

section MassAndFocal

variable {ι : Type*}

/-- A basic probability assignment (mass function) on a finite type `ι` is a nonnegative
set function `m : Finset ι → ℝ` assigning `0` to `∅` with total mass `∑ A, m A = 1`. -/
def IsMassFunction [Fintype ι] (m : Finset ι → ℝ) : Prop :=
  (∀ A : Finset ι, 0 ≤ m A) ∧ m ∅ = 0 ∧ ∑ A : Finset ι, m A = 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMassFunction`. -/
theorem isMassFunction_def [Fintype ι] (m : Finset ι → ℝ) :
    IsMassFunction m = ((∀ A : Finset ι, 0 ≤ m A) ∧ m ∅ = 0 ∧ ∑ A : Finset ι, m A = 1) :=
  (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsMassFunction`. -/
@[grind =] theorem isMassFunction_iff [Fintype ι] {m : Finset ι → ℝ} :
    IsMassFunction m ↔ (∀ A : Finset ι, 0 ≤ m A) ∧ m ∅ = 0 ∧ ∑ A : Finset ι, m A = 1 :=
  (Iff.rfl)

/-- Every mass value `m A` of a mass function is nonnegative. -/
theorem IsMassFunction.nonneg [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (A : Finset ι) : 0 ≤ m A := hm.1 A

/-- A mass function assigns `0` to the empty subset. -/
theorem IsMassFunction.map_empty [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    m ∅ = 0 := hm.2.1

/-- The masses of a mass function sum to `1` across `Finset ι`. -/
theorem IsMassFunction.sum_eq_one [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    ∑ A : Finset ι, m A = 1 := hm.2.2

/-- Every mass value `m A` of a mass function is at most `1`. -/
theorem IsMassFunction.le_one [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (A : Finset ι) : m A ≤ 1 := by
  rw [← hm.sum_eq_one]
  exact Finset.single_le_sum (fun B _ ↦ hm.nonneg B) (Finset.mem_univ A)

/-- Every mass value `m A` of a mass function lies in `[0, 1]`. -/
theorem IsMassFunction.mem_Icc [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (A : Finset ι) : m A ∈ Set.Icc 0 1 := ⟨hm.nonneg A, hm.le_one A⟩

/-- Any finite type admitting a mass function is nonempty. -/
theorem IsMassFunction.nonempty [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum : ∑ A : Finset ι, m A = 0 := Finset.sum_eq_zero fun A _ ↦ by
    obtain rfl : A = ∅ := Finset.eq_empty_of_isEmpty A; exact hm.map_empty
  linarith [hm.sum_eq_one]

/-- Every mass function assigns strictly positive mass to some focal subset. -/
theorem IsMassFunction.exists_pos [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    ∃ F : Finset ι, 0 < m F := by
  by_contra hle; push Not at hle
  have hsum : ∑ F : Finset ι, m F = 0 :=
    Finset.sum_eq_zero fun F _ ↦ le_antisymm (hle F) (hm.nonneg F)
  linarith [hm.sum_eq_one]

/-- Every subset receiving positive mass from a mass function is nonempty. -/
theorem IsMassFunction.nonempty_of_focal [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m)
    {F : Finset ι} (hF : 0 < m F) : F.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; rintro rfl; linarith [hm.map_empty]

/-- The finite collection of focal sets `{F : Finset ι | 0 < m F}` of `m`. -/
noncomputable def focalSets [Fintype ι] (m : Finset ι → ℝ) : Finset (Finset ι) := by
  classical exact Finset.univ.filter fun F : Finset ι ↦ 0 < m F

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.focalSets`. -/
theorem focalSets_def [Fintype ι] (m : Finset ι → ℝ) :
    focalSets m = @Finset.filter (Finset ι) (fun F ↦ 0 < m F) (Classical.decPred _)
      Finset.univ := (rfl)

/-- Membership characterization for `PaperLib.ProbabilityTheory.focalSets`. -/
@[simp, grind =] theorem mem_focalSets_iff [Fintype ι] {m : Finset ι → ℝ} {F : Finset ι} :
    F ∈ focalSets m ↔ 0 < m F := by classical simp [focalSets_def]

/-- Every mass function has a nonempty set of focal sets. -/
theorem IsMassFunction.focalSets_nonempty [Fintype ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) : (focalSets m).Nonempty :=
  let ⟨F, hF⟩ := hm.exists_pos; ⟨F, mem_focalSets_iff.mpr hF⟩

/-- Every focal set `F ∈ focalSets m` of a mass function is nonempty. -/
theorem IsMassFunction.nonempty_of_mem_focal [Fintype ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) {F : Finset ι} (hF : F ∈ focalSets m) : F.Nonempty :=
  hm.nonempty_of_focal (mem_focalSets_iff.mp hF)

/-- Summing `m F` over `focalSets m` recovers `1`. -/
theorem IsMassFunction.sum_focalSets_eq_one [Fintype ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) : ∑ F ∈ focalSets m, m F = 1 := by
  rw [← hm.sum_eq_one]
  refine Finset.sum_subset (Finset.subset_univ _) fun F _ hnot ↦ ?_
  rw [mem_focalSets_iff, not_lt] at hnot
  exact le_antisymm hnot (hm.nonneg F)

/-- The maximum cardinality among focal sets of `m` (or `0` when `focalSets m = ∅`). -/
noncomputable def maxFocalCard [Fintype ι] (m : Finset ι → ℝ) : ℕ :=
  (focalSets m).sup Finset.card

/-- Definitional formula for `PaperLib.ProbabilityTheory.maxFocalCard`. -/
theorem maxFocalCard_def [Fintype ι] (m : Finset ι → ℝ) :
    maxFocalCard m = (focalSets m).sup Finset.card := (rfl)

/-- Every focal set has cardinality at most `maxFocalCard m`. -/
theorem card_le_maxFocalCard [Fintype ι] {m : Finset ι → ℝ} {F : Finset ι}
    (hF : F ∈ focalSets m) : F.card ≤ maxFocalCard m := Finset.le_sup hF

/-- Upper bound criterion for `maxFocalCard m`. -/
theorem maxFocalCard_le [Fintype ι] {m : Finset ι → ℝ} {k : ℕ}
    (hk : ∀ F ∈ focalSets m, F.card ≤ k) : maxFocalCard m ≤ k := Finset.sup_le hk

/-- Whenever `focalSets m` is nonempty, some focal set attains `maxFocalCard m`. -/
theorem exists_card_eq_maxFocalCard [Fintype ι] {m : Finset ι → ℝ}
    (hne : (focalSets m).Nonempty) : ∃ F ∈ focalSets m, F.card = maxFocalCard m :=
  let ⟨F, hF, hsup⟩ := Finset.exists_mem_eq_sup (focalSets m) hne Finset.card; ⟨F, hF, hsup.symm⟩

/-- Every mass function has `1 ≤ maxFocalCard m`. -/
theorem IsMassFunction.one_le_maxFocalCard [Fintype ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) : 1 ≤ maxFocalCard m := by
  obtain ⟨F, hF⟩ := hm.focalSets_nonempty
  exact Nat.succ_le_of_lt (hm.nonempty_of_mem_focal hF).card_pos |>.trans
    (card_le_maxFocalCard hF)

/-- `maxFocalCard m` never exceeds `Fintype.card ι`. -/
theorem maxFocalCard_le_card [Fintype ι] (m : Finset ι → ℝ) :
    maxFocalCard m ≤ Fintype.card ι := maxFocalCard_le fun F _ ↦ F.card_le_univ

end MassAndFocal

section BeliefAndPlausibility

variable {ι : Type*}

/-- The **belief function** `Bel(A) = ∑_{B ⊆ A} m(B)` induced by `m : Finset ι → ℝ`. -/
def beliefFn (m : Finset ι → ℝ) (A : Finset ι) : ℝ := ∑ B ∈ A.powerset, m B

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.beliefFn`. -/
theorem beliefFn_def (m : Finset ι → ℝ) :
    beliefFn m = fun A ↦ ∑ B ∈ A.powerset, m B := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.beliefFn`. -/
@[simp, grind =] theorem beliefFn_apply (m : Finset ι → ℝ) (A : Finset ι) :
    beliefFn m A = ∑ B ∈ A.powerset, m B := (rfl)

/-- At `∅`, `beliefFn m ∅` equals `m ∅`. -/
theorem beliefFn_empty_eq (m : Finset ι → ℝ) : beliefFn m ∅ = m ∅ := by
  simp [beliefFn_apply]

/-- The belief of `∅` vanishes for any mass function. -/
theorem IsMassFunction.beliefFn_empty [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    beliefFn m ∅ = 0 := by rw [beliefFn_empty_eq, hm.map_empty]

/-- The belief of `Finset.univ` equals `1` for any mass function. -/
theorem IsMassFunction.beliefFn_univ [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    beliefFn m Finset.univ = 1 := by simp [beliefFn_apply, hm.sum_eq_one]

/-- Nonnegativity of `beliefFn m` when `m` is nonnegative everywhere. -/
theorem beliefFn_nonneg {m : Finset ι → ℝ} (hm : ∀ A, 0 ≤ m A) (A : Finset ι) :
    0 ≤ beliefFn m A := Finset.sum_nonneg fun B _ ↦ hm B

/-- Nonnegativity of `beliefFn m` for a mass function. -/
theorem IsMassFunction.beliefFn_nonneg [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (A : Finset ι) : 0 ≤ beliefFn m A := PaperLib.ProbabilityTheory.beliefFn_nonneg hm.nonneg A

/-- Monotonicity of `beliefFn m` with respect to subset inclusion when `m ≥ 0`. -/
theorem beliefFn_mono {m : Finset ι → ℝ} (hm : ∀ A, 0 ≤ m A) : Monotone (beliefFn m) :=
  fun _ _ hAB ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hAB)
    fun C _ _ ↦ hm C

/-- Upper bound `beliefFn m A ≤ 1` for any mass function. -/
theorem IsMassFunction.beliefFn_le_one [Fintype ι] {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (A : Finset ι) : beliefFn m A ≤ 1 :=
  (beliefFn_mono hm.nonneg (Finset.subset_univ A)).trans_eq hm.beliefFn_univ

/-- Restriction of `beliefFn m A` to focal subsets of `m` contained in `A`. -/
theorem beliefFn_eq_sum_focalSets [Fintype ι] [DecidableEq ι] {m : Finset ι → ℝ}
    (hm : ∀ A, 0 ≤ m A) (A : Finset ι) :
    beliefFn m A = ∑ F ∈ (focalSets m).filter (· ⊆ A), m F := by
  rw [beliefFn_apply]
  refine Finset.sum_bij_ne_zero (fun B _ _ ↦ B) ?_ ?_ ?_ (fun _ _ _ ↦ rfl)
  · intro B hB hmB
    rw [Finset.mem_filter, mem_focalSets_iff]
    exact ⟨lt_of_le_of_ne (hm B) (Ne.symm hmB), Finset.mem_powerset.mp hB⟩
  · intro _ _ _ _ _ _ h; exact h
  · intro F hF hmF
    rw [Finset.mem_filter, mem_focalSets_iff] at hF
    exact ⟨F, Finset.mem_powerset.mpr hF.2, hmF, rfl⟩

/-- **Supermodularity of belief functions**: whenever `∀ A, 0 ≤ m A`, `beliefFn m` is a
supermodular set function (`PaperLib.Optimization.PseudoBoolean.IsSupermodular`). -/
theorem beliefFn_isSupermodular [DecidableEq ι] {m : Finset ι → ℝ} (hm : ∀ A, 0 ≤ m A) :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular (beliefFn m) := by
  rw [PaperLib.Optimization.PseudoBoolean.isSupermodular_iff]
  intro S T
  have hrewrite : ∀ U : Finset ι, U ⊆ S ∪ T →
      beliefFn m U = ∑ B ∈ (S ∪ T).powerset, (if B ⊆ U then (1 : ℝ) else 0) * m B := by
    intro U hU
    rw [beliefFn_apply]
    calc
      ∑ B ∈ U.powerset, m B = ∑ B ∈ U.powerset, (if B ⊆ U then (1 : ℝ) else 0) * m B :=
        Finset.sum_congr rfl fun B hB ↦ by
          rw [ite_eq_left (Finset.mem_powerset.mp hB), one_mul]
      _ = ∑ B ∈ (S ∪ T).powerset, (if B ⊆ U then (1 : ℝ) else 0) * m B :=
        Finset.sum_subset (Finset.powerset_mono.mpr hU) fun B _ hnot ↦ by
          rw [ite_eq_right (mt Finset.mem_powerset.mpr hnot), zero_mul]
  rw [hrewrite S Finset.subset_union_left, hrewrite T Finset.subset_union_right,
    hrewrite (S ∪ T) Finset.Subset.rfl,
    hrewrite (S ∩ T) (Finset.inter_subset_left.trans Finset.subset_union_left),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun B _ ↦ ?_
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hm B)
  exact_mod_cast PaperLib.Optimization.PseudoBoolean.subset_indicator_add_le B S T

/-- The **plausibility function** `Pl(A) = 1 - Bel(Aᶜ)` conjugate to `beliefFn m`. -/
def plausibilityFn [Fintype ι] [DecidableEq ι] (m : Finset ι → ℝ) (A : Finset ι) : ℝ :=
  1 - beliefFn m Aᶜ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.plausibilityFn`. -/
theorem plausibilityFn_def [Fintype ι] [DecidableEq ι] (m : Finset ι → ℝ) :
    plausibilityFn m = fun A ↦ 1 - beliefFn m Aᶜ :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.plausibilityFn`. -/
@[simp, grind =] theorem plausibilityFn_apply [Fintype ι] [DecidableEq ι] (m : Finset ι → ℝ)
    (A : Finset ι) : plausibilityFn m A = 1 - beliefFn m Aᶜ :=
  (rfl)

/-- The plausibility of `∅` vanishes for any mass function. -/
theorem IsMassFunction.plausibilityFn_empty [Fintype ι] [DecidableEq ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) : plausibilityFn m ∅ = 0 := by
  rw [plausibilityFn_apply, Finset.compl_empty, hm.beliefFn_univ, sub_self]

/-- The plausibility of `Finset.univ` equals `1` for any mass function. -/
theorem IsMassFunction.plausibilityFn_univ [Fintype ι] [DecidableEq ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) : plausibilityFn m Finset.univ = 1 := by
  rw [plausibilityFn_apply, Finset.compl_univ, hm.beliefFn_empty, sub_zero]

/-- **Intersection-mass formula**: `plausibilityFn m A` sums `m B` over all `B` meeting `A`. -/
theorem IsMassFunction.plausibilityFn_eq_sum_inter_nonempty [Fintype ι] [DecidableEq ι]
    {m : Finset ι → ℝ} (hm : IsMassFunction m) (A : Finset ι) :
    plausibilityFn m A = ∑ B ∈ Finset.univ.filter (fun B ↦ (B ∩ A).Nonempty), m B := by
  have hcomp : Aᶜ.powerset = Finset.univ.filter (fun B ↦ ¬ (B ∩ A).Nonempty) := by
    ext B
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.subset_compl_iff_disjoint_right, Finset.disjoint_iff_inter_eq_empty,
      Finset.not_nonempty_iff_eq_empty]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset ι)))
    (p := fun B ↦ (B ∩ A).Nonempty) m
  rw [hm.sum_eq_one, add_comm] at hsplit
  rw [plausibilityFn_apply, beliefFn_apply, hcomp]
  linarith

/-- Focal-set restriction of `plausibilityFn m A`. -/
theorem IsMassFunction.plausibilityFn_eq_sum_focalSets [Fintype ι] [DecidableEq ι]
    {m : Finset ι → ℝ} (hm : IsMassFunction m) (A : Finset ι) :
    plausibilityFn m A = ∑ F ∈ (focalSets m).filter (fun F ↦ (F ∩ A).Nonempty), m F := by
  rw [hm.plausibilityFn_eq_sum_inter_nonempty]
  refine Finset.sum_bij_ne_zero (fun B _ _ ↦ B) ?_ ?_ ?_ (fun _ _ _ ↦ rfl)
  · intro B hB hmB
    rw [Finset.mem_filter] at hB ⊢
    rw [mem_focalSets_iff]
    exact ⟨lt_of_le_of_ne (hm.nonneg B) (Ne.symm hmB), hB.2⟩
  · intro _ _ _ _ _ _ h; exact h
  · intro F hF hmF
    rw [Finset.mem_filter] at hF
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.2⟩, hmF, rfl⟩

/-- Singleton plausibility formula: `plausibilityFn m {k}` sums `m F` over focal sets containing
`k`. -/
theorem IsMassFunction.plausibilityFn_singleton [Fintype ι] [DecidableEq ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) (k : ι) :
    plausibilityFn m {k} = ∑ F ∈ (focalSets m).filter (fun F ↦ k ∈ F), m F := by
  rw [hm.plausibilityFn_eq_sum_focalSets]
  refine Finset.sum_congr (by ext F; simp [Finset.Nonempty]) fun _ _ ↦ rfl

/-- Nonnegativity of `plausibilityFn m A` for any mass function. -/
theorem IsMassFunction.plausibilityFn_nonneg [Fintype ι] [DecidableEq ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) (A : Finset ι) : 0 ≤ plausibilityFn m A :=
  sub_nonneg.mpr (hm.beliefFn_le_one Aᶜ)

/-- Upper bound `plausibilityFn m A ≤ 1` for any mass function. -/
theorem IsMassFunction.plausibilityFn_le_one [Fintype ι] [DecidableEq ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) (A : Finset ι) : plausibilityFn m A ≤ 1 :=
  sub_le_self 1 (hm.beliefFn_nonneg Aᶜ)

/-- Monotonicity of `plausibilityFn m` with respect to subset inclusion. -/
theorem IsMassFunction.plausibilityFn_mono [Fintype ι] [DecidableEq ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) : Monotone (plausibilityFn m) := fun _ _ hAB ↦
  sub_le_sub_left (beliefFn_mono hm.nonneg (Finset.compl_subset_compl.mpr hAB)) 1

/-- **Belief–plausibility inequality**: `beliefFn m A ≤ plausibilityFn m A` for every `A`. -/
theorem IsMassFunction.beliefFn_le_plausibilityFn [Fintype ι] [DecidableEq ι] {m : Finset ι → ℝ}
    (hm : IsMassFunction m) (A : Finset ι) : beliefFn m A ≤ plausibilityFn m A := by
  have hsup := (beliefFn_isSupermodular hm.nonneg).apply A Aᶜ
  rw [Finset.union_compl, Finset.inter_compl, hm.beliefFn_univ, hm.beliefFn_empty,
    add_zero] at hsup
  rw [plausibilityFn_apply]
  linarith

end BeliefAndPlausibility

/-! ### 2. Credal core and convex cooperative game duality -/

section BeliefCredalSet

variable {ι : Type*} [Fintype ι]

/-- **Belief-function credal set** `ℳ(m)`: probability distributions `p : ι → ℝ` dominating
`beliefFn m A ≤ ∑ k ∈ A, p k` on every event `A : Finset ι`. -/
def beliefCredalSet (m : Finset ι → ℝ) : Set (ι → ℝ) :=
  {p | IsProbDist p ∧ ∀ A : Finset ι, beliefFn m A ≤ ∑ k ∈ A, p k}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.beliefCredalSet`. -/
theorem beliefCredalSet_def (m : Finset ι → ℝ) :
    beliefCredalSet m = {p | IsProbDist p ∧ ∀ A : Finset ι, beliefFn m A ≤ ∑ k ∈ A, p k} :=
  (rfl)

/-- Membership characterization for `PaperLib.ProbabilityTheory.beliefCredalSet`. -/
@[grind =] theorem mem_beliefCredalSet_iff {m : Finset ι → ℝ} {p : ι → ℝ} :
    p ∈ beliefCredalSet m ↔ IsProbDist p ∧ ∀ A : Finset ι, beliefFn m A ≤ ∑ k ∈ A, p k :=
  (Iff.rfl)

/-- Probability-distribution projection for elements of `beliefCredalSet m`. -/
theorem isProbDist_of_mem_beliefCredalSet {m : Finset ι → ℝ} {p : ι → ℝ}
    (hp : p ∈ beliefCredalSet m) : IsProbDist p :=
  hp.1

/-- Dominance projection for elements of `beliefCredalSet m`. -/
theorem beliefFn_le_sum_of_mem_beliefCredalSet {m : Finset ι → ℝ} {p : ι → ℝ}
    (hp : p ∈ beliefCredalSet m) (A : Finset ι) : beliefFn m A ≤ ∑ k ∈ A, p k :=
  hp.2 A

/-- **Belief credal set = cooperative core**: for any mass function `m`, `beliefCredalSet m`
coincides with the cooperative core `{p | GameTheory.InCore (beliefFn m) p}`. -/
theorem beliefCredalSet_eq_inCore {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    beliefCredalSet m = {p : ι → ℝ | GameTheory.InCore (beliefFn m) p} := by
  ext p
  rw [mem_beliefCredalSet_iff, Set.mem_ofPred_eq, GameTheory.inCore_iff, isProbDist_iff,
    hm.beliefFn_univ]
  refine ⟨fun ⟨⟨_, hsum⟩, hdom⟩ ↦ ⟨hsum, hdom⟩, fun ⟨hsum, hdom⟩ ↦ ⟨⟨fun k ↦ ?_, hsum⟩, hdom⟩⟩
  have hle := hdom {k}
  rw [Finset.sum_singleton] at hle
  exact (hm.beliefFn_nonneg {k}).trans hle

/-- Every mass function has a nonempty credal set. -/
theorem beliefCredalSet_nonempty {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    (beliefCredalSet m).Nonempty := by
  classical
  rw [beliefCredalSet_eq_inCore hm]
  exact GameTheory.exists_inCore_of_isSupermodular hm.beliefFn_empty
    (beliefFn_isSupermodular hm.nonneg)

/-- The belief credal set `beliefCredalSet m` is convex over `ℝ`. -/
theorem convex_beliefCredalSet (m : Finset ι → ℝ) : Convex ℝ (beliefCredalSet m) := by
  intro p hp q hq a b ha hb hab
  rw [mem_beliefCredalSet_iff] at hp hq ⊢
  refine ⟨⟨fun k ↦ add_nonneg (mul_nonneg ha (hp.1.nonneg k)) (mul_nonneg hb (hq.1.nonneg k)),
      ?_⟩, fun A ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.1.sum_eq_one, hq.1.sum_eq_one]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hp.2 A) ha
    have h2 := mul_le_mul_of_nonneg_left (hq.2 A) hb
    have h3 : a * beliefFn m A + b * beliefFn m A = beliefFn m A := by
      linear_combination beliefFn m A * hab
    linarith

/-- The belief credal set of a mass function is closed in `ι → ℝ`. -/
theorem isClosed_beliefCredalSet {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    IsClosed (beliefCredalSet m) := by
  rw [beliefCredalSet_eq_inCore hm]
  exact GameTheory.isClosed_setOf_inCore (beliefFn m)

/-- The belief credal set of a mass function is compact in `ι → ℝ`. -/
theorem isCompact_beliefCredalSet {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    IsCompact (beliefCredalSet m) := by
  rw [beliefCredalSet_eq_inCore hm]
  exact GameTheory.isCompact_setOf_inCore (beliefFn m)

/-- The belief credal set of a mass function is a convex polyhedron in `ι → ℝ`. -/
theorem isConvexPolyhedron_beliefCredalSet {m : Finset ι → ℝ} (hm : IsMassFunction m) :
    TauCeti.IsConvexPolyhedron (beliefCredalSet m) := by
  rw [beliefCredalSet_eq_inCore hm]
  exact GameTheory.isConvexPolyhedron_setOf_inCore (beliefFn m)

/-- **Vacuous belief credal set**: when `m Finset.univ = 1`, `beliefCredalSet m` equals the
full probability simplex `{p | IsProbDist p}`. -/
theorem beliefCredalSet_of_univ_eq_one {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (huniv : m Finset.univ = 1) : beliefCredalSet m = {p : ι → ℝ | IsProbDist p} := by
  classical
  have hzero : ∀ A : Finset ι, A ≠ Finset.univ → m A = 0 := fun A hne ↦ by
    have hsub := Finset.add_sum_erase (Finset.univ : Finset (Finset ι)) m (Finset.mem_univ A)
    have hmem : Finset.univ ∈ (Finset.univ : Finset (Finset ι)).erase A :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    have hsingle := Finset.single_le_sum (fun B _ ↦ hm.nonneg B) hmem
    linarith [hm.sum_eq_one, hm.nonneg A]
  ext p
  rw [mem_beliefCredalSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun A ↦ ?_⟩⟩
  by_cases hA : A = Finset.univ
  · subst hA; rw [hm.beliefFn_univ, hp.sum_eq_one]
  · have hbel0 : beliefFn m A = 0 := by
      rw [beliefFn_apply]
      refine Finset.sum_eq_zero fun B hB ↦ hzero B fun heq ↦ ?_
      exact hA (Finset.Subset.antisymm (Finset.subset_univ A)
        (heq ▸ Finset.mem_powerset.mp hB))
    rw [hbel0]
    exact Finset.sum_nonneg fun k _ ↦ hp.nonneg k

/-- **Bayesian belief formula**: when `maxFocalCard m = 1`, `beliefFn m A = ∑ k ∈ A, m {k}`
for every `A : Finset ι`. -/
theorem beliefFn_of_maxFocalCard_eq_one {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (hmax : maxFocalCard m = 1) (A : Finset ι) : beliefFn m A = ∑ k ∈ A, m {k} := by
  classical
  rw [beliefFn_eq_sum_focalSets hm.nonneg A]
  have himg : (A.filter fun k ↦ ({k} : Finset ι) ∈ focalSets m).image (fun k ↦ ({k} : Finset ι)) =
      (focalSets m).filter (· ⊆ A) := by
    ext F
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨hkA, hkf⟩, rfl⟩
      exact ⟨hkf, Finset.singleton_subset_iff.mpr hkA⟩
    · rintro ⟨hFf, hFA⟩
      have hcard : F.card = 1 := le_antisymm ((card_le_maxFocalCard hFf).trans_eq hmax)
        (hm.nonempty_of_mem_focal hFf).card_pos
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨k, ⟨Finset.singleton_subset_iff.mp hFA, hFf⟩, rfl⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkf : ({k} : Finset ι) ∈ focalSets m
  · rw [ite_eq_left hkf]
  · rw [ite_eq_right hkf]
    rw [mem_focalSets_iff, not_lt] at hkf
    exact (le_antisymm hkf (hm.nonneg {k})).symm

/-- **Bayesian singleton credal set**: when `maxFocalCard m = 1`, `beliefCredalSet m` reduces
to the singleton `{fun k ↦ m {k}}`. -/
theorem beliefCredalSet_of_maxFocalCard_eq_one {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (hmax : maxFocalCard m = 1) : beliefCredalSet m = {fun k ↦ m {k}} := by
  have hbay : ∀ A, beliefFn m A = ∑ k ∈ A, m {k} := beliefFn_of_maxFocalCard_eq_one hm hmax
  ext p
  rw [mem_beliefCredalSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · have hle : ∀ k : ι, m {k} ≤ p k := fun k ↦ by
      have hk := hp.2 {k}
      rwa [hbay {k}, Finset.sum_singleton, Finset.sum_singleton] at hk
    have hsum : ∑ k : ι, m {k} = ∑ k : ι, p k := by
      rw [← hbay Finset.univ, hm.beliefFn_univ, hp.1.sum_eq_one]
    have heq := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hle k).mp hsum
    ext k; exact (heq k (Finset.mem_univ k)).symm
  · rintro rfl
    refine ⟨⟨fun k ↦ hm.nonneg {k}, ?_⟩, fun A ↦ by rw [hbay A]⟩
    rw [← hbay Finset.univ, hm.beliefFn_univ]

end BeliefCredalSet

/-! ### 3. Upper/lower expectations, Choquet formulas, and Dempster mass allocations -/

section ExpectationsAndChoquet

variable {ι : Type*} [Fintype ι]

/-- **Belief upper expectation** `sup_{p ∈ ℳ(m)} ∑ k, p k * f k`. -/
noncomputable def beliefUpperExpectation (m : Finset ι → ℝ) (f : ι → ℝ) : ℝ :=
  sSup ((fun p : ι → ℝ ↦ ∑ k, p k * f k) '' beliefCredalSet m)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.beliefUpperExpectation`. -/
theorem beliefUpperExpectation_def (m : Finset ι → ℝ) :
    beliefUpperExpectation m = fun f ↦ sSup ((fun p : ι → ℝ ↦ ∑ k, p k * f k) ''
      beliefCredalSet m) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.beliefUpperExpectation`. -/
@[simp, grind =] theorem beliefUpperExpectation_apply (m : Finset ι → ℝ) (f : ι → ℝ) :
    beliefUpperExpectation m f =
      sSup ((fun p : ι → ℝ ↦ ∑ k, p k * f k) '' beliefCredalSet m) :=
  (rfl)

/-- **Belief lower expectation** `inf_{p ∈ ℳ(m)} ∑ k, p k * f k`. -/
noncomputable def beliefLowerExpectation (m : Finset ι → ℝ) (f : ι → ℝ) : ℝ :=
  sInf ((fun p : ι → ℝ ↦ ∑ k, p k * f k) '' beliefCredalSet m)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.beliefLowerExpectation`. -/
theorem beliefLowerExpectation_def (m : Finset ι → ℝ) :
    beliefLowerExpectation m = fun f ↦ sInf ((fun p : ι → ℝ ↦ ∑ k, p k * f k) ''
      beliefCredalSet m) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.beliefLowerExpectation`. -/
@[simp, grind =] theorem beliefLowerExpectation_apply (m : Finset ι → ℝ) (f : ι → ℝ) :
    beliefLowerExpectation m f =
      sInf ((fun p : ι → ℝ ↦ ∑ k, p k * f k) '' beliefCredalSet m) :=
  (rfl)

/-- Boundedness above of `{∑ k, p k * f k | p ∈ beliefCredalSet m}`. -/
theorem bddAbove_image_beliefCredalSet (m : Finset ι → ℝ) (f : ι → ℝ) :
    BddAbove ((fun p : ι → ℝ ↦ ∑ k, p k * f k) '' beliefCredalSet m) := by
  refine ⟨∑ k : ι, |f k|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc
    p k * f k ≤ p k * |f k| := mul_le_mul_of_nonneg_left (le_abs_self _) (hp.1.nonneg k)
    _ ≤ 1 * |f k| := mul_le_mul_of_nonneg_right (hp.1.le_one k) (abs_nonneg _)
    _ = |f k| := one_mul _

/-- Boundedness below of `{∑ k, p k * f k | p ∈ beliefCredalSet m}`. -/
theorem bddBelow_image_beliefCredalSet (m : Finset ι → ℝ) (f : ι → ℝ) :
    BddBelow ((fun p : ι → ℝ ↦ ∑ k, p k * f k) '' beliefCredalSet m) := by
  refine ⟨-∑ k : ι, |f k|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 : p k * (-|f k|) ≤ p k * f k :=
    mul_le_mul_of_nonneg_left (neg_abs_le _) (hp.1.nonneg k)
  nlinarith [hp.1.le_one k, abs_nonneg (f k)]

/-- Every `p ∈ beliefCredalSet m` has expectation at most `beliefUpperExpectation m f`. -/
theorem sum_mul_le_beliefUpperExpectation (m : Finset ι → ℝ) {p : ι → ℝ}
    (hp : p ∈ beliefCredalSet m) (f : ι → ℝ) :
    ∑ k, p k * f k ≤ beliefUpperExpectation m f :=
  le_csSup (bddAbove_image_beliefCredalSet m f) ⟨p, hp, rfl⟩

/-- Upper bound criterion for `beliefUpperExpectation m f`. -/
theorem beliefUpperExpectation_le {m : Finset ι → ℝ} (hm : IsMassFunction m) {c : ℝ}
    {f : ι → ℝ} (h : ∀ p ∈ beliefCredalSet m, ∑ k, p k * f k ≤ c) :
    beliefUpperExpectation m f ≤ c :=
  csSup_le ((beliefCredalSet_nonempty hm).image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

/-- Every `p ∈ beliefCredalSet m` has expectation at least `beliefLowerExpectation m f`. -/
theorem beliefLowerExpectation_le_sum_mul (m : Finset ι → ℝ) {p : ι → ℝ}
    (hp : p ∈ beliefCredalSet m) (f : ι → ℝ) :
    beliefLowerExpectation m f ≤ ∑ k, p k * f k :=
  csInf_le (bddBelow_image_beliefCredalSet m f) ⟨p, hp, rfl⟩

/-- Lower bound criterion for `beliefLowerExpectation m f`. -/
theorem le_beliefLowerExpectation {m : Finset ι → ℝ} (hm : IsMassFunction m) {c : ℝ}
    {f : ι → ℝ} (h : ∀ p ∈ beliefCredalSet m, c ≤ ∑ k, p k * f k) :
    c ≤ beliefLowerExpectation m f :=
  le_csInf ((beliefCredalSet_nonempty hm).image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

/-- Lower expectation never exceeds upper expectation for any mass function. -/
theorem beliefLowerExpectation_le_beliefUpperExpectation {m : Finset ι → ℝ}
    (hm : IsMassFunction m) (f : ι → ℝ) :
    beliefLowerExpectation m f ≤ beliefUpperExpectation m f := by
  obtain ⟨p, hp⟩ := beliefCredalSet_nonempty hm
  exact (beliefLowerExpectation_le_sum_mul m hp f).trans
    (sum_mul_le_beliefUpperExpectation m hp f)

/-- Conjugate duality `beliefLowerExpectation m f = -beliefUpperExpectation m (-f)`. -/
theorem beliefLowerExpectation_eq_neg_beliefUpperExpectation_neg (m : Finset ι → ℝ)
    (f : ι → ℝ) : beliefLowerExpectation m f = -beliefUpperExpectation m (-f) := by
  have himg : (fun p : ι → ℝ ↦ ∑ k, p k * (-f) k) '' beliefCredalSet m =
      -((fun p : ι → ℝ ↦ ∑ k, p k * f k) '' beliefCredalSet m) := by
    ext y; simp only [Set.mem_image, Set.mem_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    exact ⟨fun ⟨p, hp, heq⟩ ↦ ⟨p, hp, by linarith⟩, fun ⟨p, hp, heq⟩ ↦ ⟨p, hp, by linarith⟩⟩
  rw [beliefUpperExpectation_apply, himg, Real.sSup_neg, neg_neg, beliefLowerExpectation_apply]

/-- Along any enumeration `π : Fin (Fintype.card ι) ≃ ι`, the greedy marginal-worth vector
`greedyVec (beliefFn m) π` shifts each focal set's mass `m F` onto its last element
`π (F.sup' _ π.symm)` in the ordering `π`. -/
theorem sum_mul_greedyVec_beliefFn [DecidableEq ι] {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (π : Fin (Fintype.card ι) ≃ ι) (f : ι → ℝ) :
    ∑ k : ι, f k * greedyVec (beliefFn m) π k =
      ∑ F : focalSets m, m F.1 * f (π (F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm)) := by
  have hstep (i : Fin (Fintype.card ι)) : greedyVec (beliefFn m) π (π i) =
      ∑ F : focalSets m,
        if i = F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm then m F.1 else 0 := by
    rw [greedyVec_sigma, beliefFn_eq_sum_focalSets hm.nonneg,
      beliefFn_eq_sum_focalSets hm.nonneg]
    have hsub : (focalSets m).filter (· ⊆ chainPrefix π i.castSucc) ⊆
        (focalSets m).filter (· ⊆ chainPrefix π i.succ) := by
      refine Finset.subset_iff.mpr fun F hF ↦ ?_
      obtain ⟨hF1, hF2⟩ := Finset.mem_filter.mp hF
      exact Finset.mem_filter.mpr ⟨hF1, hF2.trans (chainPrefix_mono π (Fin.castSucc_le_succ i))⟩
    rw [← Finset.sum_sdiff_eq_sub hsub, Finset.univ_eq_attach, ← Finset.sum_filter]
    refine Finset.sum_bij (fun F hF ↦ ⟨F, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hF).1).1⟩)
      ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ (fun _ _ ↦ rfl)
    · intro F hF
      obtain ⟨hsucc, hnot⟩ := Finset.mem_sdiff.mp hF
      obtain ⟨hFf, hFsucc⟩ := Finset.mem_filter.mp hsucc
      have hFne := hm.nonempty_of_mem_focal hFf
      refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, le_antisymm ?_
        (Finset.sup'_le hFne _ fun y hy ↦ ?_)⟩
      · obtain ⟨x, hxF, hxn⟩ := Finset.not_subset.mp fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hFf, hc⟩)
        rw [chainPrefix_succ] at hFsucc
        have hxi : x = π i := (Finset.mem_insert.mp (hFsucc hxF)).resolve_right hxn
        simpa only [hxi, Equiv.symm_apply_apply] using Finset.le_sup' π.symm hxF
      · exact Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (mem_chainPrefix_iff.mp (hFsucc hy)))
    · intro F hF
      have hcond := (Finset.mem_filter.mp hF).2
      have hFne := hm.nonempty_of_mem_focal F.2
      have hsup_mem : π i ∈ F.1 := by
        obtain ⟨x₀, hx₀, hsup⟩ := Finset.exists_mem_eq_sup' hFne π.symm
        rw [hcond, hsup, π.apply_symm_apply]; exact hx₀
      have hsucc : F.1 ⊆ chainPrefix π i.succ := fun y hy ↦ by
        rw [mem_chainPrefix_iff, Fin.val_succ, Nat.lt_succ_iff]
        exact Fin.le_iff_val_le_val.mp (hcond.symm ▸ Finset.le_sup' π.symm hy)
      refine ⟨F.1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨F.2, hsucc⟩, fun hcast ↦ ?_⟩,
        Subtype.eta _ _⟩
      exact notMem_chainPrefix_castSucc π i ((Finset.mem_filter.mp hcast).2 hsup_mem)
  calc
    ∑ k : ι, f k * greedyVec (beliefFn m) π k
      = ∑ i : Fin (Fintype.card ι), f (π i) * greedyVec (beliefFn m) π (π i) :=
        (Equiv.sum_comp π _).symm
    _ = ∑ i : Fin (Fintype.card ι), ∑ F : focalSets m,
          f (π i) * (if i = F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm then m F.1 else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hstep i, Finset.mul_sum]
    _ = ∑ F : focalSets m, ∑ i : Fin (Fintype.card ι),
          f (π i) * (if i = F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm then m F.1 else 0) :=
        Finset.sum_comm
    _ = ∑ F : focalSets m, m F.1 * f (π (F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm)) := by
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        have hterm : ∀ i : Fin (Fintype.card ι),
            f (π i) * (if i = F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm then m F.1 else 0) =
              if i = F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm then
                m F.1 * f (π (F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm))
              else 0 := fun i ↦ by
                by_cases heq : i = F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm
                · subst heq; simp [mul_comm]
                · simp [heq]
        simp [hterm]

private lemma apply_sup'_symm_eq_sup'_of_monotone {ι : Type*} {n : ℕ} (τ : Fin n ≃ ι)
    {f : ι → ℝ} (hf : Monotone (f ∘ τ)) {F : Finset ι} (hF : F.Nonempty) :
    f (τ (F.sup' hF τ.symm)) = F.sup' hF f := by
  apply le_antisymm
  · obtain ⟨x₀, hx₀, hsup⟩ := Finset.exists_mem_eq_sup' hF τ.symm
    rw [hsup, τ.apply_symm_apply]; exact Finset.le_sup' f hx₀
  · refine Finset.sup'_le hF f fun x hx ↦ ?_
    simpa only [Function.comp_apply, τ.apply_symm_apply] using hf (Finset.le_sup' τ.symm hx)

private lemma apply_sup'_symm_eq_inf'_of_antitone {ι : Type*} {n : ℕ} (σ : Fin n ≃ ι)
    {f : ι → ℝ} (hf : Antitone (f ∘ σ)) {F : Finset ι} (hF : F.Nonempty) :
    f (σ (F.sup' hF σ.symm)) = F.inf' hF f := by
  apply le_antisymm
  · refine Finset.le_inf' hF f fun x hx ↦ ?_
    simpa only [Function.comp_apply, σ.apply_symm_apply] using hf (Finset.le_sup' σ.symm hx)
  · obtain ⟨x₀, hx₀, hsup⟩ := Finset.exists_mem_eq_sup' hF σ.symm
    rw [hsup, σ.apply_symm_apply]; exact Finset.inf'_le f hx₀

/-- Existence of an extreme credal distribution attaining `beliefUpperExpectation m f`. -/
theorem exists_mem_beliefCredalSet_eq_beliefUpperExpectation {m : Finset ι → ℝ}
    (hm : IsMassFunction m) (f : ι → ℝ) :
    ∃ p ∈ beliefCredalSet m, ∑ k, p k * f k = beliefUpperExpectation m f := by
  classical
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone f
  obtain ⟨hinCore, hmax⟩ := GameTheory.edmonds_greedy_max_inCore hm.beliefFn_empty
    (beliefFn_isSupermodular hm.nonneg) hτ
  have hp : greedyVec (beliefFn m) τ ∈ beliefCredalSet m := by
    rw [beliefCredalSet_eq_inCore hm]; exact hinCore
  refine ⟨greedyVec (beliefFn m) τ, hp, le_antisymm (sum_mul_le_beliefUpperExpectation m hp f) ?_⟩
  refine beliefUpperExpectation_le hm fun q hq ↦ ?_
  rw [beliefCredalSet_eq_inCore hm] at hq
  simpa only [mul_comm] using hmax q hq

/-- **Choquet upper expectation formula**: for any mass function `m`,
`beliefUpperExpectation m f = ∑ F : focalSets m, m F.1 * F.1.sup' _ f`. -/
theorem beliefUpperExpectation_eq_sum_sup' {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (f : ι → ℝ) :
    beliefUpperExpectation m f =
      ∑ F : focalSets m, m F.1 * F.1.sup' (hm.nonempty_of_mem_focal F.2) f := by
  classical
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone f
  obtain ⟨hinCore, hmax⟩ := GameTheory.edmonds_greedy_max_inCore hm.beliefFn_empty
    (beliefFn_isSupermodular hm.nonneg) hτ
  have hp : greedyVec (beliefFn m) τ ∈ beliefCredalSet m := by
    rw [beliefCredalSet_eq_inCore hm]; exact hinCore
  have heq : beliefUpperExpectation m f = ∑ k, f k * greedyVec (beliefFn m) τ k := le_antisymm
    (beliefUpperExpectation_le hm fun q hq ↦ by
      rw [beliefCredalSet_eq_inCore hm] at hq
      simpa only [mul_comm] using hmax q hq)
    (by simpa only [mul_comm] using sum_mul_le_beliefUpperExpectation m hp f)
  rw [heq, sum_mul_greedyVec_beliefFn hm τ f]
  exact Finset.sum_congr rfl fun F _ ↦ by
    rw [apply_sup'_symm_eq_sup'_of_monotone τ hτ (hm.nonempty_of_mem_focal F.2)]

/-- Existence of an extreme credal distribution attaining `beliefLowerExpectation m f`. -/
theorem exists_mem_beliefCredalSet_eq_beliefLowerExpectation {m : Finset ι → ℝ}
    (hm : IsMassFunction m) (f : ι → ℝ) :
    ∃ p ∈ beliefCredalSet m, ∑ k, p k * f k = beliefLowerExpectation m f := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone f
  obtain ⟨hinCore, hmin⟩ := GameTheory.edmonds_greedy_min_inCore hm.beliefFn_empty
    (beliefFn_isSupermodular hm.nonneg) hσ
  have hp : greedyVec (beliefFn m) σ ∈ beliefCredalSet m := by
    rw [beliefCredalSet_eq_inCore hm]; exact hinCore
  refine ⟨greedyVec (beliefFn m) σ, hp,
    le_antisymm ?_ (beliefLowerExpectation_le_sum_mul m hp f)⟩
  exact le_beliefLowerExpectation hm fun q hq ↦ by
    rw [beliefCredalSet_eq_inCore hm] at hq
    simpa only [mul_comm] using hmin q hq

/-- **Choquet lower expectation formula**: for any mass function `m`,
`beliefLowerExpectation m f = ∑ F : focalSets m, m F.1 * F.1.inf' _ f`. -/
theorem beliefLowerExpectation_eq_sum_inf' {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (f : ι → ℝ) :
    beliefLowerExpectation m f =
      ∑ F : focalSets m, m F.1 * F.1.inf' (hm.nonempty_of_mem_focal F.2) f := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone f
  obtain ⟨hinCore, hmin⟩ := GameTheory.edmonds_greedy_min_inCore hm.beliefFn_empty
    (beliefFn_isSupermodular hm.nonneg) hσ
  have hp : greedyVec (beliefFn m) σ ∈ beliefCredalSet m := by
    rw [beliefCredalSet_eq_inCore hm]; exact hinCore
  have heq : beliefLowerExpectation m f = ∑ k, f k * greedyVec (beliefFn m) σ k := le_antisymm
    (by simpa only [mul_comm] using beliefLowerExpectation_le_sum_mul m hp f)
    (le_beliefLowerExpectation hm fun q hq ↦ by
      rw [beliefCredalSet_eq_inCore hm] at hq
      simpa only [mul_comm] using hmin q hq)
  rw [heq, sum_mul_greedyVec_beliefFn hm σ f]
  exact Finset.sum_congr rfl fun F _ ↦ by
    rw [apply_sup'_symm_eq_inf'_of_antitone σ hσ (hm.nonempty_of_mem_focal F.2)]

/-- Vacuous upper expectation (`m Finset.univ = 1`): equals `Finset.univ.sup' _ f`. -/
theorem beliefUpperExpectation_of_univ_eq_one {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (huniv : m Finset.univ = 1) (f : ι → ℝ) :
    beliefUpperExpectation m f =
      Finset.univ.sup' (@Finset.univ_nonempty ι _ hm.nonempty) f := by
  have hne : Nonempty ι := hm.nonempty
  apply le_antisymm
  · refine beliefUpperExpectation_le hm fun p hp ↦ ?_
    calc
      ∑ k, p k * f k ≤ ∑ k, p k * Finset.univ.sup' Finset.univ_nonempty f :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ k)) (hp.1.nonneg k)
      _ = Finset.univ.sup' Finset.univ_nonempty f := by
        rw [← Finset.sum_mul, hp.1.sum_eq_one, one_mul]
  · obtain ⟨k₀, -, hsup⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) f
    classical
    have hdirac : (fun k ↦ if k = k₀ then (1 : ℝ) else 0) ∈ beliefCredalSet m := by
      rw [beliefCredalSet_of_univ_eq_one hm huniv]; exact isProbDist_ite_eq k₀
    have hle := sum_mul_le_beliefUpperExpectation m hdirac f
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hle
    rwa [hsup]

/-- Vacuous lower expectation (`m Finset.univ = 1`): equals `Finset.univ.inf' _ f`. -/
theorem beliefLowerExpectation_of_univ_eq_one {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (huniv : m Finset.univ = 1) (f : ι → ℝ) :
    beliefLowerExpectation m f =
      Finset.univ.inf' (@Finset.univ_nonempty ι _ hm.nonempty) f := by
  have hne : Nonempty ι := hm.nonempty
  apply le_antisymm
  · obtain ⟨k₀, -, hinf⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι)) f
    classical
    have hdirac : (fun k ↦ if k = k₀ then (1 : ℝ) else 0) ∈ beliefCredalSet m := by
      rw [beliefCredalSet_of_univ_eq_one hm huniv]; exact isProbDist_ite_eq k₀
    have hle := beliefLowerExpectation_le_sum_mul m hdirac f
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hle
    rwa [hinf]
  · refine le_beliefLowerExpectation hm fun p hp ↦ ?_
    calc
      Finset.univ.inf' Finset.univ_nonempty f =
          ∑ k, p k * Finset.univ.inf' Finset.univ_nonempty f := by
        rw [← Finset.sum_mul, hp.1.sum_eq_one, one_mul]
      _ ≤ ∑ k, p k * f k := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le f (Finset.mem_univ k)) (hp.1.nonneg k)

/-- Bayesian upper expectation (`maxFocalCard m = 1`): equals `∑ k, m {k} * f k`. -/
theorem beliefUpperExpectation_of_maxFocalCard_eq_one {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (hmax : maxFocalCard m = 1) (f : ι → ℝ) :
    beliefUpperExpectation m f = ∑ k, m {k} * f k := by
  rw [beliefUpperExpectation_apply, beliefCredalSet_of_maxFocalCard_eq_one hm hmax]
  simp

/-- Bayesian lower expectation (`maxFocalCard m = 1`): equals `∑ k, m {k} * f k`. -/
theorem beliefLowerExpectation_of_maxFocalCard_eq_one {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (hmax : maxFocalCard m = 1) (f : ι → ℝ) :
    beliefLowerExpectation m f = ∑ k, m {k} * f k := by
  rw [beliefLowerExpectation_apply, beliefCredalSet_of_maxFocalCard_eq_one hm hmax]
  simp

end ExpectationsAndChoquet

section MassAllocation

variable {ι : Type*} [Fintype ι]

/-- A **Dempster mass-splitting allocation** for `m : Finset ι → ℝ` assigns nonnegative weights
`a k F` supported on pairs `(k, F)` with `F ∈ focalSets m` and `k ∈ F` such that
`∑ k ∈ F, a k F = m F` for each focal set `F`. -/
def IsMassAllocation (m : Finset ι → ℝ) (a : ι → Finset ι → ℝ) : Prop :=
  (∀ k F, 0 ≤ a k F) ∧
    (∀ F ∈ focalSets m, ∑ k ∈ F, a k F = m F) ∧
    (∀ k F, (k ∉ F ∨ F ∉ focalSets m) → a k F = 0)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMassAllocation`. -/
theorem isMassAllocation_def (m : Finset ι → ℝ) (a : ι → Finset ι → ℝ) :
    IsMassAllocation m a =
      ((∀ k F, 0 ≤ a k F) ∧
        (∀ F ∈ focalSets m, ∑ k ∈ F, a k F = m F) ∧
        (∀ k F, (k ∉ F ∨ F ∉ focalSets m) → a k F = 0)) :=
  (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsMassAllocation`. -/
@[grind =] theorem isMassAllocation_iff {m : Finset ι → ℝ} {a : ι → Finset ι → ℝ} :
    IsMassAllocation m a ↔
      (∀ k F, 0 ≤ a k F) ∧
        (∀ F ∈ focalSets m, ∑ k ∈ F, a k F = m F) ∧
        (∀ k F, (k ∉ F ∨ F ∉ focalSets m) → a k F = 0) :=
  (Iff.rfl)

/-- Nonnegativity of every entry `a k F` of a mass allocation. -/
theorem IsMassAllocation.nonneg {m : Finset ι → ℝ} {a : ι → Finset ι → ℝ}
    (ha : IsMassAllocation m a) (k : ι) (F : Finset ι) : 0 ≤ a k F :=
  ha.1 k F

/-- Focal-set mass preservation `∑ k ∈ F, a k F = m F` for a mass allocation. -/
theorem IsMassAllocation.sum_mem_eq {m : Finset ι → ℝ} {a : ι → Finset ι → ℝ}
    (ha : IsMassAllocation m a) {F : Finset ι} (hF : F ∈ focalSets m) :
    ∑ k ∈ F, a k F = m F :=
  ha.2.1 F hF

/-- Vanishing of a mass allocation outside `F`. -/
theorem IsMassAllocation.eq_zero_of_notMem {m : Finset ι → ℝ} {a : ι → Finset ι → ℝ}
    (ha : IsMassAllocation m a) {k : ι} {F : Finset ι} (hk : k ∉ F) : a k F = 0 :=
  ha.2.2 k F (Or.inl hk)

/-- Vanishing of a mass allocation outside `focalSets m`. -/
theorem IsMassAllocation.eq_zero_of_notMem_focalSets {m : Finset ι → ℝ} {a : ι → Finset ι → ℝ}
    (ha : IsMassAllocation m a) (k : ι) {F : Finset ι} (hF : F ∉ focalSets m) : a k F = 0 :=
  ha.2.2 k F (Or.inr hF)

/-- **Dempster's Mass-Splitting Equivalence**: for any mass function `m`, a distribution
`p : ι → ℝ` lies in `beliefCredalSet m` if and only if `p` arises as the marginal
`k ↦ ∑ F ∈ focalSets m, a k F` of some mass allocation `a` of `m`. -/
theorem mem_beliefCredalSet_iff_exists_isMassAllocation {m : Finset ι → ℝ}
    (hm : IsMassFunction m) {p : ι → ℝ} :
    p ∈ beliefCredalSet m ↔
      ∃ a : ι → Finset ι → ℝ, IsMassAllocation m a ∧ ∀ k, p k = ∑ F ∈ focalSets m, a k F := by
  classical
  constructor
  · intro hp
    let E := {e : ι × focalSets m // e.1 ∈ e.2.1}
    let A : Matrix E (ι ⊕ focalSets m) ℝ := Matrix.of fun e j ↦
      match j with
      | Sum.inl k => if k = e.1.1 then 1 else 0
      | Sum.inr F => if F = e.1.2 then 1 else 0
    let c : ι ⊕ focalSets m → ℝ := Sum.elim p fun F ↦ m F.1
    have hhom : ∀ x : ι ⊕ focalSets m → ℝ, A.mulVec x ≤ 0 → c ⬝ᵥ x ≤ 0 := by
      intro x hx
      let f : ι → ℝ := fun k ↦ x (Sum.inl k)
      let g : focalSets m → ℝ := fun F ↦ x (Sum.inr F)
      have hfg : ∀ F : focalSets m,
          g F ≤ -F.1.sup' (hm.nonempty_of_mem_focal F.2) f := by
        intro F
        rw [le_neg, Finset.sup'_le_iff]
        intro k hk
        have hrow := hx ⟨(k, F), hk⟩
        simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Pi.zero_apply] at hrow
        have hsum1 : ∑ k' : ι, (if k' = k then (1 : ℝ) else 0) * x (Sum.inl k') = f k := by
          simp [f]
        have hsum2 : ∑ F' : focalSets m,
            (if F' = F then (1 : ℝ) else 0) * x (Sum.inr F') = g F := by
          simp [g]
        rw [hsum1, hsum2] at hrow
        linarith
      have hdot : c ⬝ᵥ x = (∑ k : ι, p k * f k) + ∑ F : focalSets m, m F.1 * g F := by
        simp [c, f, g, dotProduct, Fintype.sum_sum_type]
      have hup : ∑ k : ι, p k * f k ≤
          ∑ F : focalSets m, m F.1 * F.1.sup' (hm.nonempty_of_mem_focal F.2) f := by
        rw [← beliefUpperExpectation_eq_sum_sup' hm f]
        exact sum_mul_le_beliefUpperExpectation m hp f
      have hmg : ∑ F : focalSets m, m F.1 * g F ≤
          -∑ F : focalSets m, m F.1 * F.1.sup' (hm.nonempty_of_mem_focal F.2) f := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun F _ ↦ ?_
        simpa [mul_neg] using mul_le_mul_of_nonneg_left (hfg F) (hm.nonneg F.1)
      linarith
    obtain ⟨u, hu, hAu⟩ := (A.farkas_homogeneous c).mpr hhom
    let a : ι → Finset ι → ℝ := fun k F ↦
      if h : F ∈ focalSets m then
        if hk : k ∈ F then u ⟨(k, ⟨F, h⟩), hk⟩ else 0
      else 0
    let eSwapF : E ≃ Σ G : focalSets m, {k : ι // k ∈ G.1} :=
      { toFun := fun e ↦ ⟨e.1.2, ⟨e.1.1, e.2⟩⟩
        invFun := fun s ↦ ⟨(s.2.1, s.1), s.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eSwapK : E ≃ Σ k : ι, {G : focalSets m // k ∈ G.1} :=
      { toFun := fun e ↦ ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
        invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine ⟨a, ⟨fun k F ↦ ?_, fun F hF ↦ ?_, fun k F hnot ↦ ?_⟩, fun k ↦ ?_⟩
    · dsimp only [a]; split_ifs <;> [exact hu _; exact le_rfl; exact le_rfl]
    · have hF_eq : (A.transpose.mulVec u) (Sum.inr ⟨F, hF⟩) = c (Sum.inr ⟨F, hF⟩) :=
        congrFun hAu _
      simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Sum.elim_inr] at hF_eq
      rw [← hF_eq, ← Equiv.sum_comp eSwapF.symm, Fintype.sum_sigma]
      simp only [eSwapF, Equiv.coe_fn_symm_mk, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
        Finset.sum_const_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort F]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [a]; rw [dite_eq_left hF, dite_eq_left k.2]
    · rcases hnot with hk | hF
      · by_cases hF₁ : F ∈ focalSets m
        · dsimp only [a]; rw [dite_eq_left hF₁, dite_eq_right hk]
        · dsimp only [a]; rw [dite_eq_right hF₁]
      · dsimp only [a]; rw [dite_eq_right hF]
    · have hk_eq : (A.transpose.mulVec u) (Sum.inl k) = c (Sum.inl k) := congrFun hAu _
      simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Sum.elim_inl] at hk_eq
      rw [← hk_eq, ← Equiv.sum_comp eSwapK.symm, Fintype.sum_sigma]
      simp only [eSwapK, Equiv.coe_fn_symm_mk, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
        Finset.sum_const_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      have hfilt : (∑ G : {G : focalSets m // k ∈ G.1}, u ⟨(k, G.1), G.2⟩) =
          ∑ G ∈ (focalSets m).attach, if k ∈ G.1 then a k G.1 else 0 := by
        rw [← Finset.univ_eq_attach, ← Finset.sum_filter,
          ← Finset.sum_coe_sort ((Finset.univ : Finset (focalSets m)).filter fun G ↦ k ∈ G.1)]
        refine Fintype.sum_equiv
          { toFun := fun G ↦ ⟨G.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.2⟩⟩
            invFun := fun G ↦ ⟨G.1, (Finset.mem_filter.mp G.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ fun G ↦ ?_
        change u ⟨(k, G.1), G.2⟩ =
          if h : G.1.1 ∈ focalSets m then
            if hk : k ∈ G.1.1 then u ⟨(k, ⟨G.1.1, h⟩), hk⟩ else 0
          else 0
        rw [dite_eq_left G.1.2, dite_eq_left G.2]
      rw [hfilt, Finset.sum_attach (s := focalSets m) (f := fun F ↦ if k ∈ F then a k F else 0)]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      by_cases hkF : k ∈ F
      · rw [ite_eq_left hkF]
      · rw [ite_eq_right hkF]; dsimp only [a]
        by_cases hF₁ : F ∈ focalSets m
        · rw [dite_eq_left hF₁, dite_eq_right hkF]
        · rw [dite_eq_right hF₁]
  · rintro ⟨a, ha, hp⟩
    rw [mem_beliefCredalSet_iff, isProbDist_iff]
    refine ⟨⟨fun k ↦ by rw [hp k]; exact Finset.sum_nonneg fun F _ ↦ ha.nonneg k F, ?_⟩,
      fun S ↦ ?_⟩
    · calc
        ∑ k : ι, p k = ∑ k : ι, ∑ F ∈ focalSets m, a k F :=
          Finset.sum_congr rfl fun k _ ↦ hp k
        _ = ∑ F ∈ focalSets m, ∑ k : ι, a k F := Finset.sum_comm
        _ = ∑ F ∈ focalSets m, ∑ k ∈ F, a k F :=
          Finset.sum_congr rfl fun F _ ↦ (Finset.sum_subset (Finset.subset_univ F)
            fun k _ hkF ↦ ha.eq_zero_of_notMem hkF).symm
        _ = ∑ F ∈ focalSets m, m F := Finset.sum_congr rfl fun F hF ↦ ha.sum_mem_eq hF
        _ = 1 := hm.sum_focalSets_eq_one
    · rw [beliefFn_eq_sum_focalSets hm.nonneg S, Finset.sum_filter]
      calc
        ∑ F ∈ focalSets m, (if F ⊆ S then m F else 0) ≤
            ∑ F ∈ focalSets m, ∑ k ∈ S, a k F := by
          refine Finset.sum_le_sum fun F hF ↦ ?_
          by_cases hFS : F ⊆ S
          · rw [ite_eq_left hFS, ← ha.sum_mem_eq hF]
            exact Finset.sum_le_sum_of_subset_of_nonneg hFS fun k _ _ ↦ ha.nonneg k F
          · rw [ite_eq_right hFS]
            exact Finset.sum_nonneg fun k _ ↦ ha.nonneg k F
        _ = ∑ k ∈ S, ∑ F ∈ focalSets m, a k F := Finset.sum_comm
        _ = ∑ k ∈ S, p k := Finset.sum_congr rfl fun k _ ↦ (hp k).symm

end MassAllocation

/-! ### 4. Descending OWA operator and uniform-subset mass functions -/

section DescOwaAndUniformSubset

/-- **Descending Ordered Weighted Averaging (OWA) operator** on `ι`: weights `w 0` through
`w (card ι - 1)` multiply the entries of `f : ι → ℝ` sorted in nonincreasing order. -/
noncomputable def descOwa {ι : Type*} [Fintype ι] (w : Fin (Fintype.card ι) → ℝ)
    (f : ι → ℝ) : ℝ :=
  PaperLib.Optimization.owaOp (w ∘ Fin.rev) (f ∘ (Fintype.equivFin ι).symm)

/-- Definitional formula for `PaperLib.ProbabilityTheory.descOwa`. -/
theorem descOwa_def {ι : Type*} [Fintype ι] (w : Fin (Fintype.card ι) → ℝ) (f : ι → ℝ) :
    descOwa w f = PaperLib.Optimization.owaOp (w ∘ Fin.rev) (f ∘ (Fintype.equivFin ι).symm) :=
  (rfl)

/-- Evaluation of `descOwa w f` along any nonincreasing enumeration `σ : Fin (card ι) ≃ ι`. -/
theorem descOwa_eq_sum_of_antitone {ι : Type*} [Fintype ι] (w : Fin (Fintype.card ι) → ℝ)
    {f : ι → ℝ} {σ : Fin (Fintype.card ι) ≃ ι} (hfσ : Antitone (f ∘ σ)) :
    descOwa w f = ∑ k : Fin (Fintype.card ι), w k * f (σ k) := by
  let π : Equiv.Perm (Fin (Fintype.card ι)) :=
    Fin.revPerm.trans (σ.trans (Fintype.equivFin ι))
  have hmono : Monotone ((f ∘ (Fintype.equivFin ι).symm) ∘ π) := by
    intro i j hij
    change f ((Fintype.equivFin ι).symm ((Fintype.equivFin ι) (σ j.rev))) ≥
      f ((Fintype.equivFin ι).symm ((Fintype.equivFin ι) (σ i.rev)))
    simp only [Equiv.symm_apply_apply]
    exact hfσ (Fin.rev_le_rev.mpr hij)
  rw [descOwa_def, ← PaperLib.Optimization.owaOp_comp_perm _ _ π,
    PaperLib.Optimization.owaOp_eq_sum_of_monotone _ hmono]
  have hcomp : (fun j : Fin (Fintype.card ι) ↦
      (w ∘ Fin.rev) j * ((f ∘ (Fintype.equivFin ι).symm) ∘ π) j) =
      fun j ↦ w j.rev * f (σ j.rev) := by
    ext j; simp [π]
  rw [hcomp]
  exact Equiv.sum_comp Fin.revPerm (fun k ↦ w k * f (σ k))

/-- Evaluation of `descOwa (w ∘ Fin.rev) f` along any nondecreasing enumeration `τ`. -/
theorem descOwa_rev_eq_sum_of_monotone {ι : Type*} [Fintype ι] (w : Fin (Fintype.card ι) → ℝ)
    {f : ι → ℝ} {τ : Fin (Fintype.card ι) ≃ ι} (hfτ : Monotone (f ∘ τ)) :
    descOwa (w ∘ Fin.rev) f = ∑ k : Fin (Fintype.card ι), w k * f (τ k) := by
  have hanti : Antitone (f ∘ (Fin.revPerm.trans τ)) := fun _ _ hij ↦
    hfτ (Fin.rev_le_rev.mpr hij)
  rw [descOwa_eq_sum_of_antitone (w ∘ Fin.rev) hanti]
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Function.comp_apply]
  exact Equiv.sum_comp Fin.revPerm (fun k ↦ w k * f (τ k))

/-- **Uniform `l`-subset mass function** assigning `(choose (card ι) l)⁻¹` to every `l`-element
subset of `ι` and `0` elsewhere. -/
noncomputable def uniformSubsetMass {ι : Type*} [Fintype ι] (l : ℕ) (A : Finset ι) : ℝ :=
  if A.card = l then ((Nat.choose (Fintype.card ι) l : ℝ))⁻¹ else 0

/-- Definitional formula for `PaperLib.ProbabilityTheory.uniformSubsetMass`. -/
theorem uniformSubsetMass_def {ι : Type*} [Fintype ι] (l : ℕ) :
    uniformSubsetMass (ι := ι) l =
      fun A ↦ if A.card = l then ((Nat.choose (Fintype.card ι) l : ℝ))⁻¹ else 0 :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.uniformSubsetMass`. -/
@[simp, grind =] theorem uniformSubsetMass_apply {ι : Type*} [Fintype ι] (l : ℕ)
    (A : Finset ι) :
    uniformSubsetMass l A =
      if A.card = l then ((Nat.choose (Fintype.card ι) l : ℝ))⁻¹ else 0 :=
  (rfl)

/-- When `1 ≤ l ≤ Fintype.card ι`, `uniformSubsetMass l` is a valid mass function. -/
theorem isMassFunction_uniformSubsetMass {ι : Type*} [Fintype ι] {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ Fintype.card ι) :
    IsMassFunction (uniformSubsetMass (ι := ι) l) := by
  rw [isMassFunction_iff]
  refine ⟨fun A ↦ ?_, ?_, ?_⟩
  · rw [uniformSubsetMass_apply]; split_ifs <;> [positivity; exact le_rfl]
  · rw [uniformSubsetMass_apply, Finset.card_empty, ite_eq_right (by omega)]
  · have hsum : ∑ A : Finset ι, uniformSubsetMass l A =
        ∑ _A ∈ (Finset.univ : Finset ι).powersetCard l,
          ((Nat.choose (Fintype.card ι) l : ℝ))⁻¹ := by
      rw [← Finset.univ_filter_card_eq ι l, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hpos : (0 : ℝ) < (Nat.choose (Fintype.card ι) l : ℝ) := by
      exact_mod_cast Nat.choose_pos hl2
    rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hpos.ne']

/-- When `l ≤ Fintype.card ι`, the focal sets of `uniformSubsetMass l` are `univ.powersetCard l`.
-/
theorem focalSets_uniformSubsetMass {ι : Type*} [Fintype ι] {l : ℕ}
    (hl2 : l ≤ Fintype.card ι) :
    focalSets (uniformSubsetMass (ι := ι) l) = Finset.univ.powersetCard l := by
  have hpos : (0 : ℝ) < (Nat.choose (Fintype.card ι) l : ℝ) := by
    exact_mod_cast Nat.choose_pos hl2
  ext F
  simp only [mem_focalSets_iff, Finset.mem_powersetCard, uniformSubsetMass_apply]
  split_ifs with hcard
  · simp [hcard, hpos]
  · simp [hcard]

private lemma card_filter_card_eq_sup'_symm {ι : Type*} [Fintype ι] {l : ℕ}
    {m : Finset ι → ℝ} (hm : IsMassFunction m)
    (hfocal : focalSets m = Finset.univ.powersetCard l)
    (hl1 : 1 ≤ l) (π : Fin (Fintype.card ι) ≃ ι) (i : Fin (Fintype.card ι)) :
    ((focalSets m).attach.filter fun F ↦
      F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm = i).card =
        Nat.choose i.1 (l - 1) := by
  classical
  have hmem_pi : ∀ F : focalSets m,
      F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm = i → π i ∈ F.1 := fun F hF ↦ by
    obtain ⟨x₀, hx₀, hsup⟩ := Finset.exists_mem_eq_sup' (hm.nonempty_of_mem_focal F.2) π.symm
    rw [← hF, hsup, π.apply_symm_apply]; exact hx₀
  have hbij_target :
      (((focalSets m).attach.filter fun F ↦
        F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm = i).card) =
      ((chainPrefix π i.castSucc).powersetCard (l - 1)).card := by
    refine Finset.card_bij (fun F _ ↦ F.1.erase (π i)) ?_ ?_ ?_
    · intro F hF
      have hF' := Finset.mem_filter.mp hF
      have hmem : F.1 ∈ Finset.univ.powersetCard l := by rw [← hfocal]; exact F.2
      rw [Finset.mem_powersetCard, Finset.card_erase_of_mem (hmem_pi F hF'.2),
        (Finset.mem_powersetCard.mp hmem).2]
      refine ⟨fun x hx ↦ ?_, rfl⟩
      have hne_symm : π.symm x ≠ i := fun h ↦
        (Finset.mem_erase.mp hx).1 (by rw [← h, π.apply_symm_apply])
      have hle : π.symm x ≤ i := hF'.2 ▸ Finset.le_sup' π.symm (Finset.mem_erase.mp hx).2
      rw [mem_chainPrefix_iff, Fin.val_castSucc]
      exact Fin.lt_def.mp (lt_of_le_of_ne hle hne_symm)
    · intro F₁ hF₁ F₂ hF₂ heq
      ext x
      rw [← Finset.insert_erase (hmem_pi F₁ (Finset.mem_filter.mp hF₁).2),
        ← Finset.insert_erase (hmem_pi F₂ (Finset.mem_filter.mp hF₂).2), heq]
    · intro G hG
      rw [Finset.mem_powersetCard] at hG
      have hnot : π i ∉ G := fun h ↦ notMem_chainPrefix_castSucc π i (hG.1 h)
      have hins : insert (π i) G ∈ focalSets m := by
        rw [hfocal, Finset.mem_powersetCard, Finset.card_insert_of_notMem hnot, hG.2]
        exact ⟨Finset.subset_univ _, Nat.sub_add_cancel hl1⟩
      refine ⟨⟨insert (π i) G, hins⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩,
        Finset.erase_insert hnot⟩
      apply le_antisymm
      · refine Finset.sup'_le (hm.nonempty_of_mem_focal hins) _ fun x hx ↦ ?_
        rcases Finset.mem_insert.mp hx with rfl | hxG
        · rw [π.symm_apply_apply]
        · have hlt := mem_chainPrefix_iff.mp (hG.1 hxG)
          rw [Fin.val_castSucc] at hlt; exact (Fin.lt_def.mpr hlt).le
      · simpa only [Equiv.symm_apply_apply] using
          Finset.le_sup' π.symm (Finset.mem_insert_self (π i) G)
  rw [hbij_target, Finset.card_powersetCard, card_chainPrefix, Fin.val_castSucc]

private lemma sum_uniformSubsetMass_ordered {ι : Type*} [Fintype ι] {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ Fintype.card ι) (π : Fin (Fintype.card ι) ≃ ι) (f : ι → ℝ) :
    ∑ F : focalSets (uniformSubsetMass l),
      uniformSubsetMass l F.1 *
        f (π (F.1.sup' ((isMassFunction_uniformSubsetMass hl1 hl2).nonempty_of_mem_focal F.2)
          π.symm)) =
      ∑ i : Fin (Fintype.card ι),
        ((Nat.choose i.1 (l - 1) : ℝ) / (Nat.choose (Fintype.card ι) l : ℝ)) * f (π i) := by
  classical
  have hm := isMassFunction_uniformSubsetMass (ι := ι) hl1 hl2
  have hfocal := focalSets_uniformSubsetMass (ι := ι) hl2
  have hfiber : ∀ F : focalSets (uniformSubsetMass l),
      uniformSubsetMass l F.1 *
        f (π (F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm)) =
      ∑ i : Fin (Fintype.card ι),
        if F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm = i then
          ((Nat.choose (Fintype.card ι) l : ℝ))⁻¹ * f (π i)
        else 0 := fun F ↦ by
    have hmem : F.1 ∈ Finset.univ.powersetCard l := by rw [← hfocal]; exact F.2
    have hcard : F.1.card = l := (Finset.mem_powersetCard.mp hmem).2
    rw [uniformSubsetMass_apply, ite_eq_left hcard]
    simp
  calc
    ∑ F : focalSets (uniformSubsetMass l),
        uniformSubsetMass l F.1 * f (π (F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm))
      = ∑ F : focalSets (uniformSubsetMass l), ∑ i : Fin (Fintype.card ι),
          if F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm = i then
            ((Nat.choose (Fintype.card ι) l : ℝ))⁻¹ * f (π i)
          else 0 := Finset.sum_congr rfl fun F _ ↦ hfiber F
    _ = ∑ i : Fin (Fintype.card ι), ∑ F : focalSets (uniformSubsetMass l),
          if F.1.sup' (hm.nonempty_of_mem_focal F.2) π.symm = i then
            ((Nat.choose (Fintype.card ι) l : ℝ))⁻¹ * f (π i)
          else 0 := Finset.sum_comm
    _ = ∑ i : Fin (Fintype.card ι),
          ((Nat.choose i.1 (l - 1) : ℝ) / (Nat.choose (Fintype.card ι) l : ℝ)) * f (π i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.univ_eq_attach, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_filter_card_eq_sup'_symm hm hfocal hl1 π i]
        simp only [div_eq_inv_mul, mul_assoc]; ring

/-- **Proposition 1 (Upper Expectation of Uniform `l`-Subset Mass)**: for `1 ≤ l ≤ card ι`,
`beliefUpperExpectation (uniformSubsetMass l) f` equals the descending OWA operator with weights
`k ↦ choose (card ι - (k.1 + 1)) (l - 1) / choose (card ι) l`. -/
theorem beliefUpperExpectation_uniformSubsetMass {ι : Type*} [Fintype ι] {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ Fintype.card ι) (f : ι → ℝ) :
    beliefUpperExpectation (uniformSubsetMass l) f =
      descOwa (fun k ↦ (Nat.choose (Fintype.card ι - (k.1 + 1)) (l - 1) : ℝ) /
        (Nat.choose (Fintype.card ι) l : ℝ)) f := by
  classical
  have hm := isMassFunction_uniformSubsetMass (ι := ι) hl1 hl2
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone f
  rw [beliefUpperExpectation_eq_sum_sup' hm f]
  have hsup_eq :
      ∑ F : focalSets (uniformSubsetMass l),
        uniformSubsetMass l F.1 * F.1.sup' (hm.nonempty_of_mem_focal F.2) f =
      ∑ F : focalSets (uniformSubsetMass l),
        uniformSubsetMass l F.1 * f (τ (F.1.sup' (hm.nonempty_of_mem_focal F.2) τ.symm)) :=
    Finset.sum_congr rfl fun F _ ↦ by
      rw [apply_sup'_symm_eq_sup'_of_monotone τ hτ (hm.nonempty_of_mem_focal F.2)]
  rw [hsup_eq, sum_uniformSubsetMass_ordered hl1 hl2 τ f]
  let w : Fin (Fintype.card ι) → ℝ := fun k ↦
    (Nat.choose (Fintype.card ι - (k.1 + 1)) (l - 1) : ℝ) /
      (Nat.choose (Fintype.card ι) l : ℝ)
  have hanti : Antitone (f ∘ (Fin.revPerm.trans τ)) := fun _ _ hij ↦
    hτ (Fin.rev_le_rev.mpr hij)
  rw [descOwa_eq_sum_of_antitone w hanti, ← Equiv.sum_comp Fin.revPerm
    (fun k ↦ w k * f ((Fin.revPerm.trans τ) k))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : Fintype.card ι - (i.rev.1 + 1) = i.1 := by rw [Fin.val_rev]; omega
  simp only [w, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, hval]

/-- **Proposition 1 (Lower Expectation of Uniform `l`-Subset Mass)**: for `1 ≤ l ≤ card ι`,
`beliefLowerExpectation (uniformSubsetMass l) f` equals the descending OWA operator with reversed
weights `w ∘ Fin.rev`. -/
theorem beliefLowerExpectation_uniformSubsetMass {ι : Type*} [Fintype ι] {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ Fintype.card ι) (f : ι → ℝ) :
    beliefLowerExpectation (uniformSubsetMass l) f =
      descOwa ((fun k ↦ (Nat.choose (Fintype.card ι - (k.1 + 1)) (l - 1) : ℝ) /
        (Nat.choose (Fintype.card ι) l : ℝ)) ∘ Fin.rev) f := by
  classical
  have hm := isMassFunction_uniformSubsetMass (ι := ι) hl1 hl2
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone f
  rw [beliefLowerExpectation_eq_sum_inf' hm f]
  have hinf_eq :
      ∑ F : focalSets (uniformSubsetMass l),
        uniformSubsetMass l F.1 * F.1.inf' (hm.nonempty_of_mem_focal F.2) f =
      ∑ F : focalSets (uniformSubsetMass l),
        uniformSubsetMass l F.1 * f (σ (F.1.sup' (hm.nonempty_of_mem_focal F.2) σ.symm)) :=
    Finset.sum_congr rfl fun F _ ↦ by
      rw [apply_sup'_symm_eq_inf'_of_antitone σ hσ (hm.nonempty_of_mem_focal F.2)]
  rw [hinf_eq, sum_uniformSubsetMass_ordered hl1 hl2 σ f, descOwa_eq_sum_of_antitone _ hσ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : Fintype.card ι - (i.rev.1 + 1) = i.1 := by rw [Fin.val_rev]; omega
  simp only [Function.comp_apply, hval]

end DescOwaAndUniformSubset

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete three-element mass function on `Fin 3` assigning `1 / 2` to `{0}` and `1 / 2` to
`{1, 2}`. -/
noncomputable def twoFocalMassFin3 (A : Finset (Fin 3)) : ℝ :=
  if A = {0} then 1 / 2 else if A = {1, 2} then 1 / 2 else 0

/-- Definitional formula for `PaperLib.ProbabilityTheory.twoFocalMassFin3`. -/
theorem twoFocalMassFin3_def :
    twoFocalMassFin3 = fun A : Finset (Fin 3) ↦
      if A = {0} then (1 / 2 : ℝ) else if A = {1, 2} then 1 / 2 else 0 :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.twoFocalMassFin3`. -/
@[simp, grind =] theorem twoFocalMassFin3_apply (A : Finset (Fin 3)) :
    twoFocalMassFin3 A =
      if A = {0} then (1 / 2 : ℝ) else if A = {1, 2} then 1 / 2 else 0 :=
  (rfl)

/-- `twoFocalMassFin3` is a valid mass function on `Fin 3`. -/
theorem isMassFunction_twoFocalMassFin3 : IsMassFunction twoFocalMassFin3 := by
  rw [isMassFunction_iff]
  refine ⟨fun A ↦ ?_, ?_, ?_⟩
  · rw [twoFocalMassFin3_apply]; split_ifs <;> norm_num
  · rw [twoFocalMassFin3_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
  · have hne : ({0} : Finset (Fin 3)) ≠ {1, 2} := by decide
    have hsplit : ∀ A : Finset (Fin 3),
        twoFocalMassFin3 A =
          (if A = {0} then (1 / 2 : ℝ) else 0) + (if A = {1, 2} then 1 / 2 else 0) :=
      fun A ↦ by
        rw [twoFocalMassFin3_apply]
        by_cases h1 : A = {0}
        · simp [h1, hne]
        · simp [h1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp; norm_num

/-- Exact focal set collection `{{0}, {1, 2}}` of `twoFocalMassFin3`. -/
theorem focalSets_twoFocalMassFin3 :
    focalSets twoFocalMassFin3 =
      ({({0} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))) := by
  ext F
  rw [mem_focalSets_iff, twoFocalMassFin3_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : F = {0}
  · simp [h1]
  · by_cases h2 : F = {1, 2}
    · simp [h2]
    · simp [h1, h2]

private lemma twoFocalMassFin3_belief_bounds {p : Fin 3 → ℝ}
    (hp : p ∈ beliefCredalSet twoFocalMassFin3) :
    p 0 = 1 / 2 ∧ p 1 + p 2 = 1 / 2 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 := by
  have hsum : p 0 + p 1 + p 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hp.1.sum_eq_one
  have h0 : 1 / 2 ≤ p 0 := by
    have hb := hp.2 {0}
    have hbel : beliefFn twoFocalMassFin3 {0} = 1 / 2 := by
      rw [beliefFn_eq_sum_focalSets isMassFunction_twoFocalMassFin3.nonneg,
        focalSets_twoFocalMassFin3]
      rw [show (({({0} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))).filter
          (· ⊆ {0})) = {({0} : Finset (Fin 3))} by decide, Finset.sum_singleton]; simp
    rw [hbel, Finset.sum_singleton] at hb; exact hb
  have h12 : 1 / 2 ≤ p 1 + p 2 := by
    have hb := hp.2 {1, 2}
    have hbel : beliefFn twoFocalMassFin3 {1, 2} = 1 / 2 := by
      rw [beliefFn_eq_sum_focalSets isMassFunction_twoFocalMassFin3.nonneg,
        focalSets_twoFocalMassFin3]
      rw [show (({({0} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))).filter
          (· ⊆ {1, 2})) = {({1, 2} : Finset (Fin 3))} by decide, Finset.sum_singleton]
      simp [show ({1, 2} : Finset (Fin 3)) ≠ {0} by decide]
    have hsum12 : ∑ k ∈ ({1, 2} : Finset (Fin 3)), p k = p 1 + p 2 := by
      rw [show ({1, 2} : Finset (Fin 3)) = insert 1 {2} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton]
    linarith
  exact ⟨by linarith, by linarith, hp.1.nonneg 1, hp.1.nonneg 2⟩

private lemma twoFocalMassFin3_witness_mem (p0 p1 p2 : ℝ) (hp0 : p0 = 1 / 2)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 = 1 / 2) :
    ![p0, p1, p2] ∈ beliefCredalSet twoFocalMassFin3 := by
  let a : Fin 3 → Finset (Fin 3) → ℝ := fun k F ↦
    if F = {0} ∧ k = 0 then 1 / 2
    else if F = {1, 2} ∧ k = 1 then p1
    else if F = {1, 2} ∧ k = 2 then p2 else 0
  have hne : ({0} : Finset (Fin 3)) ≠ {1, 2} := by decide
  refine (mem_beliefCredalSet_iff_exists_isMassAllocation isMassFunction_twoFocalMassFin3).mpr
    ⟨a, ⟨fun k F ↦ by dsimp only [a]; split_ifs <;> linarith, fun F hF ↦ ?_, fun k F hnot ↦ ?_⟩,
      fun k ↦ ?_⟩
  · rw [focalSets_twoFocalMassFin3, Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · simp [a]
    · rw [show ({1, 2} : Finset (Fin 3)) = insert 1 {2} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [a, hne.symm, hp12]
  · dsimp only [a]; split_ifs with h1 h2 h3
    · rcases hnot with hk | hF
      · exact False.elim (hk (by rw [h1.1, h1.2]; simp))
      · rw [focalSets_twoFocalMassFin3] at hF; simp [h1.1] at hF
    · rcases hnot with hk | hF
      · exact False.elim (hk (by rw [h2.1, h2.2]; decide))
      · rw [focalSets_twoFocalMassFin3] at hF; simp [h2.1] at hF
    · rcases hnot with hk | hF
      · exact False.elim (hk (by rw [h3.1, h3.2]; decide))
      · rw [focalSets_twoFocalMassFin3] at hF; simp [h3.1] at hF
    · rfl
  · rw [focalSets_twoFocalMassFin3, Finset.sum_pair hne]
    fin_cases k <;> simp [a, hne, hne.symm, hp0]

/-- Upper expectation of `![1, 10, 0]` under `twoFocalMassFin3` equals `11 / 2`. -/
theorem beliefUpperExpectation_twoFocalMassFin3 :
    beliefUpperExpectation twoFocalMassFin3 ![(1 : ℝ), 10, 0] = 11 / 2 := by
  apply le_antisymm
  · refine beliefUpperExpectation_le isMassFunction_twoFocalMassFin3 fun p hp ↦ ?_
    obtain ⟨h0, h12, _, hp2⟩ := twoFocalMassFin3_belief_bounds hp
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · have hmem := twoFocalMassFin3_witness_mem (1 / 2) (1 / 2) 0 rfl (by norm_num) le_rfl
      (by norm_num)
    have hle := sum_mul_le_beliefUpperExpectation twoFocalMassFin3 hmem ![(1 : ℝ), 10, 0]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hle; linarith

/-- Lower expectation of `![1, 10, 0]` under `twoFocalMassFin3` equals `1 / 2`. -/
theorem beliefLowerExpectation_twoFocalMassFin3 :
    beliefLowerExpectation twoFocalMassFin3 ![(1 : ℝ), 10, 0] = 1 / 2 := by
  apply le_antisymm
  · have hmem := twoFocalMassFin3_witness_mem (1 / 2) 0 (1 / 2) rfl le_rfl (by norm_num)
      (by norm_num)
    have hle := beliefLowerExpectation_le_sum_mul twoFocalMassFin3 hmem ![(1 : ℝ), 10, 0]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hle; linarith
  · refine le_beliefLowerExpectation isMassFunction_twoFocalMassFin3 fun p hp ↦ ?_
    obtain ⟨h0, _, hp1, _⟩ := twoFocalMassFin3_belief_bounds hp
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith

/-- Strict Knightian gap on `Fin 3`: `beliefLowerExpectation twoFocalMassFin3 ![1, 10, 0] <
beliefUpperExpectation twoFocalMassFin3 ![1, 10, 0]`. -/
theorem beliefLowerExpectation_lt_beliefUpperExpectation_twoFocalMassFin3 :
    beliefLowerExpectation twoFocalMassFin3 ![(1 : ℝ), 10, 0] <
      beliefUpperExpectation twoFocalMassFin3 ![(1 : ℝ), 10, 0] := by
  rw [beliefLowerExpectation_twoFocalMassFin3, beliefUpperExpectation_twoFocalMassFin3]; norm_num

/-- Explicit Dempster mass-allocation witness for `![1 / 2, 1 / 4, 1 / 4]` in
`beliefCredalSet twoFocalMassFin3`. -/
theorem exists_isMassAllocation_twoFocalMassFin3 :
    ∃ a : Fin 3 → Finset (Fin 3) → ℝ,
      IsMassAllocation twoFocalMassFin3 a ∧
        (∀ k, ![(1 / 2 : ℝ), 1 / 4, 1 / 4] k = ∑ F ∈ focalSets twoFocalMassFin3, a k F) ∧
        ![(1 / 2 : ℝ), 1 / 4, 1 / 4] ∈ beliefCredalSet twoFocalMassFin3 := by
  have hmem := twoFocalMassFin3_witness_mem (1 / 2) (1 / 4) (1 / 4) rfl (by norm_num) (by norm_num)
    (by norm_num)
  exact (mem_beliefCredalSet_iff_exists_isMassAllocation isMassFunction_twoFocalMassFin3).mp hmem
    |> fun ⟨a, ha, hmgn⟩ ↦ ⟨a, ha, hmgn, hmem⟩

/-- Sharpness of `1 ≤ l` in `isMassFunction_uniformSubsetMass`: on any finite type `ι`,
`uniformSubsetMass 0 ∅ = 1`, violating `m ∅ = 0`. -/
theorem not_isMassFunction_uniformSubsetMass_zero (ι : Type*) [Fintype ι] :
    ¬ IsMassFunction (uniformSubsetMass (ι := ι) 0) := fun hm ↦ by
  have h0 : uniformSubsetMass (ι := ι) 0 ∅ = 1 := by simp
  linarith [hm.map_empty]

/-- `[Nontrivial]` separation witness for belief functions: there exists a nontrivial finite type
carrying a mass function and observable with strict gap between lower and upper expectations. -/
theorem exists_nontrivial_beliefLowerExpectation_lt_beliefUpperExpectation :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (m : Finset ι → ℝ) (f : ι → ℝ),
      IsMassFunction m ∧ beliefLowerExpectation m f < beliefUpperExpectation m f :=
  ⟨Fin 3, inferInstance, inferInstance, twoFocalMassFin3, ![1, 10, 0],
    isMassFunction_twoFocalMassFin3,
    beliefLowerExpectation_lt_beliefUpperExpectation_twoFocalMassFin3⟩

end Witnesses

end PaperLib.ProbabilityTheory
