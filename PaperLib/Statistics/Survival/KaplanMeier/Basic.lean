module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Finite-Sample Counting Processes, Nelson–Aalen, Kaplan–Meier, and Greenwood Estimators

Foundational finite-sample counting processes (`atRiskCount`, `eventCountAt`, `cumEventCount`,
`eventTimeFinset`), the Nelson–Aalen cumulative hazard estimator (`nelsonAalen`), the Kaplan–Meier
product-limit survival estimator (`kaplanMeier`), and Greenwood's variance estimator
(`greenwoodVar`) for right-censored survival observations `(t_i, δ_i)_{i ∈ ι}` indexed by any
`Fintype` without tie-breaking or ordering assumptions, together with their monotonicity, range,
positivity, reindexing invariance, right-continuity, left-limit, and jump properties.

## Main declarations

- `ProbabilityTheory.atRiskCount`, `ProbabilityTheory.eventCountAt`,
  `ProbabilityTheory.cumEventCount`, `ProbabilityTheory.eventTimeFinset`: finite-sample at-risk
  cardinality, pointwise and cumulative uncensored event counts, and distinct observed event-time
  set.
- `ProbabilityTheory.nelsonAalen`, `ProbabilityTheory.kaplanMeier`,
  `ProbabilityTheory.greenwoodVar`: Nelson–Aalen cumulative hazard, Kaplan–Meier product-limit
  survival, and Greenwood plug-in variance estimators.
- `ProbabilityTheory.cumEventCount_eq_sum_eventCountAt`: fiber decomposition of the cumulative
  uncensored event count over `eventTimeFinset`.
- `ProbabilityTheory.monotone_nelsonAalen`, `ProbabilityTheory.rightContinuous_nelsonAalen`,
  `ProbabilityTheory.leftLim_nelsonAalen`, `ProbabilityTheory.nelsonAalen_sub_leftLim`:
  monotonicity, right-continuity, left limit, and jump identity for the Nelson–Aalen estimator.
- `ProbabilityTheory.antitone_kaplanMeier`, `ProbabilityTheory.kaplanMeier_pos_iff`,
  `ProbabilityTheory.rightContinuous_kaplanMeier`, `ProbabilityTheory.leftLim_kaplanMeier`,
  `ProbabilityTheory.kaplanMeier_eq_leftLim_mul`: monotonicity, exact positivity criterion,
  right-continuity, left limit, and multiplicative jump identity for the Kaplan–Meier estimator.
- `ProbabilityTheory.greenwoodVar_nonneg`, `ProbabilityTheory.greenwoodVar_comp_equiv`:
  nonnegativity and permutation invariance of Greenwood's variance estimator.
-/

public section

open Filter Function Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Finite-sample counting processes, Nelson–Aalen, Kaplan–Meier, and Greenwood variance -/

section CountingAndEstimators

/-- Finite-sample at-risk count $Y(u) = |\{i \in \iota : u \le t_i\}|$ at threshold `u`. -/
noncomputable def atRiskCount {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ u ≤ t i).card

/-- Definitional expansion of `atRiskCount`. -/
theorem atRiskCount_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) :
    atRiskCount t u = (Finset.univ.filter fun i ↦ u ≤ t i).card := by rfl

/-- On an empty index type, `atRiskCount` vanishes. -/
@[simp, grind =]
theorem atRiskCount_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (t : ι → ℝ) (u : ℝ) :
    atRiskCount t u = 0 := by
  simp [atRiskCount_def]

/-- Reindexing invariance of `atRiskCount` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem atRiskCount_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (u : ℝ) :
    atRiskCount (t ∘ e) u = atRiskCount t u := by
  rw [atRiskCount_def, atRiskCount_def]
  exact Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)

/-- Pointwise uncensored event multiplicity
$d(u) = |\{i \in \iota : t_i = u \wedge \delta_i = \mathrm{true}\}|$. -/
noncomputable def eventCountAt {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ t i = u ∧ δ i = true).card

/-- Definitional expansion of `eventCountAt`. -/
theorem eventCountAt_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    eventCountAt t δ u = (Finset.univ.filter fun i ↦ t i = u ∧ δ i = true).card := by rfl

/-- On an empty index type, `eventCountAt` vanishes. -/
@[simp, grind =]
theorem eventCountAt_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    eventCountAt t δ u = 0 := by
  simp [eventCountAt_def]

/-- Under all-censored observations (`δ = fun _ ↦ false`), `eventCountAt` vanishes. -/
@[simp, grind =]
theorem eventCountAt_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) :
    eventCountAt t (fun _ ↦ false) u = 0 := by
  simp [eventCountAt_def]

/-- Under complete observation (`δ = fun _ ↦ true`), `eventCountAt` counts observations equal to
`u`. -/
theorem eventCountAt_true {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) :
    eventCountAt t (fun _ ↦ true) u = (Finset.univ.filter fun i ↦ t i = u).card := by
  simp [eventCountAt_def]

/-- Reindexing invariance of `eventCountAt` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem eventCountAt_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    eventCountAt (t ∘ e) (δ ∘ e) u = eventCountAt t δ u := by
  rw [eventCountAt_def, eventCountAt_def]
  exact Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)

/-- Cumulative uncensored event count
$N(x) = |\{i \in \iota : t_i \le x \wedge \delta_i = \mathrm{true}\}|$. -/
noncomputable def cumEventCount {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ t i ≤ x ∧ δ i = true).card

/-- Definitional expansion of `cumEventCount`. -/
theorem cumEventCount_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    cumEventCount t δ x = (Finset.univ.filter fun i ↦ t i ≤ x ∧ δ i = true).card := by rfl

/-- On an empty index type, `cumEventCount` vanishes. -/
@[simp, grind =]
theorem cumEventCount_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    cumEventCount t δ x = 0 := by
  simp [cumEventCount_def]

/-- Under all-censored observations (`δ = fun _ ↦ false`), `cumEventCount` vanishes. -/
@[simp, grind =]
theorem cumEventCount_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    cumEventCount t (fun _ ↦ false) x = 0 := by
  simp [cumEventCount_def]

/-- Under complete observation (`δ = fun _ ↦ true`), `cumEventCount` counts observations at most
`x`. -/
theorem cumEventCount_true {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    cumEventCount t (fun _ ↦ true) x = (Finset.univ.filter fun i ↦ t i ≤ x).card := by
  simp [cumEventCount_def]

/-- Reindexing invariance of `cumEventCount` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem cumEventCount_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    cumEventCount (t ∘ e) (δ ∘ e) x = cumEventCount t δ x := by
  rw [cumEventCount_def, cumEventCount_def]
  exact Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)

/-- Distinct observed uncensored event-time finite set
$\mathcal{D}(t, \delta) = \{t_i : i \in \iota,\; \delta_i = \mathrm{true}\}$. -/
noncomputable def eventTimeFinset {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) : Finset ℝ :=
  (Finset.univ.filter fun i ↦ δ i = true).image t

/-- Definitional expansion of `eventTimeFinset`. -/
theorem eventTimeFinset_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) :
    eventTimeFinset t δ = (Finset.univ.filter fun i ↦ δ i = true).image t := by rfl

/-- Membership characterization for `eventTimeFinset t δ`. -/
@[simp, grind =]
theorem mem_eventTimeFinset_iff {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {u : ℝ} :
    u ∈ eventTimeFinset t δ ↔ ∃ i, δ i = true ∧ t i = u := by
  simp [eventTimeFinset_def]

/-- On an empty index type, `eventTimeFinset` is empty. -/
@[simp, grind =]
theorem eventTimeFinset_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) :
    eventTimeFinset t δ = ∅ := by
  simp [eventTimeFinset_def]

/-- Under all-censored observations (`δ = fun _ ↦ false`), `eventTimeFinset` is empty. -/
@[simp, grind =]
theorem eventTimeFinset_false {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    eventTimeFinset t (fun _ ↦ false) = ∅ := by
  simp [eventTimeFinset_def]

/-- Under complete observation (`δ = fun _ ↦ true`), `eventTimeFinset` is the full image of `t`. -/
theorem eventTimeFinset_true {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    eventTimeFinset t (fun _ ↦ true) = Finset.univ.image t := by
  simp [eventTimeFinset_def]

/-- Reindexing invariance of `eventTimeFinset` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem eventTimeFinset_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) :
    eventTimeFinset (t ∘ e) (δ ∘ e) = eventTimeFinset t δ := by
  ext u
  simp only [mem_eventTimeFinset_iff, Function.comp_apply]
  exact ⟨fun ⟨i, hδ, ht⟩ ↦ ⟨e i, hδ, ht⟩,
    fun ⟨j, hδ, ht⟩ ↦ ⟨e.symm j, by simpa using hδ, by simpa using ht⟩⟩

/-- Nelson–Aalen cumulative hazard estimator
$\widehat{\Lambda}_{\mathrm{NA}}(t, \delta; x) =
\sum_{u \in \mathcal{D}(t, \delta) \cap (-\infty, x]} d(u) / Y(u)$. -/
noncomputable def nelsonAalen {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x), (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)

/-- Definitional expansion of `nelsonAalen`. -/
theorem nelsonAalen_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    nelsonAalen t δ x =
      ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
        (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) := by rfl

/-- On an empty index type, `nelsonAalen` vanishes. -/
@[simp, grind =]
theorem nelsonAalen_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    nelsonAalen t δ x = 0 := by
  simp [nelsonAalen_def]

/-- Under all-censored observations (`δ = fun _ ↦ false`), `nelsonAalen` vanishes. -/
@[simp, grind =]
theorem nelsonAalen_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    nelsonAalen t (fun _ ↦ false) x = 0 := by
  simp [nelsonAalen_def]

/-- Kaplan–Meier product-limit survival estimator
$\widehat{S}_{\mathrm{KM}}(t, \delta; x) =
\prod_{u \in \mathcal{D}(t, \delta) \cap (-\infty, x]} (1 - d(u) / Y(u))$. -/
noncomputable def kaplanMeier {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  ∏ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
    (1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ))

/-- Definitional expansion of `kaplanMeier`. -/
theorem kaplanMeier_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    kaplanMeier t δ x =
      ∏ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
        (1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) := by rfl

/-- On an empty index type, `kaplanMeier` evaluates to `1`. -/
@[simp, grind =]
theorem kaplanMeier_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    kaplanMeier t δ x = 1 := by
  simp [kaplanMeier_def]

/-- Under all-censored observations (`δ = fun _ ↦ false`), `kaplanMeier` evaluates to `1`. -/
@[simp, grind =]
theorem kaplanMeier_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    kaplanMeier t (fun _ ↦ false) x = 1 := by
  simp [kaplanMeier_def]

/-- Greenwood plug-in variance estimator
$\widehat{V}_{\mathrm{GW}}(t, \delta; x) = \widehat{S}_{\mathrm{KM}}(t, \delta; x)^2
\sum_{u \in \mathcal{D}(t, \delta) \cap (-\infty, x]} \frac{d(u)}{Y(u)(Y(u) - d(u))}$. -/
noncomputable def greenwoodVar {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  kaplanMeier t δ x ^ 2 *
    ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
      (eventCountAt t δ u : ℝ) /
        ((atRiskCount t u : ℝ) * ((atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ)))

/-- Definitional expansion of `greenwoodVar`. -/
theorem greenwoodVar_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    greenwoodVar t δ x =
      kaplanMeier t δ x ^ 2 *
        ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
          (eventCountAt t δ u : ℝ) /
            ((atRiskCount t u : ℝ) * ((atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ))) := by rfl

/-- On an empty index type, `greenwoodVar` vanishes. -/
@[simp, grind =]
theorem greenwoodVar_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    greenwoodVar t δ x = 0 := by
  simp [greenwoodVar_def]

/-- Under all-censored observations (`δ = fun _ ↦ false`), `greenwoodVar` vanishes. -/
@[simp, grind =]
theorem greenwoodVar_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    greenwoodVar t (fun _ ↦ false) x = 0 := by
  simp [greenwoodVar_def]

/-- Whenever `kaplanMeier t δ x = 0`, `greenwoodVar t δ x` vanishes via its outer squared factor. -/
theorem greenwoodVar_of_kaplanMeier_eq_zero {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {x : ℝ} (h0 : kaplanMeier t δ x = 0) :
    greenwoodVar t δ x = 0 := by
  simp [greenwoodVar_def, h0]

end CountingAndEstimators

/-! ### Counting-process inequalities, monotonicity, jumps, positivity, and reindexing -/

section StructuralProperties

variable {ι : Type*} [Fintype ι]

/-- The finite-sample at-risk count `u ↦ atRiskCount t u` is antitone on `ℝ`. -/
theorem antitone_atRiskCount (t : ι → ℝ) : Antitone (atRiskCount t) := by
  intro u₁ u₂ hu
  rw [atRiskCount_def, atRiskCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hu.trans hi

/-- At every time `u`, the uncensored event count is bounded by the at-risk count. -/
theorem eventCountAt_le_atRiskCount (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    eventCountAt t δ u ≤ atRiskCount t u := by
  rw [eventCountAt_def, atRiskCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1.ge

/-- At every threshold `u`, `atRiskCount t u` is at most `Fintype.card ι`. -/
theorem atRiskCount_le_card (t : ι → ℝ) (u : ℝ) : atRiskCount t u ≤ Fintype.card ι := by
  rw [atRiskCount_def]
  exact Finset.card_filter_le _ _

/-- The cumulative uncensored event count `x ↦ cumEventCount t δ x` is monotone on `ℝ`. -/
theorem monotone_cumEventCount (t : ι → ℝ) (δ : ι → Bool) : Monotone (cumEventCount t δ) := by
  intro x₁ x₂ hx
  rw [cumEventCount_def, cumEventCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1.trans hx, hi.2⟩

/-- At every horizon `x`, `cumEventCount t δ x` is at most `Fintype.card ι`. -/
theorem cumEventCount_le_card (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    cumEventCount t δ x ≤ Fintype.card ι := by
  rw [cumEventCount_def]
  exact Finset.card_filter_le _ _

/-- Every observed uncensored event time `u ∈ eventTimeFinset t δ` has `1 ≤ eventCountAt t δ u`. -/
theorem one_le_eventCountAt_of_mem_eventTimeFinset {t : ι → ℝ} {δ : ι → Bool} {u : ℝ}
    (hu : u ∈ eventTimeFinset t δ) : 1 ≤ eventCountAt t δ u := by
  obtain ⟨i, hδ, hti⟩ := mem_eventTimeFinset_iff.mp hu
  rw [eventCountAt_def]
  exact Finset.one_le_card.mpr ⟨i, by simp [hti, hδ]⟩

/-- Every observed uncensored event time `u ∈ eventTimeFinset t δ` has `0 < atRiskCount t u`. -/
theorem atRiskCount_pos_of_mem_eventTimeFinset {t : ι → ℝ} {δ : ι → Bool} {u : ℝ}
    (hu : u ∈ eventTimeFinset t δ) : 0 < atRiskCount t u :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one
    ((one_le_eventCountAt_of_mem_eventTimeFinset hu).trans (eventCountAt_le_atRiskCount t δ u))

/-- Outside `eventTimeFinset t δ`, the pointwise uncensored event count vanishes. -/
theorem eventCountAt_eq_zero_of_notMem_eventTimeFinset {t : ι → ℝ} {δ : ι → Bool} {u : ℝ}
    (hu : u ∉ eventTimeFinset t δ) : eventCountAt t δ u = 0 := by
  rw [eventCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨hti, hδ⟩
  exact hu (mem_eventTimeFinset_iff.mpr ⟨i, hδ, hti⟩)

/-- Characterization of `eventTimeFinset t δ` by positivity of `eventCountAt t δ u`. -/
theorem mem_eventTimeFinset_iff_one_le_eventCountAt {t : ι → ℝ} {δ : ι → Bool} {u : ℝ} :
    u ∈ eventTimeFinset t δ ↔ 1 ≤ eventCountAt t δ u :=
  ⟨one_le_eventCountAt_of_mem_eventTimeFinset, fun h ↦
    by_contra fun hu ↦ by simp [eventCountAt_eq_zero_of_notMem_eventTimeFinset hu] at h⟩

/-- Fiber decomposition of the cumulative uncensored event count over `eventTimeFinset t δ`. -/
theorem cumEventCount_eq_sum_eventCountAt (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    cumEventCount t δ x = ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x), eventCountAt t δ u := by
  classical
  let A : Finset ι := Finset.univ.filter fun i ↦ t i ≤ x ∧ δ i = true
  have himg : A.image t = (eventTimeFinset t δ).filter (· ≤ x) := by
    ext u
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_eventTimeFinset_iff]
    exact ⟨fun ⟨i, ⟨hle, hδ⟩, htu⟩ ↦ ⟨⟨i, hδ, htu⟩, htu ▸ hle⟩,
      fun ⟨⟨i, hδ, htu⟩, hle⟩ ↦ ⟨i, ⟨htu.symm ▸ hle, hδ⟩, htu⟩⟩
  rw [cumEventCount_def, show (Finset.univ.filter fun i ↦ t i ≤ x ∧ δ i = true) = A from rfl,
    Finset.card_eq_sum_card_image t A, himg]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hux : u ≤ x := (Finset.mem_filter.mp hu).2
  rw [eventCountAt_def]
  congr 1
  ext i
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨_, hδ⟩, htu⟩ ↦ ⟨htu, hδ⟩, fun ⟨htu, hδ⟩ ↦ ⟨⟨htu.symm ▸ hux, hδ⟩, htu⟩⟩

/-- Pointwise empirical hazard ratio `d(u) / Y(u)` is everywhere nonnegative. -/
theorem eventCountAt_div_atRiskCount_nonneg (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    0 ≤ (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) := by
  positivity

/-- Pointwise empirical hazard ratio `d(u) / Y(u)` is everywhere bounded above by `1`. -/
theorem eventCountAt_div_atRiskCount_le_one (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos (atRiskCount t u) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (eventCountAt_le_atRiskCount t δ u)

/-- At every `u ∈ eventTimeFinset t δ`, the empirical hazard jump `d(u) / Y(u)` is positive. -/
theorem eventCountAt_div_atRiskCount_pos_of_mem_eventTimeFinset {t : ι → ℝ} {δ : ι → Bool}
    {u : ℝ} (hu : u ∈ eventTimeFinset t δ) :
    0 < (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) :=
  div_pos (Nat.cast_pos.mpr (one_le_eventCountAt_of_mem_eventTimeFinset hu))
    (Nat.cast_pos.mpr (atRiskCount_pos_of_mem_eventTimeFinset hu))

private lemma filter_le_eq_union_filter_Ioc (F : Finset ℝ) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    F.filter (· ≤ x₂) = F.filter (· ≤ x₁) ∪ F.filter (fun u ↦ x₁ < u ∧ u ≤ x₂) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨hu, hu₂⟩ ↦ ?_, ?_⟩
  · rcases le_or_gt u x₁ with hu₁ | hgt
    · exact Or.inl ⟨hu, hu₁⟩
    · exact Or.inr ⟨hu, hgt, hu₂⟩
  · rintro (⟨hu, hu₁⟩ | ⟨hu, _, hu₂⟩)
    · exact ⟨hu, hu₁.trans h⟩
    · exact ⟨hu, hu₂⟩

private lemma disjoint_filter_le_filter_Ioc (F : Finset ℝ) (x₁ x₂ : ℝ) :
    Disjoint (F.filter (· ≤ x₁)) (F.filter fun u ↦ x₁ < u ∧ u ≤ x₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  exact (Finset.mem_filter.mp hu₂).2.1.not_ge (Finset.mem_filter.mp hu₁).2

private lemma filter_le_eq_of_mem (F : Finset ℝ) {x : ℝ} (hx : x ∈ F) :
    F.filter (· ≤ x) = insert x (F.filter (· < x)) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hu, hle⟩ ↦ hle.eq_or_lt.imp id fun hlt ↦ ⟨hu, hlt⟩,
    by rintro (rfl | ⟨hu, hlt⟩) <;> [exact ⟨hx, le_rfl⟩; exact ⟨hu, hlt.le⟩]⟩

private lemma filter_le_eq_of_notMem (F : Finset ℝ) {x : ℝ} (hx : x ∉ F) :
    F.filter (· ≤ x) = F.filter (· < x) := by
  ext u
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, hle.lt_of_ne ?_⟩, fun ⟨hu, hlt⟩ ↦ ⟨hu, hlt.le⟩⟩
  rintro rfl
  exact hx hu

private lemma eventually_nhdsGE_filter_le_eq (F : Finset ℝ) (x : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[≥] x, F.filter (· ≤ s) = F.filter (· ≤ x) := by
  let U := F.filter (x < ·)
  rcases U.eq_empty_or_nonempty with hU | hU
  · filter_upwards [self_mem_nhdsWithin] with s (hs : x ≤ s)
    ext u
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hu, hus⟩ ↦ ⟨hu, le_of_not_gt fun hgt ↦ ?_⟩,
      fun ⟨hu, hux⟩ ↦ ⟨hu, hux.trans hs⟩⟩
    have : u ∈ U := Finset.mem_filter.mpr ⟨hu, hgt⟩
    simp [hU] at this
  · let m := U.min' hU
    have hm : x < m := (Finset.mem_filter.mp (U.min'_mem hU)).2
    filter_upwards [Ico_mem_nhdsGE hm] with s ⟨hs₁, hs₂⟩
    ext u
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hu, hus⟩ ↦ ⟨hu, le_of_not_gt fun hgt ↦ ?_⟩,
      fun ⟨hu, hux⟩ ↦ ⟨hu, hux.trans hs₁⟩⟩
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu, hgt⟩
    exact hs₂.not_ge ((U.min'_le u huU).trans hus)

private lemma eventually_nhdsLT_filter_le_eq (F : Finset ℝ) (x : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[<] x, F.filter (· ≤ s) = F.filter (· < x) := by
  let L := F.filter (· < x)
  rcases L.eq_empty_or_nonempty with hL | hL
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < x)
    ext u
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hu, hus⟩ ↦ ⟨hu, hus.trans_lt hs⟩, fun ⟨hu, hux⟩ ↦ ?_⟩
    have : u ∈ L := Finset.mem_filter.mpr ⟨hu, hux⟩
    simp [hL] at this
  · let m := L.max' hL
    have hm : m < x := (Finset.mem_filter.mp (L.max'_mem hL)).2
    filter_upwards [Ioo_mem_nhdsLT hm] with s ⟨hs₁, hs₂⟩
    ext u
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hu, hus⟩ ↦ ⟨hu, hus.trans_lt hs₂⟩, fun ⟨hu, hux⟩ ↦ ⟨hu, ?_⟩⟩
    have huL : u ∈ L := Finset.mem_filter.mpr ⟨hu, hux⟩
    exact (L.le_max' u huL).trans hs₁.le

/-- The Nelson–Aalen cumulative hazard estimator is everywhere nonnegative. -/
theorem nelsonAalen_nonneg (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : 0 ≤ nelsonAalen t δ x := by
  rw [nelsonAalen_def]
  exact Finset.sum_nonneg fun u _ ↦ eventCountAt_div_atRiskCount_nonneg t δ u

/-- Additive increment formula for `nelsonAalen` over `(x₁, x₂]` when `x₁ ≤ x₂`. -/
theorem nelsonAalen_sub_nelsonAalen (t : ι → ℝ) (δ : ι → Bool) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    nelsonAalen t δ x₂ - nelsonAalen t δ x₁ =
      ∑ u ∈ (eventTimeFinset t δ).filter (fun u ↦ x₁ < u ∧ u ≤ x₂),
        (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) := by
  rw [nelsonAalen_def, nelsonAalen_def, filter_le_eq_union_filter_Ioc _ h,
    Finset.sum_union (disjoint_filter_le_filter_Ioc _ x₁ x₂), add_sub_cancel_left]

/-- The Nelson–Aalen cumulative hazard estimator `x ↦ nelsonAalen t δ x` is monotone on `ℝ`. -/
theorem monotone_nelsonAalen (t : ι → ℝ) (δ : ι → Bool) : Monotone (nelsonAalen t δ) := by
  intro x₁ x₂ h
  rw [← sub_nonneg, nelsonAalen_sub_nelsonAalen t δ h]
  exact Finset.sum_nonneg fun u _ ↦ eventCountAt_div_atRiskCount_nonneg t δ u

/-- When no observed uncensored event time lies in `(-∞, x]`, `nelsonAalen t δ x = 0`. -/
theorem nelsonAalen_eq_zero_of_filter_eq_empty {t : ι → ℝ} {δ : ι → Bool} {x : ℝ}
    (h : (eventTimeFinset t δ).filter (· ≤ x) = ∅) : nelsonAalen t δ x = 0 := by
  rw [nelsonAalen_def, h, Finset.sum_empty]

/-- When all uncensored observations occur strictly after `x`, `nelsonAalen t δ x = 0`. -/
theorem nelsonAalen_eq_zero_of_forall_gt {t : ι → ℝ} {δ : ι → Bool} {x : ℝ}
    (h : ∀ i, δ i = true → x < t i) : nelsonAalen t δ x = 0 := by
  refine nelsonAalen_eq_zero_of_filter_eq_empty (Finset.filter_eq_empty_iff.mpr ?_)
  intro u hu hle
  obtain ⟨i, hδ, rfl⟩ := mem_eventTimeFinset_iff.mp hu
  exact (h i hδ).not_ge hle

/-- Permutation / reindexing invariance of the Nelson–Aalen estimator. -/
@[simp]
theorem nelsonAalen_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    nelsonAalen (t ∘ e) (δ ∘ e) x = nelsonAalen t δ x := by
  simp [nelsonAalen_def]

/-- Right-continuity of `nelsonAalen t δ` at every point `x : ℝ`. -/
theorem rightContinuous_nelsonAalen (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ContinuousWithinAt (nelsonAalen t δ) (Set.Ici x) x :=
  tendsto_const_nhds.congr' <|
    (eventually_nhdsGE_filter_le_eq (eventTimeFinset t δ) x).mono fun s hs ↦ by
      rw [nelsonAalen_def, nelsonAalen_def, hs]

/-- Strictly predictable left limit of `nelsonAalen t δ` along `𝓝[<] x`. -/
theorem tendsto_nelsonAalen_nhdsLT (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    Tendsto (nelsonAalen t δ) (𝓝[<] x)
      (𝓝 (∑ u ∈ (eventTimeFinset t δ).filter (· < x),
        (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ))) :=
  tendsto_const_nhds.congr' <|
    (eventually_nhdsLT_filter_le_eq (eventTimeFinset t δ) x).mono fun s hs ↦ by
      rw [nelsonAalen_def, hs]

/-- Left limit `leftLim (nelsonAalen t δ) x` equals the strict-prefix Nelson–Aalen sum. -/
theorem leftLim_nelsonAalen (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    leftLim (nelsonAalen t δ) x =
      ∑ u ∈ (eventTimeFinset t δ).filter (· < x),
        (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) :=
  leftLim_eq_of_tendsto (tendsto_nelsonAalen_nhdsLT t δ x)

/-- Pointwise jump of `nelsonAalen t δ` at `x` equals
`(eventCountAt t δ x : ℝ) / atRiskCount t x`. -/
theorem nelsonAalen_sub_leftLim (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    nelsonAalen t δ x - leftLim (nelsonAalen t δ) x =
      (eventCountAt t δ x : ℝ) / (atRiskCount t x : ℝ) := by
  rw [nelsonAalen_def, leftLim_nelsonAalen]
  by_cases hx : x ∈ eventTimeFinset t δ
  · have hnot : x ∉ (eventTimeFinset t δ).filter (· < x) := by simp
    rw [filter_le_eq_of_mem _ hx, Finset.sum_insert hnot, add_sub_cancel_right]
  · rw [filter_le_eq_of_notMem _ hx, sub_self, eventCountAt_eq_zero_of_notMem_eventTimeFinset hx]
    simp

/-- The Kaplan–Meier product-limit estimator is everywhere nonnegative. -/
theorem kaplanMeier_nonneg (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : 0 ≤ kaplanMeier t δ x := by
  rw [kaplanMeier_def]
  exact Finset.prod_nonneg fun u _ ↦ sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one t δ u)

/-- The Kaplan–Meier product-limit estimator is everywhere bounded above by `1`. -/
theorem kaplanMeier_le_one (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : kaplanMeier t δ x ≤ 1 := by
  rw [kaplanMeier_def]
  exact Finset.prod_le_one₀
    (fun u _ ↦ sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one t δ u))
    (fun u _ ↦ sub_le_self 1 (eventCountAt_div_atRiskCount_nonneg t δ u))

/-- Greenwood's plug-in variance estimator is everywhere nonnegative. -/
theorem greenwoodVar_nonneg (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : 0 ≤ greenwoodVar t δ x := by
  rw [greenwoodVar_def]
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun u _ ↦ ?_)
  have hle : (eventCountAt t δ u : ℝ) ≤ (atRiskCount t u : ℝ) :=
    Nat.cast_le.mpr (eventCountAt_le_atRiskCount t δ u)
  have hsub : 0 ≤ (atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ) := sub_nonneg.mpr hle
  positivity

/-- Multiplicative step factorization of `kaplanMeier` over `(x₁, x₂]` when `x₁ ≤ x₂`. -/
theorem kaplanMeier_eq_mul_prod_Ioc (t : ι → ℝ) (δ : ι → Bool) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    kaplanMeier t δ x₂ =
      kaplanMeier t δ x₁ *
        ∏ u ∈ (eventTimeFinset t δ).filter (fun u ↦ x₁ < u ∧ u ≤ x₂),
          (1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) := by
  rw [kaplanMeier_def, kaplanMeier_def, filter_le_eq_union_filter_Ioc _ h,
    Finset.prod_union (disjoint_filter_le_filter_Ioc _ x₁ x₂)]

/-- The Kaplan–Meier product-limit estimator `x ↦ kaplanMeier t δ x` is antitone on `ℝ`. -/
theorem antitone_kaplanMeier (t : ι → ℝ) (δ : ι → Bool) : Antitone (kaplanMeier t δ) := by
  intro x₁ x₂ h
  rw [kaplanMeier_eq_mul_prod_Ioc t δ h]
  refine mul_le_of_le_one_right (kaplanMeier_nonneg t δ x₁) ?_
  exact Finset.prod_le_one₀
    (fun u _ ↦ sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one t δ u))
    (fun u _ ↦ sub_le_self 1 (eventCountAt_div_atRiskCount_nonneg t δ u))

/-- When no observed uncensored event time lies in `(-∞, x]`, `kaplanMeier t δ x = 1`. -/
theorem kaplanMeier_eq_one_of_filter_eq_empty {t : ι → ℝ} {δ : ι → Bool} {x : ℝ}
    (h : (eventTimeFinset t δ).filter (· ≤ x) = ∅) : kaplanMeier t δ x = 1 := by
  rw [kaplanMeier_def, h, Finset.prod_empty]

/-- When all uncensored observations occur strictly after `x`, `kaplanMeier t δ x = 1`. -/
theorem kaplanMeier_eq_one_of_forall_gt {t : ι → ℝ} {δ : ι → Bool} {x : ℝ}
    (h : ∀ i, δ i = true → x < t i) : kaplanMeier t δ x = 1 := by
  refine kaplanMeier_eq_one_of_filter_eq_empty (Finset.filter_eq_empty_iff.mpr ?_)
  intro u hu hle
  obtain ⟨i, hδ, rfl⟩ := mem_eventTimeFinset_iff.mp hu
  exact (h i hδ).not_ge hle

/-- Permutation / reindexing invariance of the Kaplan–Meier estimator. -/
@[simp]
theorem kaplanMeier_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    kaplanMeier (t ∘ e) (δ ∘ e) x = kaplanMeier t δ x := by
  simp [kaplanMeier_def]

/-- Permutation / reindexing invariance of the Greenwood variance estimator. -/
@[simp]
theorem greenwoodVar_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    greenwoodVar (t ∘ e) (δ ∘ e) x = greenwoodVar t δ x := by
  simp [greenwoodVar_def]

/-- Exact positivity criterion for `kaplanMeier`: `0 < kaplanMeier t δ x` holds if and only if
every observed uncensored event time `u ≤ x` leaves at least one survivor (`d(u) < Y(u)`). -/
theorem kaplanMeier_pos_iff {t : ι → ℝ} {δ : ι → Bool} {x : ℝ} :
    0 < kaplanMeier t δ x ↔
      ∀ u ∈ eventTimeFinset t δ, u ≤ x → eventCountAt t δ u < atRiskCount t u := by
  constructor
  · intro hpos u hu hux
    have hmem : u ∈ (eventTimeFinset t δ).filter (· ≤ x) := Finset.mem_filter.mpr ⟨hu, hux⟩
    by_contra hnot
    have heq : eventCountAt t δ u = atRiskCount t u :=
      le_antisymm (eventCountAt_le_atRiskCount t δ u) (not_lt.mp hnot)
    have hYpos : (atRiskCount t u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (atRiskCount_pos_of_mem_eventTimeFinset hu).ne'
    have hzero : kaplanMeier t δ x = 0 := by
      rw [kaplanMeier_def]
      exact Finset.prod_eq_zero hmem (by rw [heq, div_self hYpos, sub_self])
    exact hpos.ne' hzero
  · intro hlt
    rw [kaplanMeier_def]
    refine Finset.prod_pos fun u hu ↦ ?_
    obtain ⟨huD, hux⟩ := Finset.mem_filter.mp hu
    have hYpos : 0 < (atRiskCount t u : ℝ) :=
      Nat.cast_pos.mpr (atRiskCount_pos_of_mem_eventTimeFinset huD)
    rw [sub_pos, div_lt_one hYpos]
    exact Nat.cast_lt.mpr (hlt u huD hux)

/-- Right-continuity of `kaplanMeier t δ` at every point `x : ℝ`. -/
theorem rightContinuous_kaplanMeier (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ContinuousWithinAt (kaplanMeier t δ) (Set.Ici x) x :=
  tendsto_const_nhds.congr' <|
    (eventually_nhdsGE_filter_le_eq (eventTimeFinset t δ) x).mono fun s hs ↦ by
      rw [kaplanMeier_def, kaplanMeier_def, hs]

/-- Strictly predictable left limit of `kaplanMeier t δ` along `𝓝[<] x`. -/
theorem tendsto_kaplanMeier_nhdsLT (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    Tendsto (kaplanMeier t δ) (𝓝[<] x)
      (𝓝 (∏ u ∈ (eventTimeFinset t δ).filter (· < x),
        (1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)))) :=
  tendsto_const_nhds.congr' <|
    (eventually_nhdsLT_filter_le_eq (eventTimeFinset t δ) x).mono fun s hs ↦ by
      rw [kaplanMeier_def, hs]

/-- Left limit `leftLim (kaplanMeier t δ) x` equals the strict-prefix product-limit survival. -/
theorem leftLim_kaplanMeier (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    leftLim (kaplanMeier t δ) x =
      ∏ u ∈ (eventTimeFinset t δ).filter (· < x),
        (1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) :=
  leftLim_eq_of_tendsto (tendsto_kaplanMeier_nhdsLT t δ x)

/-- Multiplicative jump relation `kaplanMeier t δ x = leftLim (kaplanMeier t δ) x * (1 - d(x)/Y(x))`
at every real threshold `x`. -/
theorem kaplanMeier_eq_leftLim_mul (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    kaplanMeier t δ x =
      leftLim (kaplanMeier t δ) x *
        (1 - (eventCountAt t δ x : ℝ) / (atRiskCount t x : ℝ)) := by
  rw [kaplanMeier_def, leftLim_kaplanMeier]
  by_cases hx : x ∈ eventTimeFinset t δ
  · have hnot : x ∉ (eventTimeFinset t δ).filter (· < x) := by simp
    rw [filter_le_eq_of_mem _ hx, Finset.prod_insert hnot, mul_comm]
  · rw [filter_le_eq_of_notMem _ hx, eventCountAt_eq_zero_of_notMem_eventTimeFinset hx]
    simp

end StructuralProperties

end ProbabilityTheory
