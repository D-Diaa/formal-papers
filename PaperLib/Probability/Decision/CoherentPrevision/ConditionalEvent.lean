module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coherent Previsions, Conditional Events, and Dutch-Book Coherence

This module develops de Finetti's foundational theory of conditional events, assessed quantities
with the called-off bet convention, and finite-gamble (Dutch-book) coherence for previsions:

1. **Conditional events**: `PaperLib.ProbabilityTheory.ConditionalEvent`, negation `neg`,
   unconditional embedding `ofEvent`, the called-off conditional indicator `indicator` taking
   value `x` outside the conditioning event, Goodman–Nguyen conditional event inclusion
   `IsSubEvent`, and the quasi-conjunction `quasiConjunction` of a nonempty family of conditional
   events.
2. **Assessed quantities**: `PaperLib.ProbabilityTheory.AssessedQuantity` bundling a simple
   real-valued payoff `quantity : Ω → ℝ`, a nonempty conditioning event `active : Set Ω`, and a
   prevision `prevision : ℝ` satisfying the called-off convention off `active`, together with
   constructors `ofConditional`, `ofConditionalEvent`, and `const`.
3. **Dutch-book coherence**: `PaperLib.ProbabilityTheory.IsCoherent`, symmetric no-strict-sign
   equivalence, pullback invariance under reindexing (`IsCoherent.comp`), bracketed bounds and
   convex-hull inclusion (`IsCoherent.exists_le_and_ge`,
   `IsCoherent.mem_convexHull_image_active`), monotonicity, linear-relation preservation,
   conditional-event unit-interval and Goodman–Nguyen monotonicity
   (`IsCoherent.prevision_le_of_isSubEvent`), extension by constant assessments
   (`IsCoherent.add_const`), and explicit coherent/incoherent witnesses on `Fin 3`.

## Main declarations

* `PaperLib.ProbabilityTheory.ConditionalEvent`: conditional event `E ∣ H` with nonempty
  condition `H`.
* `PaperLib.ProbabilityTheory.ConditionalEvent.neg`,
  `PaperLib.ProbabilityTheory.ConditionalEvent.ofEvent`,
  `PaperLib.ProbabilityTheory.ConditionalEvent.indicator`,
  `PaperLib.ProbabilityTheory.ConditionalEvent.IsSubEvent`,
  `PaperLib.ProbabilityTheory.ConditionalEvent.quasiConjunction`: conditional event operations,
  called-off indicator, Goodman–Nguyen inclusion, and quasi-conjunction.
* `PaperLib.ProbabilityTheory.AssessedQuantity`: simple real quantity with nonempty active set and
  called-off prevision, with constructors `ofConditional`, `ofConditionalEvent`, and `const`.
* `PaperLib.ProbabilityTheory.IsCoherent`: de Finetti finite-bet Dutch-book coherence predicate.
* `PaperLib.ProbabilityTheory.isCoherent_iff_no_strict_sign`,
  `PaperLib.ProbabilityTheory.IsCoherent.comp`,
  `PaperLib.ProbabilityTheory.IsCoherent.exists_le_and_ge`,
  `PaperLib.ProbabilityTheory.IsCoherent.mem_convexHull_image_active`,
  `PaperLib.ProbabilityTheory.IsCoherent.prevision_eq_const`,
  `PaperLib.ProbabilityTheory.IsCoherent.prevision_le_prevision`,
  `PaperLib.ProbabilityTheory.IsCoherent.prevision_eq_prevision`,
  `PaperLib.ProbabilityTheory.IsCoherent.linear_relation`,
  `PaperLib.ProbabilityTheory.IsCoherent.prevision_mem_Icc_of_conditionalEvent`,
  `PaperLib.ProbabilityTheory.IsCoherent.prevision_eq_one_of_condition_subset`,
  `PaperLib.ProbabilityTheory.IsCoherent.prevision_eq_zero_of_disjoint`,
  `PaperLib.ProbabilityTheory.IsCoherent.prevision_le_of_isSubEvent`,
  `PaperLib.ProbabilityTheory.IsCoherent.add_const`: core properties of coherent previsions.
* `PaperLib.ProbabilityTheory.isCoherent_fin3ConditionalBook_half`,
  `PaperLib.ProbabilityTheory.not_isCoherent_fin3ConditionalBook_three_quarters`: separating
  witnesses on `Fin 3`.

## References

* B. de Finetti, *Theory of Probability*, John Wiley & Sons, 2017,
  doi:10.1002/9781119286387.
* G. Coletti and R. Scozzafava, "Characterization of coherent conditional probabilities as a tool
  for their assessment and extension", *Internat. J. Uncertain. Fuzziness Knowledge-Based Systems*
  (1996), doi:10.1142/s021848859600007x.
* P. M. Williams, "Notes on conditional previsions", *Internat. J. Approx. Reason.* (2007),
  doi:10.1016/j.ijar.2006.07.019.
* P. Walley, *Statistical Reasoning with Imprecise Probabilities*, Springer, 1991,
  doi:10.1007/978-1-4899-3472-7.
* K. R. Parthasarathy, *Introduction to Probability and Measure*, Springer, 1977,
  doi:10.1007/978-1-349-03365-2.
-/

public section

open Set

namespace PaperLib.ProbabilityTheory

/-! ### 1. Conditional events, called-off indicators, Goodman–Nguyen inclusion, quasi-conjunction -/

/-- A conditional event `E ∣ H` on a sample space `Ω`, consisting of a target event `event` and
a nonempty conditioning event `condition`. -/
@[ext]
structure ConditionalEvent (Ω : Type*) where
  /-- The target event `E`. -/
  event : Set Ω
  /-- The conditioning event `H`. -/
  condition : Set Ω
  /-- Nonemptiness of the conditioning event `H`. -/
  condition_nonempty : condition.Nonempty

namespace ConditionalEvent

section BasicOps
variable {Ω : Type*}

/-- Negation `Eᶜ ∣ H` of a conditional event `E ∣ H`, preserving the conditioning event `H`. -/
@[expose] def neg (e : ConditionalEvent Ω) : ConditionalEvent Ω :=
  ⟨e.eventᶜ, e.condition, e.condition_nonempty⟩

/-- Target event of `e.neg` is `e.eventᶜ`. -/
@[simp, grind =]
theorem neg_event (e : ConditionalEvent Ω) : e.neg.event = e.eventᶜ := rfl

/-- Conditioning event of `e.neg` equals `e.condition`. -/
@[simp, grind =]
theorem neg_condition (e : ConditionalEvent Ω) : e.neg.condition = e.condition := rfl

/-- Double negation of a conditional event is the identity. -/
@[simp, grind =]
theorem neg_neg (e : ConditionalEvent Ω) : e.neg.neg = e := by
  ext <;> simp

/-- Embeds an unconditional event `E : Set Ω` as `E ∣ univ` on a nonempty sample space `Ω`. -/
@[expose] def ofEvent [Nonempty Ω] (E : Set Ω) : ConditionalEvent Ω :=
  ⟨E, Set.univ, Set.univ_nonempty⟩

/-- Target event of `ofEvent E` is `E`. -/
@[simp, grind =]
theorem ofEvent_event [Nonempty Ω] (E : Set Ω) : (ofEvent E).event = E := rfl

/-- Conditioning event of `ofEvent E` is `Set.univ`. -/
@[simp, grind =]
theorem ofEvent_condition [Nonempty Ω] (E : Set Ω) : (ofEvent E).condition = Set.univ := rfl

/-- Called-off conditional indicator of `e` with fallback prevision `x`: equals `1` on
`e.event ∩ e.condition`, `0` on `e.eventᶜ ∩ e.condition`, and `x` outside `e.condition`. -/
@[expose] noncomputable def indicator (e : ConditionalEvent Ω) (x : ℝ) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ e.condition then (if ω ∈ e.event then 1 else 0) else x

/-- Definitional unfolding of `ConditionalEvent.indicator`. -/
theorem indicator_def (e : ConditionalEvent Ω) (x : ℝ) (ω : Ω) :
    e.indicator x ω =
      (by classical exact if ω ∈ e.condition then (if ω ∈ e.event then 1 else 0) else x) :=
  rfl

/-- Inside `e.event ∩ e.condition`, `e.indicator x ω` evaluates to `1`. -/
@[simp]
theorem indicator_of_mem_inter {e : ConditionalEvent Ω} {x : ℝ} {ω : Ω}
    (hE : ω ∈ e.event) (hH : ω ∈ e.condition) : e.indicator x ω = 1 := by
  classical
  simp [indicator_def, hE, hH]

/-- Inside `e.condition \ e.event`, `e.indicator x ω` evaluates to `0`. -/
@[simp]
theorem indicator_of_notMem_event {e : ConditionalEvent Ω} {x : ℝ} {ω : Ω}
    (hE : ω ∉ e.event) (hH : ω ∈ e.condition) : e.indicator x ω = 0 := by
  classical
  simp [indicator_def, hE, hH]

/-- Outside `e.condition`, `e.indicator x ω` evaluates to `x` (called-off bet). -/
@[simp]
theorem indicator_of_notMem_condition {e : ConditionalEvent Ω} {x : ℝ} {ω : Ω}
    (hH : ω ∉ e.condition) : e.indicator x ω = x := by
  classical
  simp [indicator_def, hH]

/-- Negation identity for conditional indicators:
`e.neg.indicator (1 - x) ω = 1 - e.indicator x ω`. -/
@[simp]
theorem indicator_neg (e : ConditionalEvent Ω) (x : ℝ) (ω : Ω) :
    e.neg.indicator (1 - x) ω = 1 - e.indicator x ω := by
  classical
  by_cases hH : ω ∈ e.condition
  · by_cases hE : ω ∈ e.event
    · have hEn : ω ∉ e.neg.event := by simp [hE]
      have hHn : ω ∈ e.neg.condition := by simp [hH]
      rw [indicator_of_notMem_event hEn hHn, indicator_of_mem_inter hE hH, sub_self]
    · have hEn : ω ∈ e.neg.event := by simp [hE]
      have hHn : ω ∈ e.neg.condition := by simp [hH]
      rw [indicator_of_mem_inter hEn hHn, indicator_of_notMem_event hE hH, sub_zero]
  · have hHn : ω ∉ e.neg.condition := by simp [hH]
    rw [indicator_of_notMem_condition hHn, indicator_of_notMem_condition hH]

/-- When `e.condition ⊆ e.event`, the conditional indicator with fallback `1` is identically `1`. -/
theorem indicator_of_condition_subset {e : ConditionalEvent Ω} (hsub : e.condition ⊆ e.event)
    (ω : Ω) : e.indicator 1 ω = 1 := by
  classical
  by_cases hH : ω ∈ e.condition
  · exact indicator_of_mem_inter (hsub hH) hH
  · exact indicator_of_notMem_condition hH

/-- When `e.event` and `e.condition` are disjoint, the conditional indicator with fallback `0` is
identically `0`. -/
theorem indicator_of_disjoint {e : ConditionalEvent Ω} (hdisj : Disjoint e.event e.condition)
    (ω : Ω) : e.indicator 0 ω = 0 := by
  classical
  by_cases hH : ω ∈ e.condition
  · exact indicator_of_notMem_event (hdisj.notMem_of_mem_right hH) hH
  · exact indicator_of_notMem_condition hH

/-- The conditional indicator `e.indicator x` takes finitely many values. -/
theorem finite_range_indicator (e : ConditionalEvent Ω) (x : ℝ) :
    (Set.range (e.indicator x)).Finite := by
  classical
  refine ((Set.finite_singleton x).insert 0 |>.insert 1).subset ?_
  rintro y ⟨ω, rfl⟩
  by_cases hH : ω ∈ e.condition
  · by_cases hE : ω ∈ e.event
    · simp [indicator_of_mem_inter hE hH]
    · simp [indicator_of_notMem_event hE hH]
  · simp [indicator_of_notMem_condition hH]

/-- If `x ∈ [0, 1]`, then `e.indicator x ω ∈ [0, 1]` everywhere. -/
theorem indicator_mem_Icc {e : ConditionalEvent Ω} {x : ℝ} (hx : x ∈ Set.Icc 0 1) (ω : Ω) :
    e.indicator x ω ∈ Set.Icc 0 1 := by
  classical
  by_cases hH : ω ∈ e.condition
  · by_cases hE : ω ∈ e.event
    · rw [indicator_of_mem_inter hE hH]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [indicator_of_notMem_event hE hH]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [indicator_of_notMem_condition hH]
    exact hx

/-- **Goodman–Nguyen conditional event inclusion** `e₁ ≤ e₂`: true realizations of `e₁` imply
true realizations of `e₂`, and false realizations of `e₂` imply false realizations of `e₁`. -/
@[expose] def IsSubEvent (e₁ e₂ : ConditionalEvent Ω) : Prop :=
  (e₁.event ∩ e₁.condition ⊆ e₂.event ∩ e₂.condition) ∧
    (e₂.eventᶜ ∩ e₂.condition ⊆ e₁.eventᶜ ∩ e₁.condition)

/-- Definitional unfolding of `ConditionalEvent.IsSubEvent`. -/
theorem isSubEvent_def (e₁ e₂ : ConditionalEvent Ω) :
    e₁.IsSubEvent e₂ =
      ((e₁.event ∩ e₁.condition ⊆ e₂.event ∩ e₂.condition) ∧
        (e₂.eventᶜ ∩ e₂.condition ⊆ e₁.eventᶜ ∩ e₁.condition)) :=
  rfl

/-- Reflexivity of Goodman–Nguyen conditional event inclusion. -/
@[simp]
theorem isSubEvent_refl (e : ConditionalEvent Ω) : e.IsSubEvent e :=
  ⟨Subset.rfl, Subset.rfl⟩

/-- Transitivity of Goodman–Nguyen conditional event inclusion. -/
theorem isSubEvent_trans {e₁ e₂ e₃ : ConditionalEvent Ω}
    (h₁₂ : e₁.IsSubEvent e₂) (h₂₃ : e₂.IsSubEvent e₃) : e₁.IsSubEvent e₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Negation reverses Goodman–Nguyen conditional event inclusion. -/
@[simp]
theorem isSubEvent_neg_iff (e₁ e₂ : ConditionalEvent Ω) :
    e₁.neg.IsSubEvent e₂.neg ↔ e₂.IsSubEvent e₁ := by
  simp only [isSubEvent_def, neg_event, neg_condition, compl_compl]
  exact and_comm

/-- On a nonempty sample space, Goodman–Nguyen inclusion on unconditional events reduces to set
inclusion. -/
@[simp]
theorem isSubEvent_ofEvent_iff [Nonempty Ω] (E₁ E₂ : Set Ω) :
    (ofEvent E₁).IsSubEvent (ofEvent E₂) ↔ E₁ ⊆ E₂ := by
  simp only [isSubEvent_def, ofEvent_event, ofEvent_condition, inter_univ]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, compl_subset_compl.mpr h⟩⟩

/-- **Quasi-conjunction** of a nonempty family `F` of conditional events: conditioned on the union
`⋃ e ∈ F, e.condition`, holding when every active conditional event in `F` holds. -/
@[expose] def quasiConjunction (F : Set (ConditionalEvent Ω)) (hF : F.Nonempty) :
    ConditionalEvent Ω where
  event := ⋂ e ∈ F, (e.event ∪ e.conditionᶜ)
  condition := ⋃ e ∈ F, e.condition
  condition_nonempty := by
    obtain ⟨e, he⟩ := hF
    obtain ⟨ω, hω⟩ := e.condition_nonempty
    exact ⟨ω, Set.mem_biUnion he hω⟩

/-- Target event of `quasiConjunction F hF`. -/
@[simp, grind =]
theorem quasiConjunction_event (F : Set (ConditionalEvent Ω)) (hF : F.Nonempty) :
    (quasiConjunction F hF).event = ⋂ e ∈ F, (e.event ∪ e.conditionᶜ) :=
  rfl

/-- Conditioning event of `quasiConjunction F hF`. -/
@[simp, grind =]
theorem quasiConjunction_condition (F : Set (ConditionalEvent Ω)) (hF : F.Nonempty) :
    (quasiConjunction F hF).condition = ⋃ e ∈ F, e.condition :=
  rfl

/-- Characterization of true realizations of `quasiConjunction F hF`. -/
theorem mem_quasiConjunction_true_iff (F : Set (ConditionalEvent Ω)) (hF : F.Nonempty) (ω : Ω) :
    ω ∈ (quasiConjunction F hF).event ∩ (quasiConjunction F hF).condition ↔
      (∃ e ∈ F, ω ∈ e.condition) ∧ ∀ e ∈ F, ω ∈ e.condition → ω ∈ e.event := by
  simp only [mem_inter_iff, quasiConjunction_event, quasiConjunction_condition, mem_iInter,
    mem_union, mem_compl_iff, mem_iUnion, exists_prop]
  rw [and_comm]
  refine and_congr Iff.rfl (forall₂_congr fun e _ ↦ ?_)
  exact ⟨fun h hH ↦ h.resolve_right (fun hn ↦ hn hH),
    fun h ↦ by_cases (fun hH ↦ Or.inl (h hH)) Or.inr⟩

/-- Characterization of false realizations of `quasiConjunction F hF`. -/
theorem mem_quasiConjunction_false_iff (F : Set (ConditionalEvent Ω)) (hF : F.Nonempty) (ω : Ω) :
    ω ∈ (quasiConjunction F hF).eventᶜ ∩ (quasiConjunction F hF).condition ↔
      ∃ e ∈ F, ω ∉ e.event ∧ ω ∈ e.condition := by
  simp only [mem_inter_iff, mem_compl_iff, quasiConjunction_event, quasiConjunction_condition,
    mem_iInter, mem_union, mem_iUnion, exists_prop]
  push Not
  constructor
  · rintro ⟨⟨e, he, hE, hH⟩, _⟩
    exact ⟨e, he, hE, hH⟩
  · rintro ⟨e, he, hE, hH⟩
    exact ⟨⟨e, he, hE, hH⟩, ⟨e, he, hH⟩⟩

end BasicOps

end ConditionalEvent

/-! ### 2. Assessed quantities with called-off convention -/

/-- A simple real-valued quantity `quantity : Ω → ℝ` conditioned on a nonempty active event
`active : Set Ω` with assessed prevision `prevision : ℝ`, called off (`quantity ω = prevision`)
outside `active`. -/
@[ext]
structure AssessedQuantity (Ω : Type*) where
  /-- The real-valued payoff function on `Ω`. -/
  quantity : Ω → ℝ
  /-- The nonempty conditioning (active) event on which the bet is not called off. -/
  active : Set Ω
  /-- The assessed prevision (fair price) of the conditional quantity. -/
  prevision : ℝ
  /-- Nonemptiness of the conditioning event `active`. -/
  active_nonempty : active.Nonempty
  /-- Called-off convention: outside `active`, `quantity ω` equals `prevision`. -/
  called_off : ∀ ω, ω ∉ active → quantity ω = prevision
  /-- Finiteness of the range of `quantity`. -/
  finite_range : (Set.range quantity).Finite

namespace AssessedQuantity

section Constructors
variable {Ω : Type*}

/-- Outside `q.active`, the net payoff `q.quantity ω - q.prevision` vanishes. -/
theorem sub_prevision_eq_zero_of_notMem (q : AssessedQuantity Ω) {ω : Ω} (hω : ω ∉ q.active) :
    q.quantity ω - q.prevision = 0 := by
  rw [q.called_off ω hω, sub_self]

/-- The active image `q.quantity '' q.active` is finite. -/
theorem finite_image_active (q : AssessedQuantity Ω) : (q.quantity '' q.active).Finite :=
  q.finite_range.subset (Set.image_subset_range _ _)

/-- Constructs an assessed quantity from a finite-range function `X : Ω → ℝ`, a nonempty
conditioning event `H`, and an assessed prevision `μ`, called off to `μ` outside `H`. -/
@[expose] noncomputable def ofConditional (X : Ω → ℝ) (H : Set Ω) (hH : H.Nonempty)
    (hX : (Set.range X).Finite) (μ : ℝ) : AssessedQuantity Ω where
  quantity := by classical exact fun ω ↦ if ω ∈ H then X ω else μ
  active := H
  prevision := μ
  active_nonempty := hH
  called_off := fun ω hω ↦ by
    classical
    simp [hω]
  finite_range := by
    classical
    refine (hX.insert μ).subset ?_
    rintro y ⟨ω, rfl⟩
    by_cases hω : ω ∈ H
    · simp [hω]
    · simp [hω]

/-- Payoff function of `AssessedQuantity.ofConditional`. -/
@[simp, grind =]
theorem ofConditional_quantity (X : Ω → ℝ) (H : Set Ω) (hH : H.Nonempty)
    (hX : (Set.range X).Finite) (μ : ℝ) :
    (ofConditional X H hH hX μ).quantity =
      (by classical exact fun ω ↦ if ω ∈ H then X ω else μ) :=
  rfl

/-- Active conditioning set of `AssessedQuantity.ofConditional`. -/
@[simp, grind =]
theorem ofConditional_active (X : Ω → ℝ) (H : Set Ω) (hH : H.Nonempty)
    (hX : (Set.range X).Finite) (μ : ℝ) :
    (ofConditional X H hH hX μ).active = H :=
  rfl

/-- Assessed prevision of `AssessedQuantity.ofConditional`. -/
@[simp, grind =]
theorem ofConditional_prevision (X : Ω → ℝ) (H : Set Ω) (hH : H.Nonempty)
    (hX : (Set.range X).Finite) (μ : ℝ) :
    (ofConditional X H hH hX μ).prevision = μ :=
  rfl

/-- Constructs an assessed quantity from a conditional event `e` and probability assessment
`x : ℝ`. -/
@[expose] noncomputable def ofConditionalEvent (e : ConditionalEvent Ω) (x : ℝ) :
    AssessedQuantity Ω where
  quantity := e.indicator x
  active := e.condition
  prevision := x
  active_nonempty := e.condition_nonempty
  called_off := fun _ hω ↦ e.indicator_of_notMem_condition hω
  finite_range := e.finite_range_indicator x

/-- Payoff function of `AssessedQuantity.ofConditionalEvent`. -/
@[simp, grind =]
theorem ofConditionalEvent_quantity (e : ConditionalEvent Ω) (x : ℝ) :
    (ofConditionalEvent e x).quantity = e.indicator x :=
  rfl

/-- Active conditioning set of `AssessedQuantity.ofConditionalEvent`. -/
@[simp, grind =]
theorem ofConditionalEvent_active (e : ConditionalEvent Ω) (x : ℝ) :
    (ofConditionalEvent e x).active = e.condition :=
  rfl

/-- Assessed prevision of `AssessedQuantity.ofConditionalEvent`. -/
@[simp, grind =]
theorem ofConditionalEvent_prevision (e : ConditionalEvent Ω) (x : ℝ) :
    (ofConditionalEvent e x).prevision = x :=
  rfl

/-- Constant assessed quantity equal to `c` everywhere, conditioned on a nonempty set `H`, with
prevision `c`. -/
@[expose] def const (c : ℝ) (H : Set Ω) (hH : H.Nonempty) : AssessedQuantity Ω where
  quantity := fun _ ↦ c
  active := H
  prevision := c
  active_nonempty := hH
  called_off := fun _ _ ↦ rfl
  finite_range := (Set.finite_singleton c).subset (by rintro y ⟨_, rfl⟩; rfl)

/-- Payoff function of `AssessedQuantity.const`. -/
@[simp, grind =]
theorem const_quantity (c : ℝ) (H : Set Ω) (hH : H.Nonempty) :
    (const c H hH).quantity = fun _ ↦ c :=
  rfl

/-- Active conditioning set of `AssessedQuantity.const`. -/
@[simp, grind =]
theorem const_active (c : ℝ) (H : Set Ω) (hH : H.Nonempty) :
    (const c H hH).active = H :=
  rfl

/-- Assessed prevision of `AssessedQuantity.const`. -/
@[simp, grind =]
theorem const_prevision (c : ℝ) (H : Set Ω) (hH : H.Nonempty) :
    (const c H hH).prevision = c :=
  rfl

end Constructors

end AssessedQuantity

/-! ### 3. Dutch-book coherence and core consequences -/

section Coherence

/-- A family `B : ι → AssessedQuantity Ω` is **coherent** (in the sense of de Finetti) if no
nonempty finite stake selection `s : ι → ℝ` on `J : Finset ι` produces a strictly positive net gain
at every sample point in `⋃ i ∈ J, (B i).active`. -/
@[expose] def IsCoherent {Ω ι : Type*} (B : ι → AssessedQuantity Ω) : Prop :=
  ∀ (J : Finset ι), J.Nonempty → ∀ (s : ι → ℝ),
    ¬ (∀ ω ∈ ⋃ i ∈ J, (B i).active,
        0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsCoherent`. -/
theorem isCoherent_def {Ω ι : Type*} (B : ι → AssessedQuantity Ω) :
    IsCoherent B =
      (∀ (J : Finset ι), J.Nonempty → ∀ (s : ι → ℝ),
        ¬ (∀ ω ∈ ⋃ i ∈ J, (B i).active,
            0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision))) :=
  rfl

/-- Coherence holds if and only if no finite gamble produces either a strictly positive gain or a
strictly negative gain everywhere on `⋃ i ∈ J, (B i).active`. -/
theorem isCoherent_iff_no_strict_sign {Ω ι : Type*} (B : ι → AssessedQuantity Ω) :
    IsCoherent B ↔
      ∀ (J : Finset ι), J.Nonempty → ∀ (s : ι → ℝ),
        ¬ (∀ ω ∈ ⋃ i ∈ J, (B i).active,
            0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) ∧
          ¬ (∀ ω ∈ ⋃ i ∈ J, (B i).active,
              ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) < 0) := by
  constructor
  · intro hB J hJ s
    refine ⟨hB J hJ s, fun hneg ↦ hB J hJ (-s) fun ω hω ↦ ?_⟩
    have hsum :
        ∑ i ∈ J, (-s) i * ((B i).quantity ω - (B i).prevision) =
          -(∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) := by
      simp [neg_mul, Finset.sum_neg_distrib]
    rw [hsum]
    exact neg_pos.mpr (hneg ω hω)
  · intro h J hJ s
    exact (h J hJ s).1

/-- Coherence is preserved under arbitrary reindexing `f : κ → ι`. -/
theorem IsCoherent.comp {Ω ι κ : Type*} {B : ι → AssessedQuantity Ω} (hB : IsCoherent B)
    (f : κ → ι) : IsCoherent (B ∘ f) := by
  classical
  intro K hK s hpos
  let J : Finset ι := K.image f
  let t : ι → ℝ := fun i ↦ ∑ k ∈ K with f k = i, s k
  refine hB J (hK.image f) t fun ω hω ↦ ?_
  have hωK : ω ∈ ⋃ k ∈ K, (B (f k)).active := by
    simp only [J, mem_iUnion, Finset.mem_image, exists_prop] at hω ⊢
    rcases hω with ⟨i, ⟨k, hk, rfl⟩, hωi⟩
    exact ⟨k, hk, hωi⟩
  have hsum :
      ∑ i ∈ J, t i * ((B i).quantity ω - (B i).prevision) =
        ∑ k ∈ K, s k * ((B (f k)).quantity ω - (B (f k)).prevision) := by
    have hfib :
        ∑ i ∈ J, ∑ k ∈ K with f k = i,
            s k * ((B (f k)).quantity ω - (B (f k)).prevision) =
          ∑ k ∈ K, s k * ((B (f k)).quantity ω - (B (f k)).prevision) :=
      Finset.sum_fiberwise_of_maps_to (fun k hk ↦ Finset.mem_image_of_mem f hk) _
    rw [← hfib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfk : f k = i := (Finset.mem_filter.mp hk).2
    rw [hfk]
  rw [hsum]
  exact hpos ω hωK

/-- For any coherent assessment `(B i)`, the active event `(B i).active` contains points both at or
above and at or below `(B i).prevision`. -/
theorem IsCoherent.exists_le_and_ge {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) (i : ι) :
    (∃ ω₁ ∈ (B i).active, (B i).prevision ≤ (B i).quantity ω₁) ∧
      (∃ ω₂ ∈ (B i).active, (B i).quantity ω₂ ≤ (B i).prevision) := by
  constructor
  · by_contra hno
    push Not at hno
    refine hB {i} (Finset.singleton_nonempty i) (fun _ ↦ -1) fun ω hω ↦ ?_
    simp only [mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left] at hω
    have hlt := hno ω hω
    simpa only [Finset.sum_singleton, neg_one_mul, neg_pos, sub_neg] using hlt
  · by_contra hno
    push Not at hno
    refine hB {i} (Finset.singleton_nonempty i) (fun _ ↦ 1) fun ω hω ↦ ?_
    simp only [mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left] at hω
    have hlt := hno ω hω
    simpa only [Finset.sum_singleton, one_mul, sub_pos] using hlt

/-- Every coherent prevision `(B i).prevision` lies in the convex hull of the active image
`(B i).quantity '' (B i).active`. -/
theorem IsCoherent.mem_convexHull_image_active {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) (i : ι) :
    (B i).prevision ∈ convexHull ℝ ((B i).quantity '' (B i).active) := by
  obtain ⟨⟨ω₁, hω₁, hle₁⟩, ⟨ω₂, hω₂, hle₂⟩⟩ := hB.exists_le_and_ge i
  exact segment_subset_convexHull (mem_image_of_mem _ hω₂) (mem_image_of_mem _ hω₁)
    (Icc_subset_segment ⟨hle₂, hle₁⟩)

/-- If `(B i).quantity` is constant equal to `c` on `(B i).active`, then `(B i).prevision = c`. -/
theorem IsCoherent.prevision_eq_const {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) {i : ι} {c : ℝ} (hc : ∀ ω ∈ (B i).active, (B i).quantity ω = c) :
    (B i).prevision = c := by
  obtain ⟨⟨ω₁, hω₁, hle₁⟩, ⟨ω₂, hω₂, hle₂⟩⟩ := hB.exists_le_and_ge i
  rw [hc ω₁ hω₁] at hle₁
  rw [hc ω₂ hω₂] at hle₂
  exact le_antisymm hle₁ hle₂

/-- Monotonicity of coherent previsions: pointwise dominance on `(B i).active ∪ (B j).active`
implies `(B i).prevision ≤ (B j).prevision`. -/
theorem IsCoherent.prevision_le_prevision {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) {i j : ι}
    (hle : ∀ ω ∈ (B i).active ∪ (B j).active, (B i).quantity ω ≤ (B j).quantity ω) :
    (B i).prevision ≤ (B j).prevision := by
  classical
  by_cases hij : i = j
  · subst hij; exact le_rfl
  by_contra hlt
  push Not at hlt
  let s : ι → ℝ := fun k ↦ if k = i then -1 else if k = j then 1 else 0
  refine hB {i, j} ⟨i, Finset.mem_insert_self i _⟩ s fun ω hω ↦ ?_
  have hωij : ω ∈ (B i).active ∪ (B j).active := by
    simpa [mem_iUnion, Finset.mem_insert, Finset.mem_singleton] using hω
  have hq : (B i).quantity ω ≤ (B j).quantity ω := hle ω hωij
  have hsum :
      ∑ k ∈ ({i, j} : Finset ι), s k * ((B k).quantity ω - (B k).prevision) =
        ((B j).quantity ω - (B i).quantity ω) + ((B i).prevision - (B j).prevision) := by
    have hsi : s i = -1 := by simp [s]
    have hsj : s j = 1 := by simp [s, Ne.symm hij]
    rw [Finset.sum_pair hij, hsi, hsj]
    ring
  rw [hsum]
  linarith

/-- Coherence equates previsions of quantities agreeing on `(B i).active ∪ (B j).active`. -/
theorem IsCoherent.prevision_eq_prevision {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) {i j : ι}
    (heq : ∀ ω ∈ (B i).active ∪ (B j).active, (B i).quantity ω = (B j).quantity ω) :
    (B i).prevision = (B j).prevision := by
  refine le_antisymm ?_ ?_
  · exact hB.prevision_le_prevision fun ω hω ↦ (heq ω hω).le
  · refine hB.prevision_le_prevision fun ω hω ↦ ?_
    rw [Set.union_comm] at hω
    exact (heq ω hω).symm.le

/-- Preservation of finite linear relations by coherent previsions. -/
theorem IsCoherent.linear_relation {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) {J : Finset ι} (hJ : J.Nonempty) (c : ι → ℝ) {d : ℝ}
    (hlin : ∀ ω ∈ ⋃ i ∈ J, (B i).active, ∑ i ∈ J, c i * (B i).quantity ω = d) :
    ∑ i ∈ J, c i * (B i).prevision = d := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    refine hB J hJ (-c) fun ω hω ↦ ?_
    have hsum :
        ∑ i ∈ J, (-c) i * ((B i).quantity ω - (B i).prevision) =
          (∑ i ∈ J, c i * (B i).prevision) - ∑ i ∈ J, c i * (B i).quantity ω := by
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsum, hlin ω hω]
    linarith
  · by_contra hlt
    push Not at hlt
    refine hB J hJ c fun ω hω ↦ ?_
    have hsum :
        ∑ i ∈ J, c i * ((B i).quantity ω - (B i).prevision) =
          (∑ i ∈ J, c i * (B i).quantity ω) - ∑ i ∈ J, c i * (B i).prevision := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsum, hlin ω hω]
    linarith

private lemma conditionalEvent_indicator_mem_Icc_of_mem {Ω : Type*} {e : ConditionalEvent Ω}
    {x : ℝ} {ω : Ω} (hω : ω ∈ e.condition) : e.indicator x ω ∈ Set.Icc 0 1 := by
  classical
  by_cases hE : ω ∈ e.event
  · rw [e.indicator_of_mem_inter hE hω]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [e.indicator_of_notMem_event hE hω]
    exact ⟨le_rfl, zero_le_one⟩

/-- Any coherent conditional-event assessment `x` lies in `[0, 1]`. -/
theorem IsCoherent.prevision_mem_Icc_of_conditionalEvent {Ω ι : Type*}
    {B : ι → AssessedQuantity Ω} (hB : IsCoherent B) {i : ι}
    {e : ConditionalEvent Ω} {x : ℝ} (hi : B i = AssessedQuantity.ofConditionalEvent e x) :
    x ∈ Set.Icc 0 1 := by
  obtain ⟨⟨ω₁, hω₁, hle₁⟩, ⟨ω₂, hω₂, hle₂⟩⟩ := hB.exists_le_and_ge i
  rw [hi] at hω₁ hle₁ hω₂ hle₂
  simp only [AssessedQuantity.ofConditionalEvent_active,
    AssessedQuantity.ofConditionalEvent_prevision,
    AssessedQuantity.ofConditionalEvent_quantity] at hω₁ hle₁ hω₂ hle₂
  have h1 := conditionalEvent_indicator_mem_Icc_of_mem (x := x) hω₁
  have h2 := conditionalEvent_indicator_mem_Icc_of_mem (x := x) hω₂
  exact ⟨h2.1.trans hle₂, hle₁.trans h1.2⟩

/-- A coherent conditional event `e` whose conditioning event implies `e.event` has prevision
`1`. -/
theorem IsCoherent.prevision_eq_one_of_condition_subset {Ω ι : Type*}
    {B : ι → AssessedQuantity Ω} (hB : IsCoherent B) {i : ι}
    {e : ConditionalEvent Ω} {x : ℝ} (hi : B i = AssessedQuantity.ofConditionalEvent e x)
    (hsub : e.condition ⊆ e.event) : x = 1 := by
  have hconst := hB.prevision_eq_const (i := i) (c := 1) fun ω hω ↦ by
    rw [hi] at hω ⊢
    exact e.indicator_of_mem_inter (hsub hω) hω
  rw [hi] at hconst
  exact hconst

/-- A coherent conditional event `e` with disjoint target and conditioning events has prevision
`0`. -/
theorem IsCoherent.prevision_eq_zero_of_disjoint {Ω ι : Type*}
    {B : ι → AssessedQuantity Ω} (hB : IsCoherent B) {i : ι}
    {e : ConditionalEvent Ω} {x : ℝ} (hi : B i = AssessedQuantity.ofConditionalEvent e x)
    (hdisj : Disjoint e.event e.condition) : x = 0 := by
  have hconst := hB.prevision_eq_const (i := i) (c := 0) fun ω hω ↦ by
    rw [hi] at hω ⊢
    exact e.indicator_of_notMem_event (hdisj.notMem_of_mem_right hω) hω
  rw [hi] at hconst
  exact hconst

/-- Under coherence, Goodman–Nguyen inclusion `e₁.IsSubEvent e₂` yields both `x₁ ≤ x₂` and
pointwise dominance `e₁.indicator x₁ ω ≤ e₂.indicator x₂ ω` everywhere on `Ω`. -/
theorem IsCoherent.prevision_le_of_isSubEvent {Ω ι : Type*}
    {B : ι → AssessedQuantity Ω} (hB : IsCoherent B) {i j : ι}
    {e₁ e₂ : ConditionalEvent Ω} {x₁ x₂ : ℝ}
    (hi : B i = AssessedQuantity.ofConditionalEvent e₁ x₁)
    (hj : B j = AssessedQuantity.ofConditionalEvent e₂ x₂)
    (hsub : e₁.IsSubEvent e₂) :
    x₁ ≤ x₂ ∧ ∀ ω, e₁.indicator x₁ ω ≤ e₂.indicator x₂ ω := by
  classical
  have hx₁ : x₁ ∈ Set.Icc 0 1 := hB.prevision_mem_Icc_of_conditionalEvent hi
  have hx₂ : x₂ ∈ Set.Icc 0 1 := hB.prevision_mem_Icc_of_conditionalEvent hj
  have hactive : ∀ ω ∈ (B i).active ∪ (B j).active, (B i).quantity ω ≤ (B j).quantity ω := by
    intro ω hω
    rw [hi, hj] at hω ⊢
    simp only [AssessedQuantity.ofConditionalEvent_active,
      AssessedQuantity.ofConditionalEvent_quantity] at hω ⊢
    by_cases hH₁ : ω ∈ e₁.condition
    · by_cases hE₁ : ω ∈ e₁.event
      · have h2 := hsub.1 ⟨hE₁, hH₁⟩
        rw [e₁.indicator_of_mem_inter hE₁ hH₁, e₂.indicator_of_mem_inter h2.1 h2.2]
      · rw [e₁.indicator_of_notMem_event hE₁ hH₁]
        exact (e₂.indicator_mem_Icc hx₂ ω).1
    · have hH₂ : ω ∈ e₂.condition := hω.resolve_left hH₁
      by_cases hE₂ : ω ∈ e₂.event
      · rw [e₁.indicator_of_notMem_condition hH₁, e₂.indicator_of_mem_inter hE₂ hH₂]
        exact hx₁.2
      · exfalso
        exact hH₁ (hsub.2 ⟨hE₂, hH₂⟩).2
  have hle : x₁ ≤ x₂ := by
    have hprev := hB.prevision_le_prevision hactive
    rw [hi, hj] at hprev
    exact hprev
  refine ⟨hle, fun ω ↦ ?_⟩
  by_cases hω : ω ∈ e₁.condition ∪ e₂.condition
  · have hq := hactive ω (by rw [hi, hj]; exact hω)
    rw [hi, hj] at hq
    exact hq
  · simp only [mem_union, not_or] at hω
    rw [e₁.indicator_of_notMem_condition hω.1, e₂.indicator_of_notMem_condition hω.2]
    exact hle

/-- Adjoining a constant assessed quantity preserves coherence. -/
theorem IsCoherent.add_const {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) (c : ℝ) (H : Set Ω) (hH : H.Nonempty) :
    IsCoherent (Sum.elim B (fun _ : Unit ↦ AssessedQuantity.const c H hH)) := by
  classical
  let B' := Sum.elim B (fun _ : Unit ↦ AssessedQuantity.const c H hH)
  intro J hJ s hpos
  let J₀ : Finset ι := J.preimage Sum.inl Sum.inl_injective.injOn
  by_cases hJ₀ : J₀.Nonempty
  · refine hB J₀ hJ₀ (s ∘ Sum.inl) fun ω hω ↦ ?_
    have hωJ : ω ∈ ⋃ k ∈ J, (B' k).active := by
      simp only [mem_iUnion, exists_prop] at hω ⊢
      rcases hω with ⟨i, hi, hωi⟩
      exact ⟨Sum.inl i, Finset.mem_preimage.mp hi, hωi⟩
    have hsub : J₀.image Sum.inl ⊆ J := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      exact Finset.mem_preimage.mp hi
    have hsum_eq :
        ∑ i ∈ J₀, (s ∘ Sum.inl) i * ((B i).quantity ω - (B i).prevision) =
          ∑ k ∈ J, s k * ((B' k).quantity ω - (B' k).prevision) := by
      simp only [Function.comp_apply]
      have hB' :
          ∑ i ∈ J₀, s (Sum.inl i) * ((B i).quantity ω - (B i).prevision) =
            ∑ i ∈ J₀,
              s (Sum.inl i) * ((B' (Sum.inl i)).quantity ω - (B' (Sum.inl i)).prevision) :=
        rfl
      rw [hB', ← Finset.sum_image (f := fun k ↦ s k * ((B' k).quantity ω - (B' k).prevision))
        (fun a _ b _ hab ↦ Sum.inl_injective hab)]
      refine Finset.sum_subset hsub fun k hk hk_not ↦ ?_
      rcases k with i | u
      · exfalso
        exact hk_not (Finset.mem_image_of_mem Sum.inl (Finset.mem_preimage.mpr hk))
      · simp [B', sub_self, mul_zero]
    rw [hsum_eq]
    exact hpos ω hωJ
  · rcases hJ with ⟨k₀, hk₀⟩
    obtain ⟨ω₀, hω₀⟩ := (B' k₀).active_nonempty
    have hωJ : ω₀ ∈ ⋃ k ∈ J, (B' k).active := Set.mem_biUnion hk₀ hω₀
    have hzero :
        ∑ k ∈ J, s k * ((B' k).quantity ω₀ - (B' k).prevision) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases k with i | u
      · exfalso
        exact hJ₀ ⟨i, Finset.mem_preimage.mpr hk⟩
      · simp [B', sub_self, mul_zero]
    have hlt := hpos ω₀ hωJ
    rw [hzero] at hlt
    exact lt_irrefl 0 hlt

end Coherence

/-! ### 4. Concrete coherent and incoherent witnesses on `Fin 3` -/

section Fin3Witnesses

/-- Conditional event `{0} ∣ {0, 1}` on `Fin 3`. -/
@[expose] def fin3ConditionalEventZero : ConditionalEvent (Fin 3) where
  event := {0}
  condition := {0, 1}
  condition_nonempty := ⟨0, by simp⟩

/-- Target event of `fin3ConditionalEventZero` is `{0}`. -/
@[simp, grind =]
theorem fin3ConditionalEventZero_event : fin3ConditionalEventZero.event = {0} := rfl

/-- Conditioning event of `fin3ConditionalEventZero` is `{0, 1}`. -/
@[simp, grind =]
theorem fin3ConditionalEventZero_condition : fin3ConditionalEventZero.condition = {0, 1} := rfl

/-- Conditional event `{1} ∣ {0, 1}` on `Fin 3`. -/
@[expose] def fin3ConditionalEventOne : ConditionalEvent (Fin 3) where
  event := {1}
  condition := {0, 1}
  condition_nonempty := ⟨0, by simp⟩

/-- Target event of `fin3ConditionalEventOne` is `{1}`. -/
@[simp, grind =]
theorem fin3ConditionalEventOne_event : fin3ConditionalEventOne.event = {1} := rfl

/-- Conditioning event of `fin3ConditionalEventOne` is `{0, 1}`. -/
@[simp, grind =]
theorem fin3ConditionalEventOne_condition : fin3ConditionalEventOne.condition = {0, 1} := rfl

/-- Pair of conditional-event assessments `({0} ∣ {0, 1}, x₁)` and `({1} ∣ {0, 1}, x₂)` on
`Fin 3`. -/
noncomputable def fin3ConditionalBook (x₁ x₂ : ℝ) : Fin 2 → AssessedQuantity (Fin 3) :=
  fun i ↦
    if i = 0 then AssessedQuantity.ofConditionalEvent fin3ConditionalEventZero x₁
    else AssessedQuantity.ofConditionalEvent fin3ConditionalEventOne x₂

private lemma fin3ConditionalBook_active (x₁ x₂ : ℝ) (i : Fin 2) :
    (fin3ConditionalBook x₁ x₂ i).active = ({0, 1} : Set (Fin 3)) := by
  fin_cases i <;> rfl

private lemma fin3ConditionalBook_zero_eval (x₁ x₂ : ℝ) :
    (fin3ConditionalBook x₁ x₂ 0).quantity 0 = 1 ∧
      (fin3ConditionalBook x₁ x₂ 0).quantity 1 = 0 ∧
      (fin3ConditionalBook x₁ x₂ 1).quantity 0 = 0 ∧
      (fin3ConditionalBook x₁ x₂ 1).quantity 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fin3ConditionalBook, fin3ConditionalEventZero]
  · change fin3ConditionalEventZero.indicator x₁ 1 = 0
    refine ConditionalEvent.indicator_of_notMem_event ?_ (by simp [fin3ConditionalEventZero])
    simp only [fin3ConditionalEventZero, Set.mem_singleton_iff]
    decide
  · change fin3ConditionalEventOne.indicator x₂ 0 = 0
    refine ConditionalEvent.indicator_of_notMem_event ?_ (by simp [fin3ConditionalEventOne])
    simp only [fin3ConditionalEventOne, Set.mem_singleton_iff]
    decide
  · simp [fin3ConditionalBook, fin3ConditionalEventOne]

/-- Positive coherence witness on `Fin 3`: assessing both `{0} ∣ {0, 1}` and `{1} ∣ {0, 1}` at
`1 / 2` is coherent. -/
theorem isCoherent_fin3ConditionalBook_half :
    IsCoherent (fin3ConditionalBook (1 / 2) (1 / 2)) := by
  intro J hJ s hpos
  rcases hJ with ⟨i₀, hi₀⟩
  have hmem : ∀ ω ∈ ({0, 1} : Set (Fin 3)),
      ω ∈ ⋃ i ∈ J, (fin3ConditionalBook (1 / 2) (1 / 2) i).active := fun ω hω ↦ by
    refine Set.mem_biUnion hi₀ ?_
    rwa [fin3ConditionalBook_active]
  have h0 := hpos 0 (hmem 0 (by simp))
  have h1 := hpos 1 (hmem 1 (by simp))
  obtain ⟨hq00, hq01, hq10, hq11⟩ := fin3ConditionalBook_zero_eval (1 / 2) (1 / 2)
  have hpair :
      ∀ i ∈ J,
        ((fin3ConditionalBook (1 / 2) (1 / 2) i).quantity 0 -
            (fin3ConditionalBook (1 / 2) (1 / 2) i).prevision) +
          ((fin3ConditionalBook (1 / 2) (1 / 2) i).quantity 1 -
            (fin3ConditionalBook (1 / 2) (1 / 2) i).prevision) = 0 := by
    intro i _
    rcases i with ⟨_ | _ | k, hk⟩
    · have hp : (fin3ConditionalBook (1 / 2) (1 / 2) 0).prevision = 1 / 2 := rfl
      change (fin3ConditionalBook (1 / 2) (1 / 2) 0).quantity 0 -
            (fin3ConditionalBook (1 / 2) (1 / 2) 0).prevision +
          ((fin3ConditionalBook (1 / 2) (1 / 2) 0).quantity 1 -
            (fin3ConditionalBook (1 / 2) (1 / 2) 0).prevision) = 0
      rw [hq00, hq01, hp]
      norm_num
    · have hp : (fin3ConditionalBook (1 / 2) (1 / 2) 1).prevision = 1 / 2 := rfl
      change (fin3ConditionalBook (1 / 2) (1 / 2) 1).quantity 0 -
            (fin3ConditionalBook (1 / 2) (1 / 2) 1).prevision +
          ((fin3ConditionalBook (1 / 2) (1 / 2) 1).quantity 1 -
            (fin3ConditionalBook (1 / 2) (1 / 2) 1).prevision) = 0
      rw [hq10, hq11, hp]
      norm_num
    · omega
  have hsum :
      (∑ i ∈ J, s i * ((fin3ConditionalBook (1 / 2) (1 / 2) i).quantity 0 -
          (fin3ConditionalBook (1 / 2) (1 / 2) i).prevision)) +
        (∑ i ∈ J, s i * ((fin3ConditionalBook (1 / 2) (1 / 2) i).quantity 1 -
          (fin3ConditionalBook (1 / 2) (1 / 2) i).prevision)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [← mul_add, hpair i hi, mul_zero]
  linarith

/-- Negative coherence witness on `Fin 3`: assessing both `{0} ∣ {0, 1}` and `{1} ∣ {0, 1}` at
`3 / 4` admits a strict Dutch book on `{0, 1}`. -/
theorem not_isCoherent_fin3ConditionalBook_three_quarters :
    ¬ IsCoherent (fin3ConditionalBook (3 / 4) (3 / 4)) := by
  intro hB
  refine hB Finset.univ Finset.univ_nonempty (fun _ ↦ -1) fun ω hω ↦ ?_
  have hω_mem : ω ∈ ({0, 1} : Set (Fin 3)) := by
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left] at hω
    rcases hω with ⟨i, hi⟩
    rwa [fin3ConditionalBook_active] at hi
  obtain ⟨hq00, hq01, hq10, hq11⟩ := fin3ConditionalBook_zero_eval (3 / 4) (3 / 4)
  have hp0 : (fin3ConditionalBook (3 / 4) (3 / 4) 0).prevision = 3 / 4 := rfl
  have hp1 : (fin3ConditionalBook (3 / 4) (3 / 4) 1).prevision = 3 / 4 := rfl
  rw [Fin.sum_univ_two]
  rcases hω_mem with rfl | hω1
  · rw [hq00, hq10, hp0, hp1]; norm_num
  · simp only [Set.mem_singleton_iff] at hω1
    rw [hω1, hq01, hq11, hp0, hp1]
    norm_num

end Fin3Witnesses

end PaperLib.ProbabilityTheory
