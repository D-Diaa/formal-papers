module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteMDP

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# End Components, Maximal End Components, and Uniform Termination

Structural theory of end components (ECs) and maximal end components (MECs) in finite Markov
decision processes, together with the EC-free peeling rank construction and uniform geometric
termination bounds over all history-dependent randomized schedulers under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.EnabledFiniteMDP.ecStates`, `ProbabilityTheory.EnabledFiniteMDP.ECStepRel`,
  `ProbabilityTheory.EnabledFiniteMDP.IsEndComponent`, `ProbabilityTheory.EnabledFiniteMDP.IsMEC`,
  `ProbabilityTheory.EnabledFiniteMDP.HasNoEndComponents`,
  `ProbabilityTheory.EnabledFiniteMDP.inSomeMEC`:
  definitions and unfolding API for end components, maximal end components, and EC-free MDPs.
- `ProbabilityTheory.EnabledFiniteMDP.IsEndComponent.ec_not_isMDPTerminal`,
  `ProbabilityTheory.EnabledFiniteMDP.IsEndComponent.ec_union_of_not_disjoint`,
  `ProbabilityTheory.EnabledFiniteMDP.exists_isMEC_superset`,
  `ProbabilityTheory.EnabledFiniteMDP.IsMEC.eq_of_state_mem`,
  `ProbabilityTheory.EnabledFiniteMDP.IsMEC.disjoint_states_of_ne`,
  `ProbabilityTheory.EnabledFiniteMDP.IsMEC.mem_of_closed`,
  `ProbabilityTheory.EnabledFiniteMDP.IsEndComponent.exists_mdScheduler_stay`,
  `ProbabilityTheory.EnabledFiniteMDP.IsEndComponent.mem_states_of_isSchedPath_stay`,
  `ProbabilityTheory.EnabledFiniteMDP.finite_isMEC`:
  core structural properties of end components and maximal end components.
- `ProbabilityTheory.EnabledFiniteMDP.exists_escape_state_of_hasNoEndComponents`,
  `ProbabilityTheory.EnabledFiniteMDP.exists_rank_of_hasNoEndComponents`,
  `ProbabilityTheory.EnabledFiniteMDP.sum_pathProb_nonTerminal_succ_le`,
  `ProbabilityTheory.EnabledFiniteMDP.sum_pathProb_nonTerminal_le_of_rank`,
  `ProbabilityTheory.EnabledFiniteMDP.exists_uniform_escape_prob_of_hasNoEndComponents`,
  `ProbabilityTheory.EnabledFiniteMDP.exists_uniform_summable_nonTerminal_of_hasNoEndComponents`:
  EC-free peeling rank, monotone survival probabilities, uniform geometric escape rate across
  all schedulers, and uniform summability of expected non-terminal steps.
- `ProbabilityTheory.exampleECFreeFiniteMDP`, `ProbabilityTheory.exampleMECFiniteMDP`:
  non-degenerate `Fin 3` × `Fin 2` witnesses for EC-free MDPs and 2-state MECs with a terminal
  exit state.
-/

public section

open scoped BigOperators

universe u v

namespace ProbabilityTheory

namespace EnabledFiniteMDP

/-! ### End components and maximal end components -/

section ECDefs

variable {S : Type u} {A : Type v}

/-- The set of states appearing in a state-action pair set `E`. -/
def ecStates (E : Set (S × A)) : Set S :=
  Prod.fst '' E

/-- Definitional characterization of `EnabledFiniteMDP.ecStates`. -/
theorem ecStates_def (E : Set (S × A)) : ecStates E = Prod.fst '' E := by rfl

/-- Membership in `ecStates E` holds iff some action is paired with the state in `E`. -/
@[simp]
theorem mem_ecStates_iff {E : Set (S × A)} {s : S} :
    s ∈ ecStates E ↔ ∃ a : A, (s, a) ∈ E := by
  constructor
  · rintro ⟨⟨s', a⟩, hmem, rfl⟩
    exact ⟨a, hmem⟩
  · rintro ⟨a, hmem⟩
    exact ⟨(s, a), hmem, rfl⟩

/-- `ecStates` distributes over set union. -/
theorem ecStates_union (E₁ E₂ : Set (S × A)) :
    ecStates (E₁ ∪ E₂) = ecStates E₁ ∪ ecStates E₂ :=
  Set.image_union Prod.fst E₁ E₂

/-- `ecStates` is monotone with respect to inclusion. -/
theorem ecStates_mono {E₁ E₂ : Set (S × A)} (h : E₁ ⊆ E₂) :
    ecStates E₁ ⊆ ecStates E₂ :=
  Set.image_mono h

/-- `ecStates E` is nonempty iff `E` is nonempty. -/
theorem ecStates_nonempty_iff {E : Set (S × A)} :
    (ecStates E).Nonempty ↔ E.Nonempty :=
  Set.image_nonempty

end ECDefs

section ECStructure

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- One-step positive-probability transition relation restricted to state-action pairs in `E`. -/
def ECStepRel (M : EnabledFiniteMDP S A) (E : Set (S × A)) (s t : S) : Prop :=
  ∃ a : A, (s, a) ∈ E ∧ 0 < M.trans s a t

/-- Definitional characterization of `EnabledFiniteMDP.ECStepRel`. -/
theorem ecStepRel_def (M : EnabledFiniteMDP S A) (E : Set (S × A)) (s t : S) :
    M.ECStepRel E s t = (∃ a : A, (s, a) ∈ E ∧ 0 < M.trans s a t) := by rfl

/-- Characterization of `EnabledFiniteMDP.ECStepRel`. -/
@[simp]
theorem ecStepRel_iff (M : EnabledFiniteMDP S A) {E : Set (S × A)} {s t : S} :
    M.ECStepRel E s t ↔ ∃ a : A, (s, a) ∈ E ∧ 0 < M.trans s a t := by exact Iff.rfl

/-- `ECStepRel` is monotone in the state-action set `E`. -/
theorem ECStepRel.ecStepRel_mono {M : EnabledFiniteMDP S A} {E₁ E₂ : Set (S × A)} (hsub : E₁ ⊆ E₂)
    {s t : S} (h : M.ECStepRel E₁ s t) : M.ECStepRel E₂ s t := by
  rcases h with ⟨a, hmem, hpos⟩
  exact ⟨a, hsub hmem, hpos⟩

/-- Every restricted step in `ECStepRel` is an underlying MDP step. -/
theorem ECStepRel.ecStepRel_stepRel {M : EnabledFiniteMDP S A} {E : Set (S × A)} {s t : S}
    (h : M.ECStepRel E s t) : M.MDPStepRel s t := by
  rcases h with ⟨a, _, hpos⟩
  exact (M.mdpStepRel_iff).mpr ⟨a, hpos⟩

/-- A nonempty set `E` of enabled state-action pairs is an end component if its positive
transitions stay within `Prod.fst '' E` and its state graph under `M.ECStepRel E` is strongly
connected. -/
def IsEndComponent (M : EnabledFiniteMDP S A) (E : Set (S × A)) : Prop :=
  E.Nonempty ∧
    (∀ p ∈ E, p.2 ∈ M.enabled p.1) ∧
    (∀ p ∈ E, ∀ t : S, 0 < M.trans p.1 p.2 t → t ∈ Prod.fst '' E) ∧
    (∀ s ∈ Prod.fst '' E, ∀ t ∈ Prod.fst '' E, Relation.ReflTransGen (M.ECStepRel E) s t)

/-- Definitional characterization of `EnabledFiniteMDP.IsEndComponent`. -/
theorem isEndComponent_def (M : EnabledFiniteMDP S A) (E : Set (S × A)) :
    M.IsEndComponent E =
      (E.Nonempty ∧
        (∀ p ∈ E, p.2 ∈ M.enabled p.1) ∧
        (∀ p ∈ E, ∀ t : S, 0 < M.trans p.1 p.2 t → t ∈ Prod.fst '' E) ∧
        (∀ s ∈ Prod.fst '' E, ∀ t ∈ Prod.fst '' E,
          Relation.ReflTransGen (M.ECStepRel E) s t)) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsEndComponent`. -/
theorem isEndComponent_iff (M : EnabledFiniteMDP S A) {E : Set (S × A)} :
    M.IsEndComponent E ↔
      E.Nonempty ∧
        (∀ p ∈ E, p.2 ∈ M.enabled p.1) ∧
        (∀ p ∈ E, ∀ t : S, 0 < M.trans p.1 p.2 t → t ∈ Prod.fst '' E) ∧
        (∀ s ∈ Prod.fst '' E, ∀ t ∈ Prod.fst '' E,
          Relation.ReflTransGen (M.ECStepRel E) s t) := by exact Iff.rfl

/-- An end component is nonempty. -/
theorem IsEndComponent.ec_nonempty {M : EnabledFiniteMDP S A} {E : Set (S × A)}
    (hE : M.IsEndComponent E) : E.Nonempty := hE.1

/-- Every state-action pair in an end component is enabled. -/
theorem IsEndComponent.enabled_of_mem {M : EnabledFiniteMDP S A} {E : Set (S × A)}
    (hE : M.IsEndComponent E) {p : S × A} (hp : p ∈ E) : p.2 ∈ M.enabled p.1 := hE.2.1 p hp

/-- Every positive transition from a state-action pair in an end component remains in its state
set. -/
theorem IsEndComponent.ec_closed {M : EnabledFiniteMDP S A} {E : Set (S × A)}
    (hE : M.IsEndComponent E) {p : S × A} (hp : p ∈ E) {t : S} (ht : 0 < M.trans p.1 p.2 t) :
    t ∈ Prod.fst '' E := hE.2.2.1 p hp t ht

/-- Any two states in an end component are mutually reachable via transitions in `E`. -/
theorem IsEndComponent.stronglyConnected {M : EnabledFiniteMDP S A} {E : Set (S × A)}
    (hE : M.IsEndComponent E) {s t : S} (hs : s ∈ Prod.fst '' E) (ht : t ∈ Prod.fst '' E) :
    Relation.ReflTransGen (M.ECStepRel E) s t := hE.2.2.2 s hs t ht

/-- An end component is a maximal end component (MEC) if no strictly larger set of state-action
pairs is also an end component. -/
def IsMEC (M : EnabledFiniteMDP S A) (E : Set (S × A)) : Prop :=
  M.IsEndComponent E ∧ ∀ E' : Set (S × A), M.IsEndComponent E' → E ⊆ E' → E' = E

/-- Definitional characterization of `EnabledFiniteMDP.IsMEC`. -/
theorem isMEC_def (M : EnabledFiniteMDP S A) (E : Set (S × A)) :
    M.IsMEC E =
      (M.IsEndComponent E ∧ ∀ E' : Set (S × A), M.IsEndComponent E' → E ⊆ E' → E' = E) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsMEC`. -/
theorem isMEC_iff (M : EnabledFiniteMDP S A) {E : Set (S × A)} :
    M.IsMEC E ↔
      M.IsEndComponent E ∧ ∀ E' : Set (S × A), M.IsEndComponent E' → E ⊆ E' → E' = E := by
  exact Iff.rfl

/-- Every maximal end component is an end component. -/
theorem IsMEC.isEndComponent {M : EnabledFiniteMDP S A} {E : Set (S × A)} (hE : M.IsMEC E) :
    M.IsEndComponent E := hE.1

/-- Maximality of a maximal end component with respect to end-component supersets. -/
theorem IsMEC.mec_maximal {M : EnabledFiniteMDP S A} {E : Set (S × A)} (hE : M.IsMEC E)
    {E' : Set (S × A)} (hE' : M.IsEndComponent E') (hsub : E ⊆ E') : E' = E :=
  hE.2 E' hE' hsub

/-- An MDP is EC-free if it admits no end components. -/
def HasNoEndComponents (M : EnabledFiniteMDP S A) : Prop :=
  ∀ E : Set (S × A), ¬ M.IsEndComponent E

/-- Definitional characterization of `EnabledFiniteMDP.HasNoEndComponents`. -/
theorem hasNoEndComponents_def (M : EnabledFiniteMDP S A) :
    M.HasNoEndComponents = (∀ E : Set (S × A), ¬ M.IsEndComponent E) := by rfl

/-- Characterization of `EnabledFiniteMDP.HasNoEndComponents`. -/
theorem hasNoEndComponents_iff (M : EnabledFiniteMDP S A) :
    M.HasNoEndComponents ↔ ∀ E : Set (S × A), ¬ M.IsEndComponent E := by exact Iff.rfl

/-- A state belongs to some maximal end component of `M`. -/
def inSomeMEC (M : EnabledFiniteMDP S A) (s : S) : Prop :=
  ∃ E : Set (S × A), M.IsMEC E ∧ s ∈ Prod.fst '' E

/-- Definitional characterization of `EnabledFiniteMDP.inSomeMEC`. -/
theorem inSomeMEC_def (M : EnabledFiniteMDP S A) (s : S) :
    M.inSomeMEC s = (∃ E : Set (S × A), M.IsMEC E ∧ s ∈ Prod.fst '' E) := by rfl

/-- Characterization of `EnabledFiniteMDP.inSomeMEC`. -/
@[simp]
theorem inSomeMEC_iff (M : EnabledFiniteMDP S A) {s : S} :
    M.inSomeMEC s ↔ ∃ E : Set (S × A), M.IsMEC E ∧ s ∈ Prod.fst '' E := by exact Iff.rfl

/-! ### Core structural theorems on ECs and MECs -/

/-- No state belonging to an end component is terminal. -/
theorem IsEndComponent.ec_not_isMDPTerminal {M : EnabledFiniteMDP S A} {E : Set (S × A)}
    (hE : M.IsEndComponent E) {s : S} (hs : s ∈ Prod.fst '' E) : ¬ M.IsMDPTerminal s := by
  rcases hs with ⟨⟨s', a⟩, hmem, rfl⟩
  exact (M.not_isMDPTerminal_iff_nonempty).mpr ⟨a, hE.enabled_of_mem hmem⟩

/-- The union of two end components sharing at least one state is an end component. -/
theorem IsEndComponent.ec_union_of_not_disjoint {M : EnabledFiniteMDP S A} {E₁ E₂ : Set (S × A)}
    (h₁ : M.IsEndComponent E₁) (h₂ : M.IsEndComponent E₂)
    (hinter : (Prod.fst '' E₁ ∩ Prod.fst '' E₂).Nonempty) :
    M.IsEndComponent (E₁ ∪ E₂) := by
  refine ⟨h₁.ec_nonempty.mono Set.subset_union_left, ?_, ?_, ?_⟩
  · rintro p (hp | hp)
    · exact h₁.enabled_of_mem hp
    · exact h₂.enabled_of_mem hp
  · rintro p (hp | hp) t ht
    · exact Set.image_mono Set.subset_union_left (h₁.ec_closed hp ht)
    · exact Set.image_mono Set.subset_union_right (h₂.ec_closed hp ht)
  · rcases hinter with ⟨w, hw₁, hw₂⟩
    have hmono₁ : ∀ {u v : S}, Relation.ReflTransGen (M.ECStepRel E₁) u v →
        Relation.ReflTransGen (M.ECStepRel (E₁ ∪ E₂)) u v :=
      fun h ↦ Relation.ReflTransGen.mono
        (fun _ _ hr ↦ ECStepRel.ecStepRel_mono Set.subset_union_left hr) _ _ h
    have hmono₂ : ∀ {u v : S}, Relation.ReflTransGen (M.ECStepRel E₂) u v →
        Relation.ReflTransGen (M.ECStepRel (E₁ ∪ E₂)) u v :=
      fun h ↦ Relation.ReflTransGen.mono
        (fun _ _ hr ↦ ECStepRel.ecStepRel_mono Set.subset_union_right hr) _ _ h
    intro s hs t ht
    rw [Set.image_union] at hs ht
    have hsw : Relation.ReflTransGen (M.ECStepRel (E₁ ∪ E₂)) s w := by
      rcases hs with hs₁ | hs₂
      · exact hmono₁ (h₁.stronglyConnected hs₁ hw₁)
      · exact hmono₂ (h₂.stronglyConnected hs₂ hw₂)
    have hwt : Relation.ReflTransGen (M.ECStepRel (E₁ ∪ E₂)) w t := by
      rcases ht with ht₁ | ht₂
      · exact hmono₁ (h₁.stronglyConnected hw₁ ht₁)
      · exact hmono₂ (h₂.stronglyConnected hw₂ ht₂)
    exact hsw.trans hwt

/-- Every end component is contained in some maximal end component. -/
theorem exists_isMEC_superset (M : EnabledFiniteMDP S A) {E : Set (S × A)}
    (hE : M.IsEndComponent E) : ∃ E' : Set (S × A), M.IsMEC E' ∧ E ⊆ E' := by
  classical
  let cands : Finset (Finset (S × A)) :=
    Finset.univ.filter fun F ↦ M.IsEndComponent (F : Set (S × A)) ∧ E ⊆ (F : Set (S × A))
  have hmem0 : E.toFinset ∈ cands := by
    simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
    exact ⟨hE, Set.Subset.rfl⟩
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image cands Finset.card ⟨E.toFinset, hmem0⟩
  simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and] at hFmem
  refine ⟨(F : Set (S × A)), ⟨hFmem.1, ?_⟩, hFmem.2⟩
  intro E' hE' hsub
  have hmem' : E'.toFinset ∈ cands := by
    simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
    exact ⟨hE', hFmem.2.trans hsub⟩
  have hcard : E'.toFinset.card ≤ F.card := hFmax E'.toFinset hmem'
  have hsubFin : F ⊆ E'.toFinset := by
    intro p hp
    exact Set.mem_toFinset.mpr (hsub hp)
  have hEqFin : F = E'.toFinset := Finset.eq_of_subset_of_card_le hsubFin hcard
  calc
    E' = (E'.toFinset : Set (S × A)) := (Set.coe_toFinset E').symm
    _ = (F : Set (S × A)) := congrArg (fun X : Finset (S × A) ↦ (X : Set (S × A))) hEqFin.symm

/-- Two maximal end components that share a state must be equal. -/
theorem IsMEC.eq_of_state_mem {M : EnabledFiniteMDP S A} {E₁ E₂ : Set (S × A)}
    (h₁ : M.IsMEC E₁) (h₂ : M.IsMEC E₂) {s : S}
    (hs₁ : s ∈ Prod.fst '' E₁) (hs₂ : s ∈ Prod.fst '' E₂) : E₁ = E₂ := by
  have hunion : M.IsEndComponent (E₁ ∪ E₂) :=
    h₁.isEndComponent.ec_union_of_not_disjoint h₂.isEndComponent ⟨s, hs₁, hs₂⟩
  have hEq₁ : E₁ ∪ E₂ = E₁ := h₁.mec_maximal hunion Set.subset_union_left
  have hEq₂ : E₁ ∪ E₂ = E₂ := h₂.mec_maximal hunion Set.subset_union_right
  exact hEq₁.symm.trans hEq₂

/-- Distinct maximal end components have disjoint state sets. -/
theorem IsMEC.disjoint_states_of_ne {M : EnabledFiniteMDP S A} {E₁ E₂ : Set (S × A)}
    (h₁ : M.IsMEC E₁) (h₂ : M.IsMEC E₂) (hne : E₁ ≠ E₂) :
    Disjoint (Prod.fst '' E₁) (Prod.fst '' E₂) :=
  Set.disjoint_left.mpr fun _ hs₁ hs₂ ↦ hne (h₁.eq_of_state_mem h₂ hs₁ hs₂)

/-- If a state belongs to a maximal end component `E` and an enabled action at that state has all
positive transitions inside `Prod.fst '' E`, then `(s, a) ∈ E`. -/
theorem IsMEC.mem_of_closed {M : EnabledFiniteMDP S A} {E : Set (S × A)} (hE : M.IsMEC E)
    {s : S} {a : A} (hs : s ∈ Prod.fst '' E) (ha : a ∈ M.enabled s)
    (hclosed : ∀ t : S, 0 < M.trans s a t → t ∈ Prod.fst '' E) : (s, a) ∈ E := by
  have hstates : Prod.fst '' insert (s, a) E = Prod.fst '' E := by
    rw [Set.image_insert_eq, Set.insert_eq_of_mem hs]
  have hEC : M.IsEndComponent (insert (s, a) E) := by
    refine ⟨hE.isEndComponent.ec_nonempty.mono (Set.subset_insert _ _), ?_, ?_, ?_⟩
    · rintro p (rfl | hp)
      · exact ha
      · exact hE.isEndComponent.enabled_of_mem hp
    · rintro p (rfl | hp) t ht
      · rw [hstates]
        exact hclosed t ht
      · rw [hstates]
        exact hE.isEndComponent.ec_closed hp ht
    · intro u hu v hv
      rw [hstates] at hu hv
      exact Relation.ReflTransGen.mono
        (fun _ _ hr ↦ ECStepRel.ecStepRel_mono (Set.subset_insert _ _) hr) u v
        (hE.isEndComponent.stronglyConnected hu hv)
  have hEq : insert (s, a) E = E := hE.mec_maximal hEC (Set.subset_insert _ _)
  rw [← hEq]
  exact Set.mem_insert (s, a) E

/-- For any end component `E`, there exists a memoryless deterministic scheduler selecting an
action from `E` at every state of `E`. -/
theorem IsEndComponent.exists_mdScheduler_stay {M : EnabledFiniteMDP S A} {E : Set (S × A)}
    (hE : M.IsEndComponent E) :
    ∃ σ : MDScheduler M, ∀ s ∈ Prod.fst '' E, (s, σ.act s) ∈ E := by
  classical
  let a₀ : A := hE.ec_nonempty.some.2
  refine ⟨{
    act := fun s ↦
      if hs : s ∈ Prod.fst '' E then
        Classical.choose ((mem_ecStates_iff (E := E)).mp hs)
      else if hnt : ¬ M.IsMDPTerminal s then
        Classical.choose ((M.not_isMDPTerminal_iff_nonempty).mp hnt)
      else a₀
    act_mem := fun s hnt ↦ by
      by_cases hs : s ∈ Prod.fst '' E
      · simp only [hs, ↓reduceDIte]
        exact hE.enabled_of_mem (Classical.choose_spec ((mem_ecStates_iff (E := E)).mp hs))
      · simp only [hs, ↓reduceDIte, hnt]
        exact Classical.choose_spec ((M.not_isMDPTerminal_iff_nonempty).mp hnt)
  }, ?_⟩
  intro s hs
  simp only [hs, ↓reduceDIte]
  exact Classical.choose_spec ((mem_ecStates_iff (E := E)).mp hs)

/-- Any finite `σ`-path under a staying memoryless deterministic scheduler that starts in an end
component `E` remains in `Prod.fst '' E`. -/
theorem IsEndComponent.mem_states_of_isSchedPath_stay {M : EnabledFiniteMDP S A} {E : Set (S × A)}
    (hE : M.IsEndComponent E) {σ : MDScheduler M}
    (hstay : ∀ s ∈ Prod.fst '' E, (s, σ.act s) ∈ E)
    {h : FiniteHistory S A} (hpath : σ.toScheduler.IsSchedPath h)
    (hhead : h.head ∈ Prod.fst '' E) : h.histLast ∈ Prod.fst '' E := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s =>
    simpa using hhead
  | hsnoc h a t ih =>
    rw [MDPScheduler.isSchedPath_snoc_iff] at hpath
    have hhead' : h.head ∈ Prod.fst '' E := by simpa using hhead
    have hlast : h.histLast ∈ Prod.fst '' E := ih hpath.1 hhead'
    have ha : a = σ.act h.histLast := by
      by_contra hne
      have hp := hpath.2.1
      simp [MDScheduler.toScheduler_choose, PMF.pure_apply, hne] at hp
    rw [FiniteHistory.histLast_histSnoc]
    have hmem : (h.histLast, a) ∈ E := by
      rw [ha]
      exact hstay h.histLast hlast
    exact hE.ec_closed hmem hpath.2.2

/-- The set of all maximal end components of a finite MDP is finite. -/
theorem finite_isMEC (M : EnabledFiniteMDP S A) : Set.Finite {E : Set (S × A) | M.IsMEC E} :=
  Set.toFinite _

/-- The subtype of maximal end components of a finite MDP is finite. -/
theorem finite_isMEC_subtype (M : EnabledFiniteMDP S A) : Finite {E : Set (S × A) // M.IsMEC E} :=
  (M.finite_isMEC).to_subtype

/-- The number of maximal end components is at most the number of states. -/
theorem natCard_isMEC_le_card (M : EnabledFiniteMDP S A) :
    Nat.card {E : Set (S × A) // M.IsMEC E} ≤ Fintype.card S := by
  classical
  have : Finite {E : Set (S × A) // M.IsMEC E} := M.finite_isMEC_subtype
  let f : {E : Set (S × A) // M.IsMEC E} → S :=
    fun E ↦ E.2.isEndComponent.ec_nonempty.some.1
  have hinj : Function.Injective f := by
    intro E₁ E₂ hEq
    have hmem₁ : f E₁ ∈ Prod.fst '' E₁.1 :=
      ⟨E₁.2.isEndComponent.ec_nonempty.some, E₁.2.isEndComponent.ec_nonempty.some_mem, rfl⟩
    have hmem₂ : f E₁ ∈ Prod.fst '' E₂.1 := by
      rw [hEq]
      exact ⟨E₂.2.isEndComponent.ec_nonempty.some, E₂.2.isEndComponent.ec_nonempty.some_mem, rfl⟩
    exact Subtype.ext (E₁.2.eq_of_state_mem E₂.2 hmem₁ hmem₂)
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f hinj

/-! ### EC-free peeling and rank construction -/

/-- In an EC-free MDP, every nonempty finite set `U` of states contains a state from
which every enabled action can escape `U` with positive probability. -/
theorem exists_escape_state_of_hasNoEndComponents (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) {U : Finset S} (hne : U.Nonempty) :
    ∃ s ∈ U, ∀ a ∈ M.enabled s, ∃ t ∉ U, 0 < M.trans s a t := by
  classical
  by_contra h
  push Not at h
  have hclosed : ∀ s ∈ U, ∃ a ∈ M.enabled s, ∀ t : S, 0 < M.trans s a t → t ∈ U := by
    intro s hs
    obtain ⟨a, ha, hstay⟩ := h s hs
    refine ⟨a, ha, fun t ht ↦ ?_⟩
    by_contra htU
    exact absurd ht (not_lt.mpr (hstay t htU))
  obtain ⟨s_init, hs_init⟩ := hne
  obtain ⟨a_def, _, _⟩ := hclosed s_init hs_init
  let act : S → A := fun s ↦
    if hs : s ∈ U then Classical.choose (hclosed s hs) else a_def
  have hact_en : ∀ s ∈ U, act s ∈ M.enabled s := fun s hs ↦ by
    simp only [act, hs, ↓reduceDIte]
    exact (Classical.choose_spec (hclosed s hs)).1
  have hact_stay : ∀ s ∈ U, ∀ t : S, 0 < M.trans s (act s) t → t ∈ U := fun s hs t ht ↦ by
    simp only [act, hs, ↓reduceDIte] at ht
    exact (Classical.choose_spec (hclosed s hs)).2 t ht
  let R : S → S → Prop := fun s t ↦ s ∈ U ∧ 0 < M.trans s (act s) t
  have hR_mem : ∀ {s t : S}, s ∈ U → Relation.ReflTransGen R s t → t ∈ U := by
    intro s t hs hrt
    induction hrt with
    | refl => exact hs
    | tail _ hstep _ => exact hact_stay _ hstep.1 _ hstep.2
  let reach : S → Finset S := fun s ↦ U.filter (fun t ↦ Relation.ReflTransGen R s t)
  obtain ⟨s₀, hs₀U, hs₀min⟩ :=
    Finset.exists_min_image U (fun s ↦ (reach s).card) ⟨s_init, hs_init⟩
  let C : Finset S := reach s₀
  have hs₀C : s₀ ∈ C := Finset.mem_filter.mpr ⟨hs₀U, Relation.ReflTransGen.refl⟩
  have hCU : ∀ s ∈ C, s ∈ U := fun s hs ↦ (Finset.mem_filter.mp hs).1
  have hC_closed : ∀ s ∈ C, ∀ t : S, 0 < M.trans s (act s) t → t ∈ C := by
    intro s hs t ht
    have hsU : s ∈ U := hCU s hs
    have hsReach : Relation.ReflTransGen R s₀ s := (Finset.mem_filter.mp hs).2
    have htU : t ∈ U := hact_stay s hsU t ht
    exact Finset.mem_filter.mpr ⟨htU, hsReach.tail ⟨hsU, ht⟩⟩
  have hreach_eq : ∀ u ∈ C, reach u = C := by
    intro u hu
    have huU : u ∈ U := hCU u hu
    have huReach : Relation.ReflTransGen R s₀ u := (Finset.mem_filter.mp hu).2
    have hsub : reach u ⊆ C := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvU, huv⟩
      exact Finset.mem_filter.mpr ⟨hvU, huReach.trans huv⟩
    exact Finset.eq_of_subset_of_card_le hsub (hs₀min u huU)
  let E : Set (S × A) := {p | p.1 ∈ C ∧ p.2 = act p.1}
  have hstatesE : Prod.fst '' E = (C : Set S) := by
    ext s
    constructor
    · rintro ⟨⟨s', a⟩, ⟨hs', _⟩, rfl⟩
      exact hs'
    · intro hs
      exact ⟨(s, act s), ⟨hs, rfl⟩, rfl⟩
  have hEC : M.IsEndComponent E := by
    refine ⟨⟨(s₀, act s₀), hs₀C, rfl⟩, ?_, ?_, ?_⟩
    · rintro ⟨s, a⟩ ⟨hsC, haEq⟩
      dsimp only at hsC haEq ⊢
      rw [haEq]
      exact hact_en s (hCU s hsC)
    · rintro ⟨s, a⟩ ⟨hsC, haEq⟩ t ht
      dsimp only at hsC haEq ht ⊢
      rw [haEq] at ht
      rw [hstatesE]
      exact hC_closed s hsC t ht
    · intro u hu v hv
      rw [hstatesE] at hu hv
      have hvReach : Relation.ReflTransGen R u v := by
        have hv' : v ∈ reach u := by
          rw [hreach_eq u hu]
          exact hv
        exact (Finset.mem_filter.mp hv').2
      have hlift : ∀ {x y : S}, x ∈ C → Relation.ReflTransGen R x y →
          y ∈ C ∧ Relation.ReflTransGen (M.ECStepRel E) x y := by
        intro x y hx hxy
        induction hxy with
        | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
        | tail _ hstep ih =>
          rcases ih with ⟨hwC, hxw⟩
          refine ⟨hC_closed _ hwC _ hstep.2, ?_⟩
          exact hxw.tail ⟨act _, ⟨hwC, rfl⟩, hstep.2⟩
      exact (hlift hu hvReach).2
  exact hno E hEC

private noncomputable def peelLayer (M : EnabledFiniteMDP S A) : ℕ → Finset S
  | 0 => by
      classical
      exact Finset.univ.filter fun s ↦ M.IsMDPTerminal s
  | k + 1 => by
      classical
      exact M.peelLayer k ∪
        Finset.univ.filter fun s ↦ ∀ a ∈ M.enabled s, ∃ t ∈ M.peelLayer k, 0 < M.trans s a t

private theorem peelLayer_mono (M : EnabledFiniteMDP S A) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    M.peelLayer k₁ ⊆ M.peelLayer k₂ := by
  classical
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans Finset.subset_union_left

private theorem mem_peelLayer_zero_iff (M : EnabledFiniteMDP S A) (s : S) :
    s ∈ M.peelLayer 0 ↔ M.IsMDPTerminal s := by
  classical
  simp [peelLayer]

private theorem mem_peelLayer_succ_iff (M : EnabledFiniteMDP S A) (k : ℕ) (s : S) :
    s ∈ M.peelLayer (k + 1) ↔
      s ∈ M.peelLayer k ∨ ∀ a ∈ M.enabled s, ∃ t ∈ M.peelLayer k, 0 < M.trans s a t := by
  classical
  simp [peelLayer]

private theorem peelLayer_card_lt_of_ne_univ (M : EnabledFiniteMDP S A) (hno : M.HasNoEndComponents)
    (k : ℕ) (hne : M.peelLayer k ≠ Finset.univ) :
    (M.peelLayer k).card < (M.peelLayer (k + 1)).card := by
  classical
  let U : Finset S := Finset.univ \ M.peelLayer k
  have hUne : U.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext s
    simp only [Finset.mem_univ, iff_true]
    by_contra hs
    have : s ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩
    rw [hemp] at this
    exact Finset.notMem_empty s this
  obtain ⟨s, hsU, hesc⟩ := M.exists_escape_state_of_hasNoEndComponents hno hUne
  have hsNot : s ∉ M.peelLayer k := (Finset.mem_sdiff.mp hsU).2
  have hsSucc : s ∈ M.peelLayer (k + 1) := by
    rw [M.mem_peelLayer_succ_iff]
    right
    intro a ha
    obtain ⟨t, htU, hpos⟩ := hesc a ha
    have htk : t ∈ M.peelLayer k := by
      by_contra htn
      exact htU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htn⟩)
    exact ⟨t, htk, hpos⟩
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun hEq ↦ hsNot (hEq ▸ hsSucc)⟩)

private theorem peelLayer_eq_univ_or_card_ge (M : EnabledFiniteMDP S A) (hno : M.HasNoEndComponents)
    :
    ∀ k : ℕ, M.peelLayer k = Finset.univ ∨ k ≤ (M.peelLayer k).card
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
      classical
      rcases M.peelLayer_eq_univ_or_card_ge hno k with huniv | hge
      · left
        exact Finset.univ_subset_iff.mp (huniv ▸ Finset.subset_union_left)
      · by_cases hne : M.peelLayer k = Finset.univ
        · left
          exact Finset.univ_subset_iff.mp (hne ▸ Finset.subset_union_left)
        · right
          have hlt := M.peelLayer_card_lt_of_ne_univ hno k hne
          omega

private theorem peelLayer_card_eq_univ (M : EnabledFiniteMDP S A) (hno : M.HasNoEndComponents) :
    M.peelLayer (Fintype.card S) = Finset.univ := by
  rcases M.peelLayer_eq_univ_or_card_ge hno (Fintype.card S) with huniv | hge
  · exact huniv
  · exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hge)

/-- Every EC-free finite MDP admits a rank function bounded by `Fintype.card S` that vanishes on
terminal states and strictly decreases with positive probability under every enabled action from
every non-terminal state. -/
theorem exists_rank_of_hasNoEndComponents (M : EnabledFiniteMDP S A) (hno : M.HasNoEndComponents) :
    ∃ rank : S → ℕ,
      (∀ s : S, rank s ≤ Fintype.card S) ∧
      (∀ s : S, M.IsMDPTerminal s → rank s = 0) ∧
      (∀ s : S, ¬ M.IsMDPTerminal s → ∀ a ∈ M.enabled s,
        ∃ t : S, 0 < M.trans s a t ∧ rank t < rank s) := by
  classical
  have hex : ∀ s : S, ∃ k : ℕ, s ∈ M.peelLayer k := fun s ↦
    ⟨Fintype.card S, by rw [M.peelLayer_card_eq_univ hno]; exact Finset.mem_univ s⟩
  let rank : S → ℕ := fun s ↦ Nat.find (hex s)
  refine ⟨rank, ?_, ?_, ?_⟩
  · intro s
    exact Nat.find_min' (hex s) (by rw [M.peelLayer_card_eq_univ hno]; exact Finset.mem_univ s)
  · intro s hterm
    exact Nat.eq_zero_of_le_zero
      (Nat.find_min' (hex s) ((M.mem_peelLayer_zero_iff s).mpr hterm))
  · intro s hnt a ha
    have hmem : s ∈ M.peelLayer (rank s) := Nat.find_spec (hex s)
    cases hrank : rank s with
    | zero =>
      rw [hrank, M.mem_peelLayer_zero_iff] at hmem
      exact absurd hmem hnt
    | succ k =>
      rw [hrank, M.mem_peelLayer_succ_iff] at hmem
      have hnotk : s ∉ M.peelLayer k :=
        Nat.find_min (hex s) (show k < rank s by rw [hrank]; exact Nat.lt_succ_self k)
      rcases hmem with hk | hesc
      · exact absurd hk hnotk
      · obtain ⟨t, htk, hpos⟩ := hesc a ha
        refine ⟨t, hpos, ?_⟩
        have htle : rank t ≤ k := Nat.find_min' (hex t) htk
        omega

/-! ### Uniform geometric termination bounds -/

/-- Every finite MDP admits a strictly positive lower bound `p ≤ 1` on all positive transition
probabilities. -/
theorem exists_min_pos_trans (M : EnabledFiniteMDP S A) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ (s : S) (a : A) (t : S), 0 < M.trans s a t → p ≤ M.trans s a t := by
  classical
  let P : Finset (S × A × S) := Finset.univ.filter fun x ↦ 0 < M.trans x.1 x.2.1 x.2.2
  by_cases hne : P.Nonempty
  · obtain ⟨x₀, hx₀P, hx₀min⟩ :=
      Finset.exists_min_image P (fun x ↦ M.trans x.1 x.2.1 x.2.2) hne
    refine ⟨M.trans x₀.1 x₀.2.1 x₀.2.2, (Finset.mem_filter.mp hx₀P).2,
      M.trans_le_one x₀.1 x₀.2.1 x₀.2.2, ?_⟩
    intro s a t hpos
    exact hx₀min (s, a, t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    intro s a t hpos
    have hmem : (s, a, t) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
    rw [hne] at hmem
    exact absurd hmem (Finset.notMem_empty _)

private def finConsEquiv {α : Type*} (n : ℕ) :
    α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨x, g⟩ ↦ by
    apply Prod.ext
    · simp
    · funext i; simp
  right_inv f := Fin.cons_self_tail f

private def finAppendEquiv {α : Type*} (n₁ n₂ : ℕ) :
    (Fin n₁ → α) × (Fin n₂ → α) ≃ (Fin (n₁ + n₂) → α) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i ↦ f (Fin.castAdd n₂ i), fun j ↦ f (Fin.natAdd n₁ j))
  left_inv := fun ⟨g, h⟩ ↦ by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv f := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

private theorem list_ofFn_finAppend {α : Type*} {n₁ n₂ : ℕ}
    (g : Fin n₁ → α) (h : Fin n₂ → α) :
    List.ofFn (Fin.append g h) = List.ofFn g ++ List.ofFn h := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i hi₁ hi₂
    have hi1 : i < n₁ + n₂ := by simpa [List.length_ofFn] using hi₁
    rw [List.getElem_ofFn]
    by_cases hi : i < n₁
    · rw [List.getElem_append_left (by simpa [List.length_ofFn] using hi), List.getElem_ofFn]
      have hcast : (⟨i, hi1⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨i, hi⟩ := rfl
      rw [hcast, Fin.append_left]
    · have hge : (List.ofFn g).length ≤ i := by
        simpa [List.length_ofFn] using not_lt.mp hi
      rw [List.getElem_append_right hge, List.getElem_ofFn]
      have hlt : i - n₁ < n₂ := by omega
      have hnat : (⟨i, hi1⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨i - n₁, hlt⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [hnat, Fin.append_right]
      congr 1
      ext
      simp

/-- The non-terminal survival probability sum at horizon `n` is nonnegative. -/
theorem sum_pathProb_nonTerminal_nonneg (M : EnabledFiniteMDP S A) [DecidablePred M.IsMDPTerminal]
    (σ : MDPScheduler M) (s : S) (n : ℕ) :
    0 ≤ ∑ f : Fin n → A × S,
      if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0 := by
  refine Finset.sum_nonneg fun f _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact M.pathProb_nonneg σ ⟨s, List.ofFn f⟩

/-- The non-terminal survival probability sum at horizon `n` is at most `1`. -/
theorem sum_pathProb_nonTerminal_le_one (M : EnabledFiniteMDP S A) [DecidablePred M.IsMDPTerminal]
    (σ : MDPScheduler M) (s : S) (n : ℕ) :
    ∑ f : Fin n → A × S,
      (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0) ≤ 1 := by
  calc
    ∑ f : Fin n → A × S,
      (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0)
      ≤ ∑ f : Fin n → A × S, M.pathProb σ ⟨s, List.ofFn f⟩ := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        split_ifs
        · exact M.pathProb_nonneg σ ⟨s, List.ofFn f⟩
        · exact le_rfl
    _ ≤ 1 := M.sum_pathProb_length_le_one σ s n

/-- Starting from a terminal state, the non-terminal survival probability sum vanishes at every
horizon `n`. -/
theorem sum_pathProb_nonTerminal_of_isTerminal (M : EnabledFiniteMDP S A)
    [DecidablePred M.IsMDPTerminal]
    (σ : MDPScheduler M) {s : S} (ht : M.IsMDPTerminal s) (n : ℕ) :
    ∑ f : Fin n → A × S,
      (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0) = 0 := by
  cases n with
  | zero =>
    rw [Fintype.sum_unique, List.ofFn_zero, ← FiniteHistory.histSingleton_def,
      FiniteHistory.histLast_histSingleton]
    simp [ht]
  | succ k =>
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    split_ifs with hnt
    · rfl
    · let a : A := (f 0).1
      let t : S := (f 0).2
      let h₁ : FiniteHistory S A := (FiniteHistory.histSingleton s).histSnoc a t
      let h₂ : FiniteHistory S A := ⟨t, List.ofFn (Fin.tail f)⟩
      have hEq : (⟨s, List.ofFn f⟩ : FiniteHistory S A) = h₁.histAppend h₂ := by
        refine FiniteHistory.ext (by simp [h₁]) ?_
        simp only [h₁, h₂, FiniteHistory.steps_histAppend, FiniteHistory.steps_histSnoc,
          FiniteHistory.steps_histSingleton, List.nil_append, List.singleton_append,
          List.ofFn_succ, a, t]
        rfl
      have hjoin : h₁.histLast = h₂.head := by simp [h₁, h₂]
      rw [hEq, M.pathProb_append σ hjoin, M.pathProb_snoc]
      simp [h₁, M.trans_eq_zero_of_isMDPTerminal ht]

private theorem sum_pathProb_nonTerminal_add (M : EnabledFiniteMDP S A)
    [DecidablePred M.IsMDPTerminal]
    (σ : MDPScheduler M) (s : S) (n₁ n₂ : ℕ) :
    ∑ f : Fin (n₁ + n₂) → A × S,
      (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0) =
    ∑ g : Fin n₁ → A × S,
      if ¬ M.IsMDPTerminal (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn g⟩ *
          ∑ h : Fin n₂ → A × S,
            if ¬ M.IsMDPTerminal
                (⟨(⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast, List.ofFn h⟩ :
                  FiniteHistory S A).histLast then
              M.pathProb (σ.schedResidual ⟨s, List.ofFn g⟩)
                ⟨(⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast, List.ofFn h⟩
            else 0
      else 0 := by
  rw [← Equiv.sum_comp (finAppendEquiv (α := A × S) n₁ n₂), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  let π : FiniteHistory S A := ⟨s, List.ofFn g⟩
  have hrew : ∀ h : Fin n₂ → A × S,
      (⟨s, List.ofFn (finAppendEquiv n₁ n₂ (g, h))⟩ : FiniteHistory S A) =
        π.histAppend ⟨π.histLast, List.ofFn h⟩ := fun h ↦ by
    refine FiniteHistory.ext (by simp [π]) ?_
    rw [FiniteHistory.steps_histAppend]
    change List.ofFn (Fin.append g h) = π.steps ++ List.ofFn h
    rw [list_ofFn_finAppend]
  have hinner :
      ∑ h : Fin n₂ → A × S,
        (if ¬ M.IsMDPTerminal (⟨s, List.ofFn (finAppendEquiv n₁ n₂ (g, h))⟩ :
            FiniteHistory S A).histLast then
          M.pathProb σ ⟨s, List.ofFn (finAppendEquiv n₁ n₂ (g, h))⟩
        else 0) =
      M.pathProb σ π *
        ∑ h : Fin n₂ → A × S,
          (if ¬ M.IsMDPTerminal (⟨π.histLast, List.ofFn h⟩ : FiniteHistory S A).histLast then
            M.pathProb (σ.schedResidual π) ⟨π.histLast, List.ofFn h⟩
          else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hrew h]
    have hjoin : π.histLast = (⟨π.histLast, List.ofFn h⟩ : FiniteHistory S A).head := rfl
    rw [FiniteHistory.histLast_histAppend_eq π _ hjoin, M.pathProb_append σ hjoin]
    split_ifs <;> ring
  rw [hinner]
  by_cases hnt : ¬ M.IsMDPTerminal π.histLast
  · simp [π, hnt]
  · simp only [π, hnt, ↓reduceIte]
    have hterm : M.IsMDPTerminal π.histLast := not_not.mp hnt
    rw [M.sum_pathProb_nonTerminal_of_isTerminal (σ.schedResidual π) hterm n₂, mul_zero]

/-- Submultiplicativity of non-terminal survival probabilities under uniform horizon-`n₂`
bounds across all schedulers and states. -/
theorem sum_pathProb_nonTerminal_add_le (M : EnabledFiniteMDP S A) [DecidablePred M.IsMDPTerminal]
    {n₂ : ℕ} {c : ℝ}
    (hc : ∀ (σ' : MDPScheduler M) (t : S),
      ∑ h : Fin n₂ → A × S,
        (if ¬ M.IsMDPTerminal (⟨t, List.ofFn h⟩ : FiniteHistory S A).histLast then
          M.pathProb σ' ⟨t, List.ofFn h⟩
        else 0) ≤ c)
    (σ : MDPScheduler M) (s : S) (n₁ : ℕ) :
    ∑ f : Fin (n₁ + n₂) → A × S,
      (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0) ≤
    (∑ g : Fin n₁ → A × S,
      if ¬ M.IsMDPTerminal (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn g⟩
      else 0) * c := by
  rw [M.sum_pathProb_nonTerminal_add σ s n₁ n₂, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  by_cases hnt : ¬ M.IsMDPTerminal (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast
  · simp only [hnt]
    exact mul_le_mul_of_nonneg_left (hc _ _) (M.pathProb_nonneg σ ⟨s, List.ofFn g⟩)
  · simp [hnt]

/-- The non-terminal survival probability sum is monotonically decreasing in the step count. -/
theorem sum_pathProb_nonTerminal_succ_le (M : EnabledFiniteMDP S A) [DecidablePred M.IsMDPTerminal]
    (σ : MDPScheduler M) (s : S) (n : ℕ) :
    ∑ f : Fin (n + 1) → A × S,
      (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0) ≤
    ∑ f : Fin n → A × S,
      if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0 := by
  have h := M.sum_pathProb_nonTerminal_add_le (n₂ := 1) (c := 1)
    (fun σ' t ↦ M.sum_pathProb_nonTerminal_le_one σ' t 1) σ s n
  simpa using h

/-- The non-terminal survival probability sum is antitone in the horizon length. -/
theorem sum_pathProb_nonTerminal_antitone (M : EnabledFiniteMDP S A) [DecidablePred M.IsMDPTerminal]
    (σ : MDPScheduler M) (s : S) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    ∑ f : Fin n₂ → A × S,
      (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0) ≤
    ∑ f : Fin n₁ → A × S,
      if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0 := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact (M.sum_pathProb_nonTerminal_succ_le σ s _).trans ih

private theorem sum_pathProb_nonTerminal_cons_expand (M : EnabledFiniteMDP S A)
    [DecidablePred M.IsMDPTerminal] (σ : MDPScheduler M) (s : S) (k : ℕ) :
    ∑ f : Fin (k + 1) → A × S,
      (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨s, List.ofFn f⟩
      else 0) =
    ∑ a : A, (σ.choose (FiniteHistory.histSingleton s) a).toReal *
      ∑ t : S, M.trans s a t *
        ∑ g : Fin k → A × S,
          if ¬ M.IsMDPTerminal (⟨t, List.ofFn g⟩ : FiniteHistory S A).histLast then
            M.pathProb (σ.schedResidual ((FiniteHistory.histSingleton s).histSnoc a t)) ⟨t,
              List.ofFn g⟩
          else 0 := by
  rw [← Equiv.sum_comp (finConsEquiv (α := A × S) k), Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  let h₁ : FiniteHistory S A := (FiniteHistory.histSingleton s).histSnoc a t
  let h₂ : FiniteHistory S A := ⟨t, List.ofFn g⟩
  have hEq : (⟨s, List.ofFn (finConsEquiv k ((a, t), g))⟩ : FiniteHistory S A) =
      h₁.histAppend h₂ := by
    refine FiniteHistory.ext (by simp [h₁]) ?_
    rw [FiniteHistory.steps_histAppend]
    change List.ofFn (Fin.cons (a, t) g) = h₁.steps ++ List.ofFn g
    rw [List.ofFn_succ]
    simp [h₁]
  have hjoin : h₁.histLast = h₂.head := by simp [h₁, h₂]
  rw [hEq, FiniteHistory.histLast_histAppend_eq h₁ h₂ hjoin, M.pathProb_append σ hjoin,
    M.pathProb_snoc, M.pathProb_singleton, FiniteHistory.histLast_histSingleton]
  split_ifs <;> ring

/-- Inductive escape bound along a peeling rank: if every non-terminal state has positive
transition probability at least `p_min` to a strictly lower-rank state under every enabled action,
then from any state of rank `≤ k` the probability of remaining non-terminal after `k` steps is at
most `1 - p_min ^ k` under every scheduler. -/
theorem sum_pathProb_nonTerminal_le_of_rank (M : EnabledFiniteMDP S A)
    [DecidablePred M.IsMDPTerminal]
    {rank : S → ℕ} {p_min : ℝ} (hp0 : 0 < p_min) (hp1 : p_min ≤ 1)
    (hmin : ∀ (s : S) (a : A) (t : S), 0 < M.trans s a t → p_min ≤ M.trans s a t)
    (hrank : ∀ s : S, ¬ M.IsMDPTerminal s → ∀ a ∈ M.enabled s,
      ∃ t : S, 0 < M.trans s a t ∧ rank t < rank s)
    (k : ℕ) :
    ∀ (σ : MDPScheduler M) (s : S), rank s ≤ k →
      ∑ f : Fin k → A × S,
        (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
          M.pathProb σ ⟨s, List.ofFn f⟩
        else 0) ≤ 1 - p_min ^ k := by
  induction k with
  | zero =>
    intro σ s hle
    have hterm : M.IsMDPTerminal s := by
      by_contra hnt
      obtain ⟨a, ha⟩ := (M.not_isMDPTerminal_iff_nonempty).mp hnt
      obtain ⟨t, _, hlt⟩ := hrank s hnt a ha
      omega
    rw [M.sum_pathProb_nonTerminal_of_isTerminal σ hterm 0]
    simp
  | succ k ih =>
    intro σ s hle
    by_cases hterm : M.IsMDPTerminal s
    · rw [M.sum_pathProb_nonTerminal_of_isTerminal σ hterm (k + 1)]
      have hpow : p_min ^ (k + 1) ≤ 1 := pow_le_one₀ hp0.le hp1
      linarith
    · rw [M.sum_pathProb_nonTerminal_cons_expand σ s k]
      have hstep : ∀ a : A,
          (σ.choose (FiniteHistory.histSingleton s) a).toReal *
            ∑ t : S, M.trans s a t *
              (∑ g : Fin k → A × S,
                if ¬ M.IsMDPTerminal (⟨t, List.ofFn g⟩ : FiniteHistory S A).histLast then
                  M.pathProb (σ.schedResidual ((FiniteHistory.histSingleton s).histSnoc a t)) ⟨t,
                    List.ofFn g⟩
                else 0) ≤
          (σ.choose (FiniteHistory.histSingleton s) a).toReal * (1 - p_min ^ (k + 1)) := by
        intro a
        by_cases hpos : 0 < σ.choose (FiniteHistory.histSingleton s) a
        · have hterm' :
              ¬ M.IsMDPTerminal (FiniteHistory.histSingleton s : FiniteHistory S A).histLast := by
            simpa using hterm
          have ha : a ∈ M.enabled s := by
            simpa using σ.choose_support (FiniteHistory.histSingleton s) hterm' a hpos
          obtain ⟨t₀, ht₀pos, ht₀rank⟩ := hrank s hterm a ha
          have ht₀le : rank t₀ ≤ k := by omega
          have ht₀bound :
              ∑ g : Fin k → A × S,
                (if ¬ M.IsMDPTerminal (⟨t₀, List.ofFn g⟩ : FiniteHistory S A).histLast then
                  M.pathProb (σ.schedResidual ((FiniteHistory.histSingleton s).histSnoc a t₀)) ⟨t₀,
                    List.ofFn g⟩
                else 0) ≤ 1 - p_min ^ k :=
            ih (σ.schedResidual ((FiniteHistory.histSingleton s).histSnoc a t₀)) t₀ ht₀le
          have hinner :
              ∑ t : S, M.trans s a t *
                (∑ g : Fin k → A × S,
                  if ¬ M.IsMDPTerminal (⟨t, List.ofFn g⟩ : FiniteHistory S A).histLast then
                    M.pathProb (σ.schedResidual ((FiniteHistory.histSingleton s).histSnoc a t)) ⟨t,
                      List.ofFn g⟩
                  else 0) ≤ 1 - p_min ^ (k + 1) := by
            classical
            have hsum_le :
                ∑ t : S, M.trans s a t *
                  (∑ g : Fin k → A × S,
                    if ¬ M.IsMDPTerminal (⟨t, List.ofFn g⟩ : FiniteHistory S A).histLast then
                      M.pathProb (σ.schedResidual ((FiniteHistory.histSingleton s).histSnoc a t))
                        ⟨t, List.ofFn g⟩
                    else 0) ≤
                ∑ t : S, M.trans s a t * (if t = t₀ then 1 - p_min ^ k else 1) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (M.trans_nonneg s a t)
              split_ifs with heq
              · subst heq
                exact ht₀bound
              · exact M.sum_pathProb_nonTerminal_le_one _ t k
            have hsum_eval :
                ∑ t : S, M.trans s a t * (if t = t₀ then 1 - p_min ^ k else 1) =
                  (∑ t : S, M.trans s a t) - M.trans s a t₀ * p_min ^ k := by
              have hrewrite :
                  ∑ t : S, M.trans s a t * (if t = t₀ then 1 - p_min ^ k else 1) =
                    ∑ t : S, (M.trans s a t - if t = t₀ then M.trans s a t * p_min ^ k else 0) := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                split_ifs <;> ring
              rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_ite_eq']
              simp
            have hrow : ∑ t : S, M.trans s a t = 1 := (M.mem_enabled_iff).mp ha
            have hmin_t₀ : p_min ≤ M.trans s a t₀ := hmin s a t₀ ht₀pos
            have hpow_nonneg : 0 ≤ p_min ^ k := pow_nonneg hp0.le k
            have hprod : p_min ^ (k + 1) ≤ M.trans s a t₀ * p_min ^ k := by
              rw [pow_succ']
              exact mul_le_mul_of_nonneg_right hmin_t₀ hpow_nonneg
            linarith
          exact mul_le_mul_of_nonneg_left hinner ENNReal.toReal_nonneg
        · have hz : σ.choose (FiniteHistory.histSingleton s) a = 0 :=
            nonpos_iff_eq_zero.mp (not_lt.mp hpos)
          simp [hz]
      calc
        ∑ a : A, (σ.choose (FiniteHistory.histSingleton s) a).toReal *
            ∑ t : S, M.trans s a t *
              (∑ g : Fin k → A × S,
                if ¬ M.IsMDPTerminal (⟨t, List.ofFn g⟩ : FiniteHistory S A).histLast then
                  M.pathProb (σ.schedResidual ((FiniteHistory.histSingleton s).histSnoc a t)) ⟨t,
                    List.ofFn g⟩
                else 0)
          ≤ ∑ a : A, (σ.choose (FiniteHistory.histSingleton s) a).toReal * (1 - p_min ^ (k + 1)) :=
            Finset.sum_le_sum fun a _ ↦ hstep a
        _ = (∑ a : A, (σ.choose (FiniteHistory.histSingleton s) a).toReal) * (1 - p_min ^ (k +
          1)) := by
            rw [Finset.sum_mul]
        _ = 1 - p_min ^ (k + 1) := by
            rw [PMF.sum_toReal_eq_one, one_mul]

/-- Uniform geometric escape bound for EC-free finite MDPs: there exists `q ∈ [0, 1)` such that
for every starting state `s`, every scheduler `σ`, and every `m : ℕ`, the probability of still
being at a non-terminal state after `m * Fintype.card S` steps is at most `q ^ m`. -/
theorem exists_uniform_escape_prob_of_hasNoEndComponents (M : EnabledFiniteMDP S A)
    [DecidablePred M.IsMDPTerminal] (hno : M.HasNoEndComponents) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (s : S) (σ : MDPScheduler M) (m : ℕ),
      ∑ f : Fin (m * Fintype.card S) → A × S,
        (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
          M.pathProb σ ⟨s, List.ofFn f⟩
        else 0) ≤ q ^ m := by
  obtain ⟨rank, hrank_le, _, hrank_dec⟩ := M.exists_rank_of_hasNoEndComponents hno
  obtain ⟨p_min, hp0, hp1, hmin⟩ := M.exists_min_pos_trans
  let N : ℕ := Fintype.card S
  let q : ℝ := 1 - p_min ^ N
  have hpow_pos : 0 < p_min ^ N := pow_pos hp0 N
  have hpow_le : p_min ^ N ≤ 1 := pow_le_one₀ hp0.le hp1
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hblock : ∀ (σ' : MDPScheduler M) (t : S),
      ∑ h : Fin N → A × S,
        (if ¬ M.IsMDPTerminal (⟨t, List.ofFn h⟩ : FiniteHistory S A).histLast then
          M.pathProb σ' ⟨t, List.ofFn h⟩
        else 0) ≤ q :=
    fun σ' t ↦ M.sum_pathProb_nonTerminal_le_of_rank hp0 hp1 hmin hrank_dec N σ' t (hrank_le t)
  refine ⟨q, hq0, hq1, fun s σ m ↦ ?_⟩
  induction m with
  | zero =>
    simpa using M.sum_pathProb_nonTerminal_le_one σ s 0
  | succ m ih =>
    have hmul : (m + 1) * N = m * N + N := Nat.succ_mul m N
    rw [hmul]
    have hstep := M.sum_pathProb_nonTerminal_add_le hblock σ s (m * N)
    calc
      ∑ f : Fin (m * N + N) → A × S,
        (if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
          M.pathProb σ ⟨s, List.ofFn f⟩
        else 0)
        ≤ (∑ g : Fin (m * N) → A × S,
            if ¬ M.IsMDPTerminal (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast then
              M.pathProb σ ⟨s, List.ofFn g⟩
            else 0) * q := hstep
      _ ≤ q ^ m * q := mul_le_mul_of_nonneg_right ih hq0
      _ = q ^ (m + 1) := by rw [pow_succ]

/-- In an EC-free finite MDP, the series of horizon-`n` non-terminal survival probabilities is
summable and uniformly bounded across all schedulers and starting states. -/
theorem exists_uniform_summable_nonTerminal_of_hasNoEndComponents (M : EnabledFiniteMDP S A)
    [DecidablePred M.IsMDPTerminal] (hno : M.HasNoEndComponents) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : MDPScheduler M) (s : S),
      Summable (fun n : ℕ ↦ ∑ f : Fin n → A × S,
        if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
          M.pathProb σ ⟨s, List.ofFn f⟩
        else 0) ∧
      (∑' n : ℕ, ∑ f : Fin n → A × S,
        if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
          M.pathProb σ ⟨s, List.ofFn f⟩
        else 0) ≤ C := by
  obtain ⟨q, hq0, hq1, hqbound⟩ := M.exists_uniform_escape_prob_of_hasNoEndComponents hno
  let N : ℕ := Fintype.card S
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨M.init⟩
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  let C : ℝ := (N : ℝ) / (1 - q)
  have hC0 : 0 ≤ C := div_nonneg (Nat.cast_nonneg N) h1mq.le
  refine ⟨C, hC0, fun σ s ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ ∑ f : Fin n → A × S,
    if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
      M.pathProb σ ⟨s, List.ofFn f⟩
    else 0
  have hu0 : ∀ n : ℕ, 0 ≤ u n := fun n ↦ M.sum_pathProb_nonTerminal_nonneg σ s n
  have hpartial : ∀ K : ℕ, ∑ n ∈ Finset.range K, u n ≤ C := by
    intro K
    have hK_le : K ≤ K * N := Nat.le_mul_of_pos_right K hNpos
    have hrange_le : ∑ n ∈ Finset.range K, u n ≤ ∑ n ∈ Finset.range (K * N), u n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK_le) (fun n _ _ ↦ hu0 n)
    have hblock_sum :
        ∑ n ∈ Finset.range (K * N), u n =
          ∑ m ∈ Finset.range K, ∑ r ∈ Finset.range N, u (m * N + r) := by
      clear hrange_le hK_le
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    have hblock_le :
        ∑ m ∈ Finset.range K, ∑ r ∈ Finset.range N, u (m * N + r) ≤
          ∑ m ∈ Finset.range K, (N : ℝ) * q ^ m := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      calc
        ∑ r ∈ Finset.range N, u (m * N + r)
          ≤ ∑ _r ∈ Finset.range N, q ^ m := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            exact (M.sum_pathProb_nonTerminal_antitone σ s (Nat.le_add_right (m * N) r)).trans
              (hqbound s σ m)
        _ = (N : ℝ) * q ^ m := by simp
    have hgeom : ∑ m ∈ Finset.range K, q ^ m ≤ 1 / (1 - q) := by
      rw [geom_sum_eq (ne_of_lt hq1)]
      have hnum : 1 - q ^ K ≤ 1 := by
        have := pow_nonneg hq0 K
        linarith
      have heq : (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) := by
        have hne : q - 1 ≠ 0 := by linarith
        have hne' : 1 - q ≠ 0 := by linarith
        field_simp
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right hnum h1mq.le
    calc
      ∑ n ∈ Finset.range K, u n
        ≤ ∑ n ∈ Finset.range (K * N), u n := hrange_le
      _ = ∑ m ∈ Finset.range K, ∑ r ∈ Finset.range N, u (m * N + r) := hblock_sum
      _ ≤ ∑ m ∈ Finset.range K, (N : ℝ) * q ^ m := hblock_le
      _ = (N : ℝ) * ∑ m ∈ Finset.range K, q ^ m := by rw [Finset.mul_sum]
      _ ≤ (N : ℝ) * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg N)
      _ = C := by dsimp only [C]; ring
  have hsum : Summable u := summable_of_sum_range_le hu0 hpartial
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

end ECStructure

end EnabledFiniteMDP

/-! ### Non-degenerate witnesses -/

section Witnesses

noncomputable section

/-- A concrete 3-state, 2-action EC-free finite MDP with branching state `0`, deterministic
transition `1 → 2`, and terminal state `2`. -/
@[expose] def exampleECFreeFiniteMDP : EnabledFiniteMDP (Fin 3) (Fin 2) where
  init := 0
  trans s a t := match s, a, t with
    | 0, 0, 1 => (1 : ℝ) / 2
    | 0, 0, 2 => (1 : ℝ) / 2
    | 0, 1, 0 => (1 : ℝ) / 2
    | 0, 1, 1 => (1 : ℝ) / 2
    | 1, 0, 2 => 1
    | _, _, _ => 0
  trans_nonneg s a t := by
    fin_cases s <;> fin_cases a <;> fin_cases t <;> norm_num
  trans_sum_zero_or_one s a := by
    fin_cases s <;> fin_cases a <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Definitional evaluation of `exampleECFreeFiniteMDP.trans` on concrete state-action triples. -/
theorem exampleECFreeFiniteMDP_trans_eq :
    exampleECFreeFiniteMDP.trans 0 0 1 = (1 : ℝ) / 2 ∧
      exampleECFreeFiniteMDP.trans 0 0 2 = (1 : ℝ) / 2 ∧
      exampleECFreeFiniteMDP.trans 0 1 0 = (1 : ℝ) / 2 ∧
      exampleECFreeFiniteMDP.trans 0 1 1 = (1 : ℝ) / 2 ∧
      exampleECFreeFiniteMDP.trans 1 0 2 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- State `2` is terminal in `exampleECFreeFiniteMDP`. -/
theorem exampleECFreeFiniteMDP_isTerminal_two : exampleECFreeFiniteMDP.IsMDPTerminal 2 := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff]
  ext a
  simp only [EnabledFiniteMDP.mem_enabled_iff, Set.mem_empty_iff_false, iff_false]
  fin_cases a <;> simp [exampleECFreeFiniteMDP]

/-- `exampleECFreeFiniteMDP` is not a Markov chain because state `0` has two enabled actions. -/
theorem exampleECFreeFiniteMDP_not_isMDPMarkovChain :
    ¬ exampleECFreeFiniteMDP.IsMDPMarkovChain := by
  intro hmc
  have h0 : (0 : Fin 2) ∈ exampleECFreeFiniteMDP.enabled 0 := by
    rw [EnabledFiniteMDP.mem_enabled_iff]
    simp [exampleECFreeFiniteMDP, Fin.sum_univ_three]
    norm_num
  have h1 : (1 : Fin 2) ∈ exampleECFreeFiniteMDP.enabled 0 := by
    rw [EnabledFiniteMDP.mem_enabled_iff]
    simp [exampleECFreeFiniteMDP, Fin.sum_univ_three]
    norm_num
  rw [EnabledFiniteMDP.isMarkovChain_iff] at hmc
  have hEq : (0 : Fin 2) = 1 := hmc 0 h0 h1
  exact absurd hEq (by decide)

/-- `exampleECFreeFiniteMDP` has no end components. -/
theorem exampleECFreeFiniteMDP_hasNoEndComponents :
    exampleECFreeFiniteMDP.HasNoEndComponents := by
  intro E hE
  have hnot2 : (2 : Fin 3) ∉ Prod.fst '' E := fun h2 ↦
    hE.ec_not_isMDPTerminal h2 exampleECFreeFiniteMDP_isTerminal_two
  have hnot1 : (1 : Fin 3) ∉ Prod.fst '' E := by
    rintro ⟨⟨s, a⟩, hmem, rfl⟩
    have ha : a ∈ exampleECFreeFiniteMDP.enabled 1 := hE.enabled_of_mem hmem
    have ha0 : a = 0 := by
      fin_cases a
      · rfl
      · exfalso
        rw [EnabledFiniteMDP.mem_enabled_iff] at ha
        simp [exampleECFreeFiniteMDP] at ha
    subst ha0
    have h2 : (2 : Fin 3) ∈ Prod.fst '' E :=
      hE.ec_closed hmem (by norm_num [exampleECFreeFiniteMDP])
    exact hnot2 h2
  obtain ⟨⟨s, a⟩, hmem⟩ := hE.ec_nonempty
  have hs0 : s = 0 := by
    fin_cases s
    · rfl
    · exact absurd ⟨(1, a), hmem, rfl⟩ hnot1
    · exact absurd ⟨(2, a), hmem, rfl⟩ hnot2
  subst hs0
  fin_cases a
  · have h1 : (1 : Fin 3) ∈ Prod.fst '' E :=
      hE.ec_closed hmem (by norm_num [exampleECFreeFiniteMDP])
    exact hnot1 h1
  · have h1 : (1 : Fin 3) ∈ Prod.fst '' E :=
      hE.ec_closed hmem (by norm_num [exampleECFreeFiniteMDP])
    exact hnot1 h1

/-- A concrete 3-state, 2-action finite MDP with a 2-state maximal end component on `{0, 1}`
(action `0` cycles `0 ↔ 1`), an exit action `1` at state `0` reaching terminal state `2` with
probability `1/2`, and terminal state `2`. -/
@[expose] def exampleMECFiniteMDP : EnabledFiniteMDP (Fin 3) (Fin 2) where
  init := 0
  trans s a t := match s, a, t with
    | 0, 0, 1 => 1
    | 0, 1, 0 => (1 : ℝ) / 2
    | 0, 1, 2 => (1 : ℝ) / 2
    | 1, 0, 0 => 1
    | _, _, _ => 0
  trans_nonneg s a t := by
    fin_cases s <;> fin_cases a <;> fin_cases t <;> norm_num
  trans_sum_zero_or_one s a := by
    fin_cases s <;> fin_cases a <;> simp [Fin.sum_univ_three]; norm_num

/-- Explicit transition probabilities of `exampleMECFiniteMDP`. -/
theorem exampleMECFiniteMDP_trans_eq :
    exampleMECFiniteMDP.trans 0 0 1 = 1 ∧
      exampleMECFiniteMDP.trans 0 1 0 = (1 : ℝ) / 2 ∧
      exampleMECFiniteMDP.trans 0 1 2 = (1 : ℝ) / 2 ∧
      exampleMECFiniteMDP.trans 1 0 0 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- State `2` is terminal in `exampleMECFiniteMDP`. -/
theorem exampleMECFiniteMDP_isTerminal_two : exampleMECFiniteMDP.IsMDPTerminal 2 := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff]
  ext a
  simp only [EnabledFiniteMDP.mem_enabled_iff, Set.mem_empty_iff_false, iff_false]
  fin_cases a <;> simp [exampleMECFiniteMDP]

/-- `exampleMECFiniteMDP` is not a Markov chain because state `0` has two enabled actions. -/
theorem exampleMECFiniteMDP_not_isMDPMarkovChain : ¬ exampleMECFiniteMDP.IsMDPMarkovChain := by
  intro hmc
  have h0 : (0 : Fin 2) ∈ exampleMECFiniteMDP.enabled 0 := by
    rw [EnabledFiniteMDP.mem_enabled_iff]
    simp [exampleMECFiniteMDP, Fin.sum_univ_three]
  have h1 : (1 : Fin 2) ∈ exampleMECFiniteMDP.enabled 0 := by
    rw [EnabledFiniteMDP.mem_enabled_iff]
    simp [exampleMECFiniteMDP, Fin.sum_univ_three]
    norm_num
  rw [EnabledFiniteMDP.isMarkovChain_iff] at hmc
  have hEq : (0 : Fin 2) = 1 := hmc 0 h0 h1
  exact absurd hEq (by decide)

/-- The 2-state set `{((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2))}` is a maximal end
component of `exampleMECFiniteMDP`. -/
theorem exampleMECFiniteMDP_isMEC :
    exampleMECFiniteMDP.IsMEC {((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2))} := by
  let E₀ : Set (Fin 3 × Fin 2) := {((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2))}
  have hstates : Prod.fst '' E₀ = {(0 : Fin 3), (1 : Fin 3)} := by
    ext s
    simp [E₀]
  have h01 : exampleMECFiniteMDP.ECStepRel E₀ 0 1 :=
    ⟨0, Set.mem_insert _ _, by norm_num [exampleMECFiniteMDP]⟩
  have h10 : exampleMECFiniteMDP.ECStepRel E₀ 1 0 :=
    ⟨0, Set.mem_insert_of_mem _ (Set.mem_singleton _),
      by norm_num [exampleMECFiniteMDP]⟩
  have hEC : exampleMECFiniteMDP.IsEndComponent E₀ := by
    refine ⟨⟨(0, 0), Set.mem_insert _ _⟩, ?_, ?_, ?_⟩
    · rintro p (rfl | rfl)
      · rw [EnabledFiniteMDP.mem_enabled_iff]
        simp [exampleMECFiniteMDP, Fin.sum_univ_three]
      · rw [EnabledFiniteMDP.mem_enabled_iff]
        simp [exampleMECFiniteMDP, Fin.sum_univ_three]
    · rintro p (rfl | rfl) t ht
      · rw [hstates]
        fin_cases t
        · simp [exampleMECFiniteMDP] at ht
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        · simp [exampleMECFiniteMDP] at ht
      · rw [hstates]
        fin_cases t
        · exact Set.mem_insert _ _
        · simp [exampleMECFiniteMDP] at ht
        · simp [exampleMECFiniteMDP] at ht
    · intro s hs t ht
      rw [hstates] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h01
      · exact Relation.ReflTransGen.single h10
      · exact Relation.ReflTransGen.refl
  refine ⟨hEC, fun E' hE' hsub ↦ ?_⟩
  refine Set.Subset.antisymm ?_ hsub
  rintro ⟨s, a⟩ hmem
  have hnot2 : (2 : Fin 3) ∉ Prod.fst '' E' := fun h2 ↦
    hE'.ec_not_isMDPTerminal h2 exampleMECFiniteMDP_isTerminal_two
  fin_cases s
  · fin_cases a
    · exact Set.mem_insert _ _
    · exfalso
      have h2 : (2 : Fin 3) ∈ Prod.fst '' E' :=
        hE'.ec_closed hmem (by norm_num [exampleMECFiniteMDP])
      exact hnot2 h2
  · fin_cases a
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · exfalso
      have ha : (1 : Fin 2) ∈ exampleMECFiniteMDP.enabled 1 := hE'.enabled_of_mem hmem
      rw [EnabledFiniteMDP.mem_enabled_iff] at ha
      simp [exampleMECFiniteMDP] at ha
  · exact absurd ⟨(2, a), hmem, rfl⟩ hnot2

/-- `exampleMECFiniteMDP` admits a maximal end component. -/
theorem exists_isMEC_exampleMECFiniteMDP : ∃ E, exampleMECFiniteMDP.IsMEC E :=
  ⟨{((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2))}, exampleMECFiniteMDP_isMEC⟩

end

end Witnesses

end ProbabilityTheory
