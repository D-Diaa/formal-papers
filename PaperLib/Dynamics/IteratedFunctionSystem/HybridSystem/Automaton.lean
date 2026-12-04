/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Semigroup.Defs

/-!
# Hybrid Automata, Inductive Invariants, and Simulation Morphisms

This module formalizes the operational transition semantics, inductive hybrid invariants, forward
simulation and bisimulation morphisms, and safety verification theory for hybrid automata in the
sense of Alur, Courcoubetis, Halbwachs, and Henzinger and of Lynch, Segala, and Vaandrager, proved
unconditionally under standard Lean axioms:

1. **Hybrid automata and semigroup mode flows**: bundled hybrid automata
   (`PaperLib.Dynamics.HybridAutomaton`) over arbitrary discrete mode types `Q`, action alphabets
   `Λ`, and continuous state spaces `X`, together with deterministic-reset
   (`PaperLib.Dynamics.HybridAutomaton.ofDetReset`) and continuous-flow
   (`PaperLib.Dynamics.HybridAutomaton.ofFlows`) specializations and continuous dynamical semigroup
   mode flows (`PaperLib.Dynamics.HybridAutomaton.HasSemigroupFlows`).
2. **Operational semantics, reachability, and safety**: mode-invariant continuous flow steps
   (`PaperLib.Dynamics.HybridAutomaton.FlowStep`), action-labeled guarded discrete jump steps
   (`PaperLib.Dynamics.HybridAutomaton.JumpStep`), single-step hybrid transitions
   (`PaperLib.Dynamics.HybridAutomaton.Step`), reflexive-transitive reachability
   (`PaperLib.Dynamics.HybridAutomaton.ReachableFrom`,
   `PaperLib.Dynamics.HybridAutomaton.reachableSet`), safety specifications
   (`PaperLib.Dynamics.HybridAutomaton.IsSafeFor`), semigroup closure of flow steps, and global
   preservation of mode invariants along reachable states.
3. **Inductive hybrid invariants**: inductive invariants
   (`PaperLib.Dynamics.HybridAutomaton.IsInductiveInvariant`), arbitrary and binary intersection
   closure, least fixed-point minimality of the reachable state set, and the exact soundness and
   completeness characterization of safety via inductive invariants
   (`PaperLib.Dynamics.HybridAutomaton.isSafeFor_iff_exists_isInductiveInvariant`).
4. **Simulations and bisimulations**: relational forward simulations
   (`PaperLib.Dynamics.HybridAutomaton.IsForwardSimulation`) and hybrid bisimulations
   (`PaperLib.Dynamics.HybridAutomaton.IsBisimulation`) allowing nonnegative time reparameterization
   on continuous flow steps, identity and relational composition closure, reachability simulation,
   unidirectional safety transfer
   (`PaperLib.Dynamics.HybridAutomaton.IsForwardSimulation.isSafeFor_of_isSafeFor`), and mutual
   safety equivalence (`PaperLib.Dynamics.HybridAutomaton.IsBisimulation.isSafeFor_iff`).
5. **Two-mode hysteresis thermostat**: the canonical two-mode (`Bool`) hysteresis thermostat
   (`PaperLib.Dynamics.thermostatAutomaton`) over `ℝ`, verifying continuous semigroup mode flows,
   temperature-band inductive invariance and safety, unreachability of out-of-band states, and
   non-vacuity and separation results.

## Main definitions

- `PaperLib.Dynamics.HybridAutomaton`: hybrid automaton over `(Q, Λ, X)` with initial set, mode
  invariants, mode flows, guards, and set-valued reset maps.
- `PaperLib.Dynamics.HybridAutomaton.ofDetReset`, `PaperLib.Dynamics.HybridAutomaton.ofFlows`:
  deterministic-reset and continuous-flow constructors.
- `PaperLib.Dynamics.HybridAutomaton.HasSemigroupFlows`: continuous dynamical semigroup condition
  on mode flows.
- `PaperLib.Dynamics.HybridAutomaton.FlowStep`, `PaperLib.Dynamics.HybridAutomaton.JumpStep`,
  `PaperLib.Dynamics.HybridAutomaton.Step`, `PaperLib.Dynamics.HybridAutomaton.ReachableFrom`,
  `PaperLib.Dynamics.HybridAutomaton.reachableSet`, `PaperLib.Dynamics.HybridAutomaton.IsSafeFor`:
  operational continuous and discrete transitions, reachability, and safety.
- `PaperLib.Dynamics.HybridAutomaton.IsInductiveInvariant`: inductive hybrid invariant predicate.
- `PaperLib.Dynamics.HybridAutomaton.IsForwardSimulation`,
  `PaperLib.Dynamics.HybridAutomaton.IsBisimulation`: relational forward simulations and hybrid
  bisimulations.
- `PaperLib.Dynamics.thermostatAutomaton`: canonical two-mode hysteresis thermostat over `ℝ`.

## Main results

- `PaperLib.Dynamics.HybridAutomaton.FlowStep.refl_of_mem_invSet`,
  `PaperLib.Dynamics.HybridAutomaton.FlowStep.trans`,
  `PaperLib.Dynamics.HybridAutomaton.mem_invSet_of_mem_reachableSet`: semigroup closure of flow
  steps and preservation of mode invariants on reachable states.
- `PaperLib.Dynamics.HybridAutomaton.isInductiveInvariant_sInter`,
  `PaperLib.Dynamics.HybridAutomaton.isInductiveInvariant_reachableSet`,
  `PaperLib.Dynamics.HybridAutomaton.IsInductiveInvariant.reachableSet_subset`,
  `PaperLib.Dynamics.HybridAutomaton.isSafeFor_iff_exists_isInductiveInvariant`: intersection
  closure, least fixed-point minimality, and soundness and completeness of inductive invariants.
- `PaperLib.Dynamics.HybridAutomaton.IsForwardSimulation.comp`,
  `PaperLib.Dynamics.HybridAutomaton.IsForwardSimulation.exists_mem_reachableSet`,
  `PaperLib.Dynamics.HybridAutomaton.IsForwardSimulation.isSafeFor_of_isSafeFor`,
  `PaperLib.Dynamics.HybridAutomaton.IsBisimulation.comp`,
  `PaperLib.Dynamics.HybridAutomaton.IsBisimulation.isSafeFor_iff`: compositionality, reachability
  preservation, and safety transfer along simulations and bisimulations.
- `PaperLib.Dynamics.hasSemigroupFlows_thermostatAutomaton`,
  `PaperLib.Dynamics.isInductiveInvariant_thermostatAutomaton`,
  `PaperLib.Dynamics.isSafeFor_thermostatAutomaton`: continuous semigroup flows, inductive
  invariance, and verified temperature-band safety of the hysteresis thermostat.

## References

- R. Goebel, R. G. Sanfelice, and A. R. Teel, *Hybrid Dynamical Systems: Modeling, Stability, and
  Robustness*, Princeton University Press, 2012, doi:10.1515/9781400842636.
- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences, Springer, 1983, ISBN 0-387-90819-6,
  doi:10.1007/978-1-4612-1140-2.
- K. H. Johansson, J. Lygeros, S. Sastry, and M. Egerstedt, *Simulation of Zeno hybrid automata*,
  Proceedings of the 38th IEEE Conference on Decision and Control (1999),
  doi:10.1109/cdc.1999.827900.
- A. D. Ames and S. Sastry, *Characterization of Zeno behavior in hybrid systems using homological
  methods*, Proceedings of the 2005 American Control Conference (2005),
  doi:10.1109/acc.2005.1470118.
- R. Alur, C. Courcoubetis, N. Halbwachs, T. A. Henzinger, P.-H. Ho, X. Nicollin, A. Olivero,
  J. Sifakis, and S. Yovine, *The algorithmic analysis of hybrid systems*, Theoretical Computer
  Science 138 (1995), no. 1, 3–34.
- N. Lynch, R. Segala, and F. Vaandrager, *Hybrid I/O automata*, Information and Computation 185
  (2003), no. 1, 105–157.

## Tags

hybrid automaton, inductive invariant, forward simulation, bisimulation, safety verification,
thermostat
-/

public section

namespace PaperLib.Dynamics

/-! ### Hybrid automata and continuous semigroup mode flows -/

section

/-- A hybrid automaton over discrete mode type `Q`, action alphabet `Λ`, and continuous state
space `X`, consisting of an initial hybrid state set `initSet : Set (Q × X)`, mode invariants
`invSet : Q → Set X`, mode flow maps `flowMap : Q → ℝ → X → X`, transition guard sets
`guardSet : Q → Λ → Q → Set X`, and set-valued transition reset maps
`resetMap : Q → Λ → Q → X → Set X`. -/
@[ext]
structure HybridAutomaton (Q Λ X : Type*) where
  /-- Set of initial hybrid states `(q, x) ∈ Q × X`. -/
  initSet : Set (Q × X)
  /-- Continuous state invariant region `I(q) ⊆ X` assigned to each discrete mode `q : Q`. -/
  invSet : Q → Set X
  /-- Continuous time-evolution map `Φ_q : ℝ → X → X` in each discrete mode `q : Q`. -/
  flowMap : Q → ℝ → X → X
  /-- Guard region `G(q, a, q') ⊆ X` enabling an `a`-labeled jump from mode `q` to mode `q'`. -/
  guardSet : Q → Λ → Q → Set X
  /-- Set-valued reset map `R(q, a, q') : X → Set X` updating the continuous state across an
  `a`-labeled jump from `q` to `q'`. -/
  resetMap : Q → Λ → Q → X → Set X

@[simp] lemma HybridAutomaton.mk_initSet {Q Λ X : Type*}
    (initSet : Set (Q × X)) (invSet : Q → Set X) (flowMap : Q → ℝ → X → X)
    (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X) :
    (HybridAutomaton.mk initSet invSet flowMap guardSet resetMap).initSet = initSet := rfl

@[simp] lemma HybridAutomaton.mk_invSet {Q Λ X : Type*}
    (initSet : Set (Q × X)) (invSet : Q → Set X) (flowMap : Q → ℝ → X → X)
    (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X) (q : Q) :
    (HybridAutomaton.mk initSet invSet flowMap guardSet resetMap).invSet q = invSet q := rfl

@[simp] lemma HybridAutomaton.mk_flowMap {Q Λ X : Type*}
    (initSet : Set (Q × X)) (invSet : Q → Set X) (flowMap : Q → ℝ → X → X)
    (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X) (q : Q) (t : ℝ) (x : X) :
    (HybridAutomaton.mk initSet invSet flowMap guardSet resetMap).flowMap q t x = flowMap q t x :=
  rfl

@[simp] lemma HybridAutomaton.mk_guardSet {Q Λ X : Type*}
    (initSet : Set (Q × X)) (invSet : Q → Set X) (flowMap : Q → ℝ → X → X)
    (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X) (q : Q) (a : Λ) (q' : Q) :
    (HybridAutomaton.mk initSet invSet flowMap guardSet resetMap).guardSet q a q' =
      guardSet q a q' := rfl

@[simp] lemma HybridAutomaton.mk_resetMap {Q Λ X : Type*}
    (initSet : Set (Q × X)) (invSet : Q → Set X) (flowMap : Q → ℝ → X → X)
    (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X)
    (q : Q) (a : Λ) (q' : Q) (x : X) :
    (HybridAutomaton.mk initSet invSet flowMap guardSet resetMap).resetMap q a q' x =
      resetMap q a q' x := rfl

end

namespace HybridAutomaton

section

variable {Q Λ X : Type*}

/-- Constructs a `HybridAutomaton Q Λ X` from a single-valued deterministic reset map
`reset : Q → Λ → Q → X → X` by setting `resetMap q a q' x = {reset q a q' x}`. -/
@[expose]
def ofDetReset (initSet : Set (Q × X)) (invSet : Q → Set X) (flowMap : Q → ℝ → X → X)
    (guardSet : Q → Λ → Q → Set X) (reset : Q → Λ → Q → X → X) : HybridAutomaton Q Λ X :=
  ⟨initSet, invSet, flowMap, guardSet, fun q a q' x ↦ {reset q a q' x}⟩

/-- Unfolding equation for `ofDetReset`. -/
lemma ofDetReset_def (initSet : Set (Q × X)) (invSet : Q → Set X) (flowMap : Q → ℝ → X → X)
    (guardSet : Q → Λ → Q → Set X) (reset : Q → Λ → Q → X → X) :
    ofDetReset initSet invSet flowMap guardSet reset =
      HybridAutomaton.mk initSet invSet flowMap guardSet (fun q a q' x ↦ {reset q a q' x}) := rfl

@[simp, grind =] lemma ofDetReset_initSet (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flowMap : Q → ℝ → X → X) (guardSet : Q → Λ → Q → Set X) (reset : Q → Λ → Q → X → X) :
    (ofDetReset initSet invSet flowMap guardSet reset).initSet = initSet := rfl

@[simp, grind =] lemma ofDetReset_invSet (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flowMap : Q → ℝ → X → X) (guardSet : Q → Λ → Q → Set X) (reset : Q → Λ → Q → X → X) (q : Q) :
    (ofDetReset initSet invSet flowMap guardSet reset).invSet q = invSet q := rfl

@[simp, grind =] lemma ofDetReset_flowMap (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flowMap : Q → ℝ → X → X) (guardSet : Q → Λ → Q → Set X) (reset : Q → Λ → Q → X → X)
    (q : Q) (t : ℝ) (x : X) :
    (ofDetReset initSet invSet flowMap guardSet reset).flowMap q t x = flowMap q t x := rfl

@[simp, grind =] lemma ofDetReset_guardSet (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flowMap : Q → ℝ → X → X) (guardSet : Q → Λ → Q → Set X) (reset : Q → Λ → Q → X → X)
    (q : Q) (a : Λ) (q' : Q) :
    (ofDetReset initSet invSet flowMap guardSet reset).guardSet q a q' = guardSet q a q' := rfl

@[simp, grind =] lemma ofDetReset_resetMap (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flowMap : Q → ℝ → X → X) (guardSet : Q → Λ → Q → Set X) (reset : Q → Λ → Q → X → X)
    (q : Q) (a : Λ) (q' : Q) (x : X) :
    (ofDetReset initSet invSet flowMap guardSet reset).resetMap q a q' x = {reset q a q' x} := rfl

end

section

variable {Q Λ X : Type*} [TopologicalSpace X]

/-- Constructs a `HybridAutomaton Q Λ X` on a topological state space `X` from an indexed family of
bundled continuous flows `flows : Q → Flow ℝ X`. -/
@[expose]
def ofFlows (initSet : Set (Q × X)) (invSet : Q → Set X) (flows : Q → Flow ℝ X)
    (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X) : HybridAutomaton Q Λ X :=
  ⟨initSet, invSet, fun q t x ↦ flows q t x, guardSet, resetMap⟩

/-- Unfolding equation for `ofFlows`. -/
lemma ofFlows_def (initSet : Set (Q × X)) (invSet : Q → Set X) (flows : Q → Flow ℝ X)
    (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X) :
    ofFlows initSet invSet flows guardSet resetMap =
      HybridAutomaton.mk initSet invSet (fun q t x ↦ flows q t x) guardSet resetMap := rfl

@[simp, grind =] lemma ofFlows_initSet (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flows : Q → Flow ℝ X) (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X) :
    (ofFlows initSet invSet flows guardSet resetMap).initSet = initSet := rfl

@[simp, grind =] lemma ofFlows_invSet (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flows : Q → Flow ℝ X) (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X)
    (q : Q) :
    (ofFlows initSet invSet flows guardSet resetMap).invSet q = invSet q := rfl

@[simp, grind =] lemma ofFlows_flowMap (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flows : Q → Flow ℝ X) (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X)
    (q : Q) (t : ℝ) (x : X) :
    (ofFlows initSet invSet flows guardSet resetMap).flowMap q t x = flows q t x := rfl

@[simp, grind =] lemma ofFlows_guardSet (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flows : Q → Flow ℝ X) (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X)
    (q : Q) (a : Λ) (q' : Q) :
    (ofFlows initSet invSet flows guardSet resetMap).guardSet q a q' = guardSet q a q' := rfl

@[simp, grind =] lemma ofFlows_resetMap (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flows : Q → Flow ℝ X) (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X)
    (q : Q) (a : Λ) (q' : Q) (x : X) :
    (ofFlows initSet invSet flows guardSet resetMap).resetMap q a q' x = resetMap q a q' x := rfl

/-- A hybrid automaton `A` on a topological state space `X` has continuous semigroup mode flows
if `A.flowMap q` is a continuous dynamical semigroup
(`PaperLib.Dynamics.Semigroup.IsContinuousSemigroup`) for every discrete mode `q : Q`. -/
@[expose]
def HasSemigroupFlows (A : HybridAutomaton Q Λ X) : Prop :=
  ∀ q : Q, PaperLib.Dynamics.Semigroup.IsContinuousSemigroup (A.flowMap q)

/-- Definitional equality for `HasSemigroupFlows`. -/
lemma hasSemigroupFlows_def (A : HybridAutomaton Q Λ X) :
    A.HasSemigroupFlows =
      ∀ q : Q, PaperLib.Dynamics.Semigroup.IsContinuousSemigroup (A.flowMap q) := rfl

/-- Characterization of `HasSemigroupFlows`. -/
lemma hasSemigroupFlows_iff {A : HybridAutomaton Q Λ X} :
    A.HasSemigroupFlows ↔
      ∀ q : Q, PaperLib.Dynamics.Semigroup.IsContinuousSemigroup (A.flowMap q) := Iff.rfl

/-- Every hybrid automaton constructed via `ofFlows` from bundled continuous `ℝ`-flows has
continuous semigroup mode flows. -/
theorem hasSemigroupFlows_ofFlows (initSet : Set (Q × X)) (invSet : Q → Set X)
    (flows : Q → Flow ℝ X) (guardSet : Q → Λ → Q → Set X) (resetMap : Q → Λ → Q → X → Set X) :
    (ofFlows initSet invSet flows guardSet resetMap).HasSemigroupFlows :=
  fun q ↦ PaperLib.Dynamics.Semigroup.Flow.isContinuousSemigroup (flows q)

end

/-! ### Operational transitions, reachability, and safety -/

section

variable {Q Λ X : Type*}

/-- Mode-invariant continuous flow step `(q, x) →[t] (q, y)` of duration `t : ℝ` in mode `q : Q`:
`0 ≤ t`, `y = A.flowMap q t x`, and `A.flowMap q s x ∈ A.invSet q` for all `s ∈ Set.Icc 0 t`.
-/
@[expose]
def FlowStep (A : HybridAutomaton Q Λ X) (q : Q) (t : ℝ) (x y : X) : Prop :=
  0 ≤ t ∧ y = A.flowMap q t x ∧ ∀ s ∈ Set.Icc 0 t, A.flowMap q s x ∈ A.invSet q

/-- Definitional equality for `FlowStep`. -/
lemma flowStep_def (A : HybridAutomaton Q Λ X) (q : Q) (t : ℝ) (x y : X) :
    A.FlowStep q t x y =
      (0 ≤ t ∧ y = A.flowMap q t x ∧ ∀ s ∈ Set.Icc 0 t, A.flowMap q s x ∈ A.invSet q) := rfl

/-- Characterization of `FlowStep`. -/
lemma flowStep_iff {A : HybridAutomaton Q Λ X} {q : Q} {t : ℝ} {x y : X} :
    A.FlowStep q t x y ↔
      0 ≤ t ∧ y = A.flowMap q t x ∧ ∀ s ∈ Set.Icc 0 t, A.flowMap q s x ∈ A.invSet q := Iff.rfl

/-- Every continuous flow step has nonnegative duration `0 ≤ t`. -/
lemma FlowStep.nonneg {A : HybridAutomaton Q Λ X} {q : Q} {t : ℝ} {x y : X}
    (h : A.FlowStep q t x y) : 0 ≤ t := h.1

/-- The target continuous state of a flow step equals `A.flowMap q t x`. -/
lemma FlowStep.eq_flowMap {A : HybridAutomaton Q Λ X} {q : Q} {t : ℝ} {x y : X}
    (h : A.FlowStep q t x y) : y = A.flowMap q t x := h.2.1

/-- Along a continuous flow step, `A.flowMap q 0 x` belongs to `A.invSet q`. -/
lemma FlowStep.flowMap_zero_mem_invSet {A : HybridAutomaton Q Λ X} {q : Q} {t : ℝ} {x y : X}
    (h : A.FlowStep q t x y) : A.flowMap q 0 x ∈ A.invSet q := h.2.2 0 ⟨le_rfl, h.1⟩

/-- If `A.flowMap q 0 x = x`, then the starting continuous state `x` of any flow step in mode `q`
belongs to `A.invSet q`. -/
lemma FlowStep.mem_invSet_left_of_map_zero {A : HybridAutomaton Q Λ X} {q : Q} {t : ℝ} {x y : X}
    (h : A.FlowStep q t x y) (h0 : A.flowMap q 0 x = x) : x ∈ A.invSet q :=
  h0 ▸ h.flowMap_zero_mem_invSet

/-- The target continuous state `y` of any continuous flow step in mode `q` belongs to the mode
invariant `A.invSet q`. -/
lemma FlowStep.mem_invSet_right {A : HybridAutomaton Q Λ X} {q : Q} {t : ℝ} {x y : X}
    (h : A.FlowStep q t x y) : y ∈ A.invSet q := h.2.1 ▸ h.2.2 t ⟨h.1, le_rfl⟩

/-- Algebraic zero-duration reflexivity of `FlowStep`: if `A.flowMap q 0 x = x` and
`x ∈ A.invSet q`, then `A.FlowStep q 0 x x`. -/
theorem flowStep_refl_of_mem_invSet {A : HybridAutomaton Q Λ X} {q : Q} {x : X}
    (h0 : A.flowMap q 0 x = x) (hx : x ∈ A.invSet q) : A.FlowStep q 0 x x := by
  refine ⟨le_rfl, h0.symm, fun s hs ↦ ?_⟩
  have hs0 : s = 0 := le_antisymm hs.2 hs.1
  simpa only [hs0, h0] using hx

/-- Algebraic semigroup concatenation of `FlowStep`: if `A.flowMap q` satisfies the nonnegative
semigroup law `Φ_q(t + s, w) = Φ_q(t, Φ_q(s, w))` for `t, s ≥ 0`, then consecutive flow steps of
durations `t₁` and `t₂` compose to a flow step of duration `t₁ + t₂`. -/
theorem FlowStep.trans_of_semigroup {A : HybridAutomaton Q Λ X} {q : Q} {t₁ t₂ : ℝ} {x y z : X}
    (hadd : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ w : X,
      A.flowMap q (t + s) w = A.flowMap q t (A.flowMap q s w))
    (h₁ : A.FlowStep q t₁ x y) (h₂ : A.FlowStep q t₂ y z) : A.FlowStep q (t₁ + t₂) x z := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, ?_, fun s hs ↦ ?_⟩
  · rw [h₂.eq_flowMap, h₁.eq_flowMap, ← hadd h₂.nonneg h₁.nonneg x, add_comm]
  · rcases le_or_gt s t₁ with hle | hgt
    · exact h₁.2.2 s ⟨hs.1, hle⟩
    · have hsub_nonneg : 0 ≤ s - t₁ := sub_nonneg.mpr hgt.le
      have hsub_le : s - t₁ ≤ t₂ := sub_le_iff_le_add'.mpr hs.2
      have hdecomp : s = s - t₁ + t₁ := (sub_add_cancel s t₁).symm
      rw [hdecomp, hadd hsub_nonneg h₁.nonneg x, ← h₁.eq_flowMap]
      exact h₂.2.2 (s - t₁) ⟨hsub_nonneg, hsub_le⟩

/-- Guarded `a`-labeled discrete jump step from `s₁ : Q × X` to `s₂ : Q × X`: the pre-jump
state satisfies the source mode invariant and guard, and the post-jump state belongs to the reset
image and target mode invariant. -/
@[expose]
def JumpStep (A : HybridAutomaton Q Λ X) (a : Λ) (s₁ s₂ : Q × X) : Prop :=
  s₁.2 ∈ A.invSet s₁.1 ∧ s₁.2 ∈ A.guardSet s₁.1 a s₂.1 ∧
    s₂.2 ∈ A.resetMap s₁.1 a s₂.1 s₁.2 ∧ s₂.2 ∈ A.invSet s₂.1

/-- Definitional equality for `JumpStep`. -/
lemma jumpStep_def (A : HybridAutomaton Q Λ X) (a : Λ) (s₁ s₂ : Q × X) :
    A.JumpStep a s₁ s₂ = (s₁.2 ∈ A.invSet s₁.1 ∧ s₁.2 ∈ A.guardSet s₁.1 a s₂.1 ∧
      s₂.2 ∈ A.resetMap s₁.1 a s₂.1 s₁.2 ∧ s₂.2 ∈ A.invSet s₂.1) := rfl

/-- Characterization of `JumpStep`. -/
lemma jumpStep_iff {A : HybridAutomaton Q Λ X} {a : Λ} {s₁ s₂ : Q × X} :
    A.JumpStep a s₁ s₂ ↔ s₁.2 ∈ A.invSet s₁.1 ∧ s₁.2 ∈ A.guardSet s₁.1 a s₂.1 ∧
      s₂.2 ∈ A.resetMap s₁.1 a s₂.1 s₁.2 ∧ s₂.2 ∈ A.invSet s₂.1 := Iff.rfl

/-- The source hybrid state of a discrete jump step satisfies its mode invariant. -/
lemma JumpStep.mem_invSet_left {A : HybridAutomaton Q Λ X} {a : Λ} {s₁ s₂ : Q × X}
    (h : A.JumpStep a s₁ s₂) : s₁.2 ∈ A.invSet s₁.1 := h.1

/-- The target hybrid state of a discrete jump step satisfies its mode invariant. -/
lemma JumpStep.mem_invSet_right {A : HybridAutomaton Q Λ X} {a : Λ} {s₁ s₂ : Q × X}
    (h : A.JumpStep a s₁ s₂) : s₂.2 ∈ A.invSet s₂.1 := h.2.2.2

/-- Characterization of `JumpStep` on a deterministic-reset automaton `ofDetReset`. -/
lemma jumpStep_ofDetReset_iff {initSet : Set (Q × X)} {invSet : Q → Set X}
    {flowMap : Q → ℝ → X → X} {guardSet : Q → Λ → Q → Set X} {reset : Q → Λ → Q → X → X}
    {a : Λ} {s₁ s₂ : Q × X} :
    (ofDetReset initSet invSet flowMap guardSet reset).JumpStep a s₁ s₂ ↔
      s₁.2 ∈ invSet s₁.1 ∧ s₁.2 ∈ guardSet s₁.1 a s₂.1 ∧
        s₂.2 = reset s₁.1 a s₂.1 s₁.2 ∧ s₂.2 ∈ invSet s₂.1 := by
  simp [jumpStep_iff]

/-- Single-step hybrid transition relation `A.Step s₁ s₂`, holding when `s₂` is obtained from
`s₁` either by a continuous flow step in the same mode or by an action-labeled guarded jump step.
-/
@[expose]
def Step (A : HybridAutomaton Q Λ X) (s₁ s₂ : Q × X) : Prop :=
  (∃ t : ℝ, s₁.1 = s₂.1 ∧ A.FlowStep s₁.1 t s₁.2 s₂.2) ∨ ∃ a : Λ, A.JumpStep a s₁ s₂

/-- Definitional equality for `Step`. -/
lemma step_def (A : HybridAutomaton Q Λ X) (s₁ s₂ : Q × X) :
    A.Step s₁ s₂ =
      ((∃ t : ℝ, s₁.1 = s₂.1 ∧ A.FlowStep s₁.1 t s₁.2 s₂.2) ∨ ∃ a : Λ, A.JumpStep a s₁ s₂) := rfl

/-- Characterization of `Step`. -/
lemma step_iff {A : HybridAutomaton Q Λ X} {s₁ s₂ : Q × X} :
    A.Step s₁ s₂ ↔
      (∃ t : ℝ, s₁.1 = s₂.1 ∧ A.FlowStep s₁.1 t s₁.2 s₂.2) ∨ ∃ a : Λ, A.JumpStep a s₁ s₂ :=
  Iff.rfl

/-- Every mode-invariant continuous flow step `A.FlowStep q t x y` induces a single-step hybrid
transition `A.Step (q, x) (q, y)`. -/
lemma FlowStep.step {A : HybridAutomaton Q Λ X} {q : Q} {t : ℝ} {x y : X}
    (h : A.FlowStep q t x y) : A.Step (q, x) (q, y) := Or.inl ⟨t, rfl, h⟩

/-- Every guarded discrete jump step `A.JumpStep a s₁ s₂` induces a single-step transition
`A.Step s₁ s₂`. -/
lemma JumpStep.step {A : HybridAutomaton Q Λ X} {a : Λ} {s₁ s₂ : Q × X}
    (h : A.JumpStep a s₁ s₂) : A.Step s₁ s₂ := Or.inr ⟨a, h⟩

/-- Every single-step hybrid transition lands in the target mode invariant. -/
lemma Step.mem_invSet_right {A : HybridAutomaton Q Λ X} {s₁ s₂ : Q × X}
    (h : A.Step s₁ s₂) : s₂.2 ∈ A.invSet s₂.1 := by
  rcases h with ⟨_, hmode, hflow⟩ | ⟨_, hjump⟩
  · exact hmode ▸ hflow.mem_invSet_right
  · exact hjump.mem_invSet_right

/-- Reflexive-transitive hybrid reachability relation `A.ReachableFrom s₁ s₂` generated by
`A.Step`. -/
@[expose]
def ReachableFrom (A : HybridAutomaton Q Λ X) : (Q × X) → (Q × X) → Prop :=
  Relation.ReflTransGen A.Step

/-- Definitional equality for `ReachableFrom`. -/
lemma reachableFrom_def (A : HybridAutomaton Q Λ X) :
    A.ReachableFrom = Relation.ReflTransGen A.Step := rfl

/-- Every hybrid state is reachable from itself in zero steps. -/
@[refl] lemma reachableFrom_refl (A : HybridAutomaton Q Λ X) (s : Q × X) : A.ReachableFrom s s :=
  Relation.ReflTransGen.refl

/-- Every single-step hybrid transition `A.Step s₁ s₂` implies `A.ReachableFrom s₁ s₂`. -/
lemma Step.reachableFrom {A : HybridAutomaton Q Λ X} {s₁ s₂ : Q × X}
    (h : A.Step s₁ s₂) : A.ReachableFrom s₁ s₂ := Relation.ReflTransGen.single h

/-- Transitivity of `A.ReachableFrom`. -/
lemma ReachableFrom.trans {A : HybridAutomaton Q Λ X} {s₁ s₂ s₃ : Q × X}
    (h₁ : A.ReachableFrom s₁ s₂) (h₂ : A.ReachableFrom s₂ s₃) : A.ReachableFrom s₁ s₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Every continuous flow step `A.FlowStep q t x y` implies `A.ReachableFrom (q, x) (q, y)`. -/
lemma FlowStep.reachableFrom {A : HybridAutomaton Q Λ X} {q : Q} {t : ℝ} {x y : X}
    (h : A.FlowStep q t x y) : A.ReachableFrom (q, x) (q, y) := h.step.reachableFrom

/-- Every discrete jump step `A.JumpStep a s₁ s₂` implies `A.ReachableFrom s₁ s₂`. -/
lemma JumpStep.reachableFrom {A : HybridAutomaton Q Λ X} {a : Λ} {s₁ s₂ : Q × X}
    (h : A.JumpStep a s₁ s₂) : A.ReachableFrom s₁ s₂ := h.step.reachableFrom

/-- Set of hybrid states reachable from `A.initSet` via finitely many continuous flow and discrete
jump steps. -/
@[expose]
def reachableSet (A : HybridAutomaton Q Λ X) : Set (Q × X) :=
  {s | ∃ s₀ ∈ A.initSet, A.ReachableFrom s₀ s}

/-- Definitional equality for `reachableSet`. -/
lemma reachableSet_def (A : HybridAutomaton Q Λ X) :
    A.reachableSet = {s | ∃ s₀ ∈ A.initSet, A.ReachableFrom s₀ s} := rfl

/-- Membership characterization for `reachableSet`. -/
lemma mem_reachableSet_iff {A : HybridAutomaton Q Λ X} {s : Q × X} :
    s ∈ A.reachableSet ↔ ∃ s₀ ∈ A.initSet, A.ReachableFrom s₀ s := Iff.rfl

/-- Every initial hybrid state belongs to `A.reachableSet`. -/
lemma subset_reachableSet_initSet (A : HybridAutomaton Q Λ X) : A.initSet ⊆ A.reachableSet :=
  fun s hs ↦ ⟨s, hs, A.reachableFrom_refl s⟩

/-- If every initial state `s₀ ∈ A.initSet` satisfies `s₀.2 ∈ A.invSet s₀.1`, then every
reachable hybrid state `s ∈ A.reachableSet` satisfies `s.2 ∈ A.invSet s.1`. -/
theorem mem_invSet_of_mem_reachableSet {A : HybridAutomaton Q Λ X}
    (hinit : ∀ s₀ ∈ A.initSet, s₀.2 ∈ A.invSet s₀.1) {s : Q × X} (hs : s ∈ A.reachableSet) :
    s.2 ∈ A.invSet s.1 := by
  rcases hs with ⟨s₀, hs₀, hreach⟩
  induction hreach with
  | refl => exact hinit s₀ hs₀
  | tail _ hstep => exact hstep.mem_invSet_right

/-- A hybrid automaton `A` is safe for a region `U : Set (Q × X)` if every reachable state of `A`
lies in `U` (`A.reachableSet ⊆ U`). -/
@[expose]
def IsSafeFor (A : HybridAutomaton Q Λ X) (U : Set (Q × X)) : Prop := A.reachableSet ⊆ U

/-- Definitional equality for `IsSafeFor`. -/
lemma isSafeFor_def (A : HybridAutomaton Q Λ X) (U : Set (Q × X)) :
    A.IsSafeFor U = (A.reachableSet ⊆ U) := rfl

/-- Characterization of `IsSafeFor`. -/
@[simp, grind =] lemma isSafeFor_iff {A : HybridAutomaton Q Λ X} {U : Set (Q × X)} :
    A.IsSafeFor U ↔ A.reachableSet ⊆ U := Iff.rfl

/-- Safety is monotone with respect to enlarging the safe region `U₁ ⊆ U₂`. -/
lemma IsSafeFor.mono {A : HybridAutomaton Q Λ X} {U₁ U₂ : Set (Q × X)}
    (h : A.IsSafeFor U₁) (hU : U₁ ⊆ U₂) : A.IsSafeFor U₂ := h.trans hU

/-- Every hybrid automaton is safe for the universal region `Set.univ`. -/
lemma isSafeFor_univ (A : HybridAutomaton Q Λ X) : A.IsSafeFor Set.univ := Set.subset_univ _

/-- If `A` is safe for both `U₁` and `U₂`, then `A` is safe for `U₁ ∩ U₂`. -/
lemma IsSafeFor.inter {A : HybridAutomaton Q Λ X} {U₁ U₂ : Set (Q × X)}
    (h₁ : A.IsSafeFor U₁) (h₂ : A.IsSafeFor U₂) : A.IsSafeFor (U₁ ∩ U₂) := Set.subset_inter h₁ h₂

end

section

variable {Q Λ X : Type*} [TopologicalSpace X]

/-- Under continuous semigroup mode flows, the initial state `x` of any continuous flow step
`A.FlowStep q t x y` belongs to `A.invSet q`. -/
lemma FlowStep.mem_invSet_left {A : HybridAutomaton Q Λ X} (hA : A.HasSemigroupFlows)
    {q : Q} {t : ℝ} {x y : X} (h : A.FlowStep q t x y) : x ∈ A.invSet q :=
  h.mem_invSet_left_of_map_zero ((hA q).map_zero x)

/-- Zero-duration reflexivity of `FlowStep` for hybrid automata with continuous semigroup mode
flows: every `x ∈ A.invSet q` admits a duration-`0` flow step to itself. -/
theorem FlowStep.refl_of_mem_invSet {A : HybridAutomaton Q Λ X} (hA : A.HasSemigroupFlows)
    {q : Q} {x : X} (hx : x ∈ A.invSet q) : A.FlowStep q 0 x x :=
  flowStep_refl_of_mem_invSet ((hA q).map_zero x) hx

/-- Semigroup concatenation of `FlowStep` for hybrid automata with continuous semigroup mode flows:
consecutive flow steps of durations `t₁` and `t₂` in mode `q` compose to a flow step of duration
`t₁ + t₂`. -/
theorem FlowStep.trans {A : HybridAutomaton Q Λ X} (hA : A.HasSemigroupFlows)
    {q : Q} {t₁ t₂ : ℝ} {x y z : X} (h₁ : A.FlowStep q t₁ x y) (h₂ : A.FlowStep q t₂ y z) :
    A.FlowStep q (t₁ + t₂) x z :=
  h₁.trans_of_semigroup (fun _ _ ht hs w ↦ (hA q).map_add ht hs w) h₂

end

/-! ### Inductive hybrid invariants and soundness/completeness for safety -/

section

variable {Q Λ X : Type*}

/-- A subset `Inv : Set (Q × X)` is an inductive hybrid invariant of `A` if it contains `A.initSet`
and is closed under all mode-invariant continuous flow steps and guarded discrete jump steps. -/
@[expose]
def IsInductiveInvariant (A : HybridAutomaton Q Λ X) (Inv : Set (Q × X)) : Prop :=
  A.initSet ⊆ Inv ∧
    (∀ ⦃q : Q⦄ ⦃t : ℝ⦄ ⦃x y : X⦄, (q, x) ∈ Inv → A.FlowStep q t x y → (q, y) ∈ Inv) ∧
    ∀ ⦃a : Λ⦄ ⦃s₁ s₂ : Q × X⦄, s₁ ∈ Inv → A.JumpStep a s₁ s₂ → s₂ ∈ Inv

/-- Definitional equality for `IsInductiveInvariant`. -/
lemma isInductiveInvariant_def (A : HybridAutomaton Q Λ X) (Inv : Set (Q × X)) :
    A.IsInductiveInvariant Inv = (A.initSet ⊆ Inv ∧
      (∀ ⦃q : Q⦄ ⦃t : ℝ⦄ ⦃x y : X⦄, (q, x) ∈ Inv → A.FlowStep q t x y → (q, y) ∈ Inv) ∧
      ∀ ⦃a : Λ⦄ ⦃s₁ s₂ : Q × X⦄, s₁ ∈ Inv → A.JumpStep a s₁ s₂ → s₂ ∈ Inv) := rfl

/-- Characterization of `IsInductiveInvariant`. -/
lemma isInductiveInvariant_iff {A : HybridAutomaton Q Λ X} {Inv : Set (Q × X)} :
    A.IsInductiveInvariant Inv ↔ A.initSet ⊆ Inv ∧
      (∀ ⦃q : Q⦄ ⦃t : ℝ⦄ ⦃x y : X⦄, (q, x) ∈ Inv → A.FlowStep q t x y → (q, y) ∈ Inv) ∧
      ∀ ⦃a : Λ⦄ ⦃s₁ s₂ : Q × X⦄, s₁ ∈ Inv → A.JumpStep a s₁ s₂ → s₂ ∈ Inv := Iff.rfl

/-- An inductive hybrid invariant contains `A.initSet`. -/
lemma IsInductiveInvariant.initSet_subset {A : HybridAutomaton Q Λ X} {Inv : Set (Q × X)}
    (hInv : A.IsInductiveInvariant Inv) : A.initSet ⊆ Inv := hInv.1

/-- An inductive hybrid invariant is closed under `A.FlowStep`. -/
lemma IsInductiveInvariant.mem_of_flowStep {A : HybridAutomaton Q Λ X} {Inv : Set (Q × X)}
    (hInv : A.IsInductiveInvariant Inv) {q : Q} {t : ℝ} {x y : X}
    (hx : (q, x) ∈ Inv) (hflow : A.FlowStep q t x y) : (q, y) ∈ Inv := hInv.2.1 hx hflow

/-- An inductive hybrid invariant is closed under `A.JumpStep`. -/
lemma IsInductiveInvariant.mem_of_jumpStep {A : HybridAutomaton Q Λ X} {Inv : Set (Q × X)}
    (hInv : A.IsInductiveInvariant Inv) {a : Λ} {s₁ s₂ : Q × X}
    (hs₁ : s₁ ∈ Inv) (hjump : A.JumpStep a s₁ s₂) : s₂ ∈ Inv := hInv.2.2 hs₁ hjump

/-- An inductive hybrid invariant is closed under single-step transitions `A.Step`. -/
lemma IsInductiveInvariant.mem_of_step {A : HybridAutomaton Q Λ X} {Inv : Set (Q × X)}
    (hInv : A.IsInductiveInvariant Inv) {s₁ s₂ : Q × X}
    (hs₁ : s₁ ∈ Inv) (hstep : A.Step s₁ s₂) : s₂ ∈ Inv := by
  rcases s₁ with ⟨q₁, x₁⟩
  rcases s₂ with ⟨q₂, x₂⟩
  rcases hstep with ⟨_, hmode, hflow⟩ | ⟨_, hjump⟩
  · dsimp only at hmode hflow; subst hmode; exact hInv.mem_of_flowStep hs₁ hflow
  · exact hInv.mem_of_jumpStep hs₁ hjump

/-- Characterization of inductive hybrid invariants in terms of single-step hybrid transitions
`A.Step`. -/
theorem isInductiveInvariant_iff_step {A : HybridAutomaton Q Λ X} {Inv : Set (Q × X)} :
    A.IsInductiveInvariant Inv ↔
      A.initSet ⊆ Inv ∧ ∀ ⦃s₁ s₂ : Q × X⦄, s₁ ∈ Inv → A.Step s₁ s₂ → s₂ ∈ Inv := by
  refine ⟨fun hInv ↦ ⟨hInv.initSet_subset,
    fun _ _ hs₁ hstep ↦ hInv.mem_of_step hs₁ hstep⟩, ?_⟩
  rintro ⟨hinit, hstep⟩
  exact ⟨hinit, fun _ _ _ _ hx hflow ↦ hstep hx hflow.step,
    fun _ _ _ hs₁ hjump ↦ hstep hs₁ hjump.step⟩

/-- The universal set `Set.univ` is an inductive hybrid invariant of any hybrid automaton. -/
lemma isInductiveInvariant_univ (A : HybridAutomaton Q Λ X) :
    A.IsInductiveInvariant Set.univ :=
  ⟨Set.subset_univ _, fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- Arbitrary set-system intersections of inductive hybrid invariants are inductive hybrid
invariants. -/
theorem isInductiveInvariant_sInter {A : HybridAutomaton Q Λ X} {S : Set (Set (Q × X))}
    (hS : ∀ Inv ∈ S, A.IsInductiveInvariant Inv) : A.IsInductiveInvariant (⋂₀ S) := by
  refine ⟨fun s hs Inv hInv ↦ (hS Inv hInv).initSet_subset hs, ?_, ?_⟩
  · intro _ _ _ _ hx hflow Inv hInv
    exact (hS Inv hInv).mem_of_flowStep (hx Inv hInv) hflow
  · intro _ _ _ hs₁ hjump Inv hInv
    exact (hS Inv hInv).mem_of_jumpStep (hs₁ Inv hInv) hjump

/-- Indexed intersections of inductive hybrid invariants are inductive hybrid invariants. -/
theorem isInductiveInvariant_iInter {ι : Sort*} {A : HybridAutomaton Q Λ X}
    {Inv : ι → Set (Q × X)} (hInv : ∀ i : ι, A.IsInductiveInvariant (Inv i)) :
    A.IsInductiveInvariant (⋂ i, Inv i) := by
  rw [isInductiveInvariant_iff_step]
  refine ⟨fun s hs ↦ Set.mem_iInter.mpr fun i ↦ (hInv i).initSet_subset hs, ?_⟩
  intro _ _ hs₁ hstep
  exact Set.mem_iInter.mpr fun i ↦ (hInv i).mem_of_step (Set.mem_iInter.mp hs₁ i) hstep

/-- Binary intersections of inductive hybrid invariants are inductive hybrid invariants. -/
theorem IsInductiveInvariant.inter {A : HybridAutomaton Q Λ X} {Inv₁ Inv₂ : Set (Q × X)}
    (h₁ : A.IsInductiveInvariant Inv₁) (h₂ : A.IsInductiveInvariant Inv₂) :
    A.IsInductiveInvariant (Inv₁ ∩ Inv₂) :=
  ⟨Set.subset_inter h₁.initSet_subset h₂.initSet_subset,
    fun _ _ _ _ hx hflow ↦ ⟨h₁.mem_of_flowStep hx.1 hflow, h₂.mem_of_flowStep hx.2 hflow⟩,
    fun _ _ _ hs₁ hjump ↦ ⟨h₁.mem_of_jumpStep hs₁.1 hjump, h₂.mem_of_jumpStep hs₁.2 hjump⟩⟩

/-- The reachable state set `A.reachableSet` is an inductive hybrid invariant of `A`. -/
theorem isInductiveInvariant_reachableSet (A : HybridAutomaton Q Λ X) :
    A.IsInductiveInvariant A.reachableSet := by
  rw [isInductiveInvariant_iff_step]
  refine ⟨A.subset_reachableSet_initSet, ?_⟩
  rintro _ _ ⟨s₀, hs₀, hreach⟩ hstep
  exact ⟨s₀, hs₀, hreach.tail hstep⟩

/-- An inductive hybrid invariant is closed under multi-step reachability `A.ReachableFrom`. -/
lemma IsInductiveInvariant.mem_of_reachableFrom {A : HybridAutomaton Q Λ X} {Inv : Set (Q × X)}
    (hInv : A.IsInductiveInvariant Inv) {s₁ s₂ : Q × X}
    (hs₁ : s₁ ∈ Inv) (hreach : A.ReachableFrom s₁ s₂) : s₂ ∈ Inv := by
  induction hreach with
  | refl => exact hs₁
  | tail _ hstep ih => exact hInv.mem_of_step ih hstep

/-- Least fixed-point minimality: `A.reachableSet` is contained in every inductive hybrid invariant
`Inv` of `A`. -/
theorem IsInductiveInvariant.reachableSet_subset {A : HybridAutomaton Q Λ X} {Inv : Set (Q × X)}
    (hInv : A.IsInductiveInvariant Inv) : A.reachableSet ⊆ Inv := by
  rintro _ ⟨s₀, hs₀, hreach⟩
  exact hInv.mem_of_reachableFrom (hInv.initSet_subset hs₀) hreach

/-- Soundness of inductive invariants for safety: if `Inv` is an inductive hybrid invariant of `A`
and `Inv ⊆ U`, then `A` is safe for `U`. -/
theorem IsInductiveInvariant.isSafeFor {A : HybridAutomaton Q Λ X} {Inv U : Set (Q × X)}
    (hInv : A.IsInductiveInvariant Inv) (hU : Inv ⊆ U) : A.IsSafeFor U :=
  hInv.reachableSet_subset.trans hU

/-- Soundness and completeness of inductive hybrid invariants for safety: `A` is safe for `U` if
and only if there exists an inductive hybrid invariant `Inv` of `A` contained in `U`. -/
theorem isSafeFor_iff_exists_isInductiveInvariant {A : HybridAutomaton Q Λ X} {U : Set (Q × X)} :
    A.IsSafeFor U ↔ ∃ Inv : Set (Q × X), A.IsInductiveInvariant Inv ∧ Inv ⊆ U :=
  ⟨fun hSafe ↦ ⟨A.reachableSet, A.isInductiveInvariant_reachableSet, hSafe⟩,
    fun ⟨_, hInv, hU⟩ ↦ hInv.isSafeFor hU⟩

end

/-! ### Forward simulations, hybrid bisimulations, and safety transfer -/

section

variable {Q₁ Q₂ Q₃ Λ X₁ X₂ X₃ : Type*}

/-- A relation `R : (Q₁ × X₁) → (Q₂ × X₂) → Prop` is a forward simulation from `A₁` to `A₂`
over a shared action alphabet `Λ` if it matches every initial state of `A₁` to an initial state of
`A₂`, matches every continuous flow step of `A₁` to a continuous flow step of `A₂` (allowing
nonnegative time reparameterization `t'`), and matches every `a`-labeled jump step of `A₁` to an
`a`-labeled jump step of `A₂`. -/
@[expose]
def IsForwardSimulation (A₁ : HybridAutomaton Q₁ Λ X₁) (A₂ : HybridAutomaton Q₂ Λ X₂)
    (R : (Q₁ × X₁) → (Q₂ × X₂) → Prop) : Prop :=
  (∀ s₁ ∈ A₁.initSet, ∃ s₂ ∈ A₂.initSet, R s₁ s₂) ∧
    (∀ ⦃q₁ : Q₁⦄ ⦃t : ℝ⦄ ⦃x₁ y₁ : X₁⦄ ⦃s₂ : Q₂ × X₂⦄, R (q₁, x₁) s₂ → A₁.FlowStep q₁ t x₁ y₁ →
      ∃ t' : ℝ, ∃ y₂ : X₂, A₂.FlowStep s₂.1 t' s₂.2 y₂ ∧ R (q₁, y₁) (s₂.1, y₂)) ∧
    ∀ ⦃a : Λ⦄ ⦃s₁ s₁' : Q₁ × X₁⦄ ⦃s₂ : Q₂ × X₂⦄, R s₁ s₂ → A₁.JumpStep a s₁ s₁' →
      ∃ s₂' : Q₂ × X₂, A₂.JumpStep a s₂ s₂' ∧ R s₁' s₂'

/-- Definitional equality for `IsForwardSimulation`. -/
lemma isForwardSimulation_def (A₁ : HybridAutomaton Q₁ Λ X₁) (A₂ : HybridAutomaton Q₂ Λ X₂)
    (R : (Q₁ × X₁) → (Q₂ × X₂) → Prop) :
    IsForwardSimulation A₁ A₂ R = ((∀ s₁ ∈ A₁.initSet, ∃ s₂ ∈ A₂.initSet, R s₁ s₂) ∧
      (∀ ⦃q₁ : Q₁⦄ ⦃t : ℝ⦄ ⦃x₁ y₁ : X₁⦄ ⦃s₂ : Q₂ × X₂⦄, R (q₁, x₁) s₂ → A₁.FlowStep q₁ t x₁ y₁ →
        ∃ t' : ℝ, ∃ y₂ : X₂, A₂.FlowStep s₂.1 t' s₂.2 y₂ ∧ R (q₁, y₁) (s₂.1, y₂)) ∧
      ∀ ⦃a : Λ⦄ ⦃s₁ s₁' : Q₁ × X₁⦄ ⦃s₂ : Q₂ × X₂⦄, R s₁ s₂ → A₁.JumpStep a s₁ s₁' →
        ∃ s₂' : Q₂ × X₂, A₂.JumpStep a s₂ s₂' ∧ R s₁' s₂') := rfl

/-- Characterization of `IsForwardSimulation`. -/
lemma isForwardSimulation_iff {A₁ : HybridAutomaton Q₁ Λ X₁}
    {A₂ : HybridAutomaton Q₂ Λ X₂} {R : (Q₁ × X₁) → (Q₂ × X₂) → Prop} :
    IsForwardSimulation A₁ A₂ R ↔ (∀ s₁ ∈ A₁.initSet, ∃ s₂ ∈ A₂.initSet, R s₁ s₂) ∧
      (∀ ⦃q₁ : Q₁⦄ ⦃t : ℝ⦄ ⦃x₁ y₁ : X₁⦄ ⦃s₂ : Q₂ × X₂⦄, R (q₁, x₁) s₂ → A₁.FlowStep q₁ t x₁ y₁ →
        ∃ t' : ℝ, ∃ y₂ : X₂, A₂.FlowStep s₂.1 t' s₂.2 y₂ ∧ R (q₁, y₁) (s₂.1, y₂)) ∧
      ∀ ⦃a : Λ⦄ ⦃s₁ s₁' : Q₁ × X₁⦄ ⦃s₂ : Q₂ × X₂⦄, R s₁ s₂ → A₁.JumpStep a s₁ s₁' →
        ∃ s₂' : Q₂ × X₂, A₂.JumpStep a s₂ s₂' ∧ R s₁' s₂' := Iff.rfl

/-- The diagonal equality relation `Eq` is a forward simulation from any hybrid automaton `A` to
itself. -/
theorem isForwardSimulation_eq (A : HybridAutomaton Q₁ Λ X₁) : IsForwardSimulation A A Eq := by
  refine ⟨fun s hs ↦ ⟨s, hs, rfl⟩, ?_, ?_⟩
  · rintro _ t _ y ⟨_, _⟩ hEq hflow; cases hEq; exact ⟨t, y, hflow, rfl⟩
  · intro _ _ s₁' _ hEq hjump; subst hEq; exact ⟨s₁', hjump, rfl⟩

/-- Relational composition of forward simulations: if `R₁₂` simulates `A₁` in `A₂` and `R₂₃`
simulates `A₂` in `A₃`, then `Relation.Comp R₁₂ R₂₃` simulates `A₁` in `A₃`. -/
theorem IsForwardSimulation.comp {A₁ : HybridAutomaton Q₁ Λ X₁} {A₂ : HybridAutomaton Q₂ Λ X₂}
    {A₃ : HybridAutomaton Q₃ Λ X₃} {R₁₂ : (Q₁ × X₁) → (Q₂ × X₂) → Prop}
    {R₂₃ : (Q₂ × X₂) → (Q₃ × X₃) → Prop}
    (h₁₂ : IsForwardSimulation A₁ A₂ R₁₂) (h₂₃ : IsForwardSimulation A₂ A₃ R₂₃) :
    IsForwardSimulation A₁ A₃ (Relation.Comp R₁₂ R₂₃) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ hs₁
    rcases h₁₂.1 s₁ hs₁ with ⟨s₂, hs₂, hr₁₂⟩
    rcases h₂₃.1 s₂ hs₂ with ⟨s₃, hs₃, hr₂₃⟩
    exact ⟨s₃, hs₃, s₂, hr₁₂, hr₂₃⟩
  · rintro _ _ _ _ _ ⟨⟨q₂, _⟩, hr₁₂, hr₂₃⟩ hflow₁
    rcases h₁₂.2.1 hr₁₂ hflow₁ with ⟨_, y₂, hflow₂, hr₁₂'⟩
    rcases h₂₃.2.1 hr₂₃ hflow₂ with ⟨t'', y₃, hflow₃, hr₂₃'⟩
    exact ⟨t'', y₃, hflow₃, (q₂, y₂), hr₁₂', hr₂₃'⟩
  · rintro _ _ _ _ ⟨_, hr₁₂, hr₂₃⟩ hjump₁
    rcases h₁₂.2.2 hr₁₂ hjump₁ with ⟨s₂', hjump₂, hr₁₂'⟩
    rcases h₂₃.2.2 hr₂₃ hjump₂ with ⟨s₃', hjump₃, hr₂₃'⟩
    exact ⟨s₃', hjump₃, s₂', hr₁₂', hr₂₃'⟩

/-- Single-step diagram commutation for a forward simulation `R`: any transition
`A₁.Step s₁ s₁'` from a related pair `R s₁ s₂` is matched by `A₂.Step s₂ s₂'` with `R s₁' s₂'`. -/
theorem IsForwardSimulation.step {A₁ : HybridAutomaton Q₁ Λ X₁} {A₂ : HybridAutomaton Q₂ Λ X₂}
    {R : (Q₁ × X₁) → (Q₂ × X₂) → Prop} (hR : IsForwardSimulation A₁ A₂ R)
    {s₁ s₁' : Q₁ × X₁} {s₂ : Q₂ × X₂} (hs : R s₁ s₂) (hstep : A₁.Step s₁ s₁') :
    ∃ s₂' : Q₂ × X₂, A₂.Step s₂ s₂' ∧ R s₁' s₂' := by
  rcases s₁ with ⟨q₁, x₁⟩
  rcases s₁' with ⟨q₁', y₁⟩
  rcases s₂ with ⟨q₂, x₂⟩
  rcases hstep with ⟨_, hmode, hflow⟩ | ⟨_, hjump⟩
  · dsimp only at hmode hflow
    subst hmode
    rcases hR.2.1 hs hflow with ⟨_, y₂, hflow₂, hr'⟩
    exact ⟨(q₂, y₂), hflow₂.step, hr'⟩
  · rcases hR.2.2 hs hjump with ⟨s₂', hjump₂, hr'⟩
    exact ⟨s₂', hjump₂.step, hr'⟩

/-- Multi-step reachability simulation: if `R` is a forward simulation from `A₁` to `A₂`, then
`R s₁ s₂` and `A₁.ReachableFrom s₁ s₁'` yield `s₂'` with `A₂.ReachableFrom s₂ s₂'` and
`R s₁' s₂'`. -/
theorem IsForwardSimulation.reachableFrom {A₁ : HybridAutomaton Q₁ Λ X₁}
    {A₂ : HybridAutomaton Q₂ Λ X₂} {R : (Q₁ × X₁) → (Q₂ × X₂) → Prop}
    (hR : IsForwardSimulation A₁ A₂ R) {s₁ s₁' : Q₁ × X₁} {s₂ : Q₂ × X₂}
    (hs : R s₁ s₂) (hreach : A₁.ReachableFrom s₁ s₁') :
    ∃ s₂' : Q₂ × X₂, A₂.ReachableFrom s₂ s₂' ∧ R s₁' s₂' := by
  induction hreach with
  | refl => exact ⟨s₂, A₂.reachableFrom_refl s₂, hs⟩
  | tail _ hstep ih =>
    rcases ih with ⟨_, hreach₂, hr_mid⟩
    rcases hR.step hr_mid hstep with ⟨s₂', hstep₂, hr'⟩
    exact ⟨s₂', hreach₂.tail hstep₂, hr'⟩

/-- Reachable-set preservation under forward simulation: every reachable state `s₁` of `A₁` is
related by `R` to at least one reachable state `s₂` of `A₂`. -/
theorem IsForwardSimulation.exists_mem_reachableSet {A₁ : HybridAutomaton Q₁ Λ X₁}
    {A₂ : HybridAutomaton Q₂ Λ X₂} {R : (Q₁ × X₁) → (Q₂ × X₂) → Prop}
    (hR : IsForwardSimulation A₁ A₂ R) {s₁ : Q₁ × X₁} (hs₁ : s₁ ∈ A₁.reachableSet) :
    ∃ s₂ ∈ A₂.reachableSet, R s₁ s₂ := by
  rcases hs₁ with ⟨s₁₀, hs₁₀, hreach₁⟩
  rcases hR.1 s₁₀ hs₁₀ with ⟨s₂₀, hs₂₀, hr₀⟩
  rcases hR.reachableFrom hr₀ hreach₁ with ⟨s₂, hreach₂, hr⟩
  exact ⟨s₂, ⟨s₂₀, hs₂₀, hreach₂⟩, hr⟩

/-- Safety transfer along a forward simulation: if `R` is a forward simulation from `A₁` to
`A₂`, `A₂` is safe for `U₂`, and `R` reflects membership from `U₂` to `U₁`, then `A₁` is safe for
`U₁`. -/
theorem IsForwardSimulation.isSafeFor_of_isSafeFor {A₁ : HybridAutomaton Q₁ Λ X₁}
    {A₂ : HybridAutomaton Q₂ Λ X₂} {R : (Q₁ × X₁) → (Q₂ × X₂) → Prop}
    (hR : IsForwardSimulation A₁ A₂ R) {U₁ : Set (Q₁ × X₁)} {U₂ : Set (Q₂ × X₂)}
    (hSafe₂ : A₂.IsSafeFor U₂) (hcompat : ∀ s₁ s₂, R s₁ s₂ → s₂ ∈ U₂ → s₁ ∈ U₁) :
    A₁.IsSafeFor U₁ := by
  intro s₁ hs₁
  rcases hR.exists_mem_reachableSet hs₁ with ⟨s₂, hs₂, hr⟩
  exact hcompat s₁ s₂ hr (hSafe₂ hs₂)

/-- A relation `R : (Q₁ × X₁) → (Q₂ × X₂) → Prop` is a hybrid bisimulation between `A₁` and
`A₂` if `R` is a forward simulation from `A₁` to `A₂` and `flip R` is a forward simulation from
`A₂` to `A₁`. -/
@[expose]
def IsBisimulation (A₁ : HybridAutomaton Q₁ Λ X₁) (A₂ : HybridAutomaton Q₂ Λ X₂)
    (R : (Q₁ × X₁) → (Q₂ × X₂) → Prop) : Prop :=
  IsForwardSimulation A₁ A₂ R ∧ IsForwardSimulation A₂ A₁ (flip R)

/-- Definitional equality for `IsBisimulation`. -/
lemma isBisimulation_def (A₁ : HybridAutomaton Q₁ Λ X₁) (A₂ : HybridAutomaton Q₂ Λ X₂)
    (R : (Q₁ × X₁) → (Q₂ × X₂) → Prop) :
    IsBisimulation A₁ A₂ R = (IsForwardSimulation A₁ A₂ R ∧ IsForwardSimulation A₂ A₁ (flip R)) :=
  rfl

/-- Characterization of `IsBisimulation`. -/
lemma isBisimulation_iff {A₁ : HybridAutomaton Q₁ Λ X₁}
    {A₂ : HybridAutomaton Q₂ Λ X₂} {R : (Q₁ × X₁) → (Q₂ × X₂) → Prop} :
    IsBisimulation A₁ A₂ R ↔ IsForwardSimulation A₁ A₂ R ∧ IsForwardSimulation A₂ A₁ (flip R) :=
  Iff.rfl

/-- The diagonal equality relation `Eq` is a hybrid bisimulation on any hybrid automaton `A`. -/
theorem isBisimulation_eq (A : HybridAutomaton Q₁ Λ X₁) : IsBisimulation A A Eq := by
  refine ⟨isForwardSimulation_eq A, ?_⟩
  have hflip : flip (@Eq (Q₁ × X₁)) = Eq := by ext; exact eq_comm
  exact hflip ▸ isForwardSimulation_eq A

/-- Symmetry of hybrid bisimulations under relational converse `flip`. -/
theorem IsBisimulation.symm {A₁ : HybridAutomaton Q₁ Λ X₁} {A₂ : HybridAutomaton Q₂ Λ X₂}
    {R : (Q₁ × X₁) → (Q₂ × X₂) → Prop} (hR : IsBisimulation A₁ A₂ R) :
    IsBisimulation A₂ A₁ (flip R) := ⟨hR.2, hR.1⟩

/-- Relational composition of hybrid bisimulations under `Relation.Comp`. -/
theorem IsBisimulation.comp {A₁ : HybridAutomaton Q₁ Λ X₁} {A₂ : HybridAutomaton Q₂ Λ X₂}
    {A₃ : HybridAutomaton Q₃ Λ X₃} {R₁₂ : (Q₁ × X₁) → (Q₂ × X₂) → Prop}
    {R₂₃ : (Q₂ × X₂) → (Q₃ × X₃) → Prop}
    (h₁₂ : IsBisimulation A₁ A₂ R₁₂) (h₂₃ : IsBisimulation A₂ A₃ R₂₃) :
    IsBisimulation A₁ A₃ (Relation.Comp R₁₂ R₂₃) :=
  ⟨h₁₂.1.comp h₂₃.1, Relation.flip_comp ▸ h₂₃.2.comp h₁₂.2⟩

/-- Mutual safety equivalence across a hybrid bisimulation preserving safe-set membership. -/
theorem IsBisimulation.isSafeFor_iff {A₁ : HybridAutomaton Q₁ Λ X₁} {A₂ : HybridAutomaton Q₂ Λ X₂}
    {R : (Q₁ × X₁) → (Q₂ × X₂) → Prop} (hR : IsBisimulation A₁ A₂ R)
    {U₁ : Set (Q₁ × X₁)} {U₂ : Set (Q₂ × X₂)}
    (hcompat : ∀ s₁ s₂, R s₁ s₂ → (s₁ ∈ U₁ ↔ s₂ ∈ U₂)) :
    A₁.IsSafeFor U₁ ↔ A₂.IsSafeFor U₂ :=
  ⟨fun hSafe₁ ↦ hR.2.isSafeFor_of_isSafeFor hSafe₁
      fun s₂ s₁ hr hs₁ ↦ (hcompat s₁ s₂ hr).mp hs₁,
    fun hSafe₂ ↦ hR.1.isSafeFor_of_isSafeFor hSafe₂
      fun s₁ s₂ hr hs₂ ↦ (hcompat s₁ s₂ hr).mpr hs₂⟩

end

end HybridAutomaton

/-! ### Canonical two-mode hysteresis thermostat and separation witnesses -/

section

/-- Canonical two-mode (`Bool`) hysteresis thermostat automaton over continuous temperature space
`ℝ` with initial hybrid state set `initSet : Set (Bool × ℝ)`, one-sided mode invariants
`invSet false = Set.Ici T_min` (cooling mode `[T_min, ∞)`) and `invSet true = Set.Iic T_max`
(heating mode `(-∞, T_max]`), cooling flow `x - t` in mode `false` and heating flow `x + t` in mode
`true`, switching guards `Set.Iic T_on` (`false → true`) and `Set.Ici T_off` (`true → false`), and
identity resets `{x}`. -/
@[expose]
noncomputable def thermostatAutomaton (initSet : Set (Bool × ℝ)) (T_min T_on T_off T_max : ℝ) :
    HybridAutomaton Bool Unit ℝ where
  initSet := initSet
  invSet b := if b then Set.Iic T_max else Set.Ici T_min
  flowMap b t x := if b then x + t else x - t
  guardSet b _ b' :=
    if b = false ∧ b' = true then Set.Iic T_on
    else if b = true ∧ b' = false then Set.Ici T_off
    else ∅
  resetMap _ _ _ x := {x}

/-- Unfolding equation for `thermostatAutomaton`. -/
lemma thermostatAutomaton_def (initSet : Set (Bool × ℝ)) (T_min T_on T_off T_max : ℝ) :
    thermostatAutomaton initSet T_min T_on T_off T_max =
      HybridAutomaton.mk initSet (fun b ↦ if b then Set.Iic T_max else Set.Ici T_min)
        (fun b t x ↦ if b then x + t else x - t)
        (fun b _ b' ↦
          if b = false ∧ b' = true then Set.Iic T_on
          else if b = true ∧ b' = false then Set.Ici T_off
          else ∅)
        (fun _ _ _ x ↦ {x}) := rfl

@[simp, grind =] lemma thermostatAutomaton_initSet (initSet : Set (Bool × ℝ))
    (T_min T_on T_off T_max : ℝ) :
    (thermostatAutomaton initSet T_min T_on T_off T_max).initSet = initSet := rfl

@[simp, grind =] lemma thermostatAutomaton_invSet (initSet : Set (Bool × ℝ))
    (T_min T_on T_off T_max : ℝ) (b : Bool) :
    (thermostatAutomaton initSet T_min T_on T_off T_max).invSet b =
      if b then Set.Iic T_max else Set.Ici T_min := rfl

@[simp, grind =] lemma thermostatAutomaton_flowMap (initSet : Set (Bool × ℝ))
    (T_min T_on T_off T_max : ℝ) (b : Bool) (t x : ℝ) :
    (thermostatAutomaton initSet T_min T_on T_off T_max).flowMap b t x =
      if b then x + t else x - t := rfl

@[simp, grind =] lemma thermostatAutomaton_guardSet (initSet : Set (Bool × ℝ))
    (T_min T_on T_off T_max : ℝ) (b : Bool) (u : Unit) (b' : Bool) :
    (thermostatAutomaton initSet T_min T_on T_off T_max).guardSet b u b' =
      if b = false ∧ b' = true then Set.Iic T_on
      else if b = true ∧ b' = false then Set.Ici T_off
      else ∅ := rfl

@[simp, grind =] lemma thermostatAutomaton_resetMap (initSet : Set (Bool × ℝ))
    (T_min T_on T_off T_max : ℝ) (b : Bool) (u : Unit) (b' : Bool) (x : ℝ) :
    (thermostatAutomaton initSet T_min T_on T_off T_max).resetMap b u b' x = {x} := rfl

/-- The hysteresis thermostat `thermostatAutomaton` has continuous semigroup mode flows on `ℝ`. -/
theorem hasSemigroupFlows_thermostatAutomaton (initSet : Set (Bool × ℝ))
    (T_min T_on T_off T_max : ℝ) :
    (thermostatAutomaton initSet T_min T_on T_off T_max).HasSemigroupFlows := by
  intro b
  rw [PaperLib.Dynamics.Semigroup.isContinuousSemigroup_iff]
  cases b
  · refine ⟨fun x ↦ sub_zero x, fun t s _ _ x ↦ ?_, fun _ _ ↦ continuous_id.sub continuous_const⟩
    simp only [thermostatAutomaton_flowMap, Bool.false_eq_true, ↓reduceIte]; ring
  · refine ⟨fun x ↦ add_zero x, fun t s _ _ x ↦ ?_, fun _ _ ↦ continuous_id.add continuous_const⟩
    simp only [thermostatAutomaton_flowMap, ↓reduceIte]; ring

/-- Whenever `initSet ⊆ Set.univ ×ˢ Set.Icc T_min T_max` (including the canonical full temperature
band `initSet = Set.univ ×ˢ Set.Icc T_min T_max`), `Set.univ ×ˢ Set.Icc T_min T_max` is an inductive
hybrid invariant of `thermostatAutomaton initSet T_min T_on T_off T_max`. -/
theorem isInductiveInvariant_thermostatAutomaton {initSet : Set (Bool × ℝ)}
    {T_min T_on T_off T_max : ℝ} (hinit : initSet ⊆ Set.univ ×ˢ Set.Icc T_min T_max) :
    (thermostatAutomaton initSet T_min T_on T_off T_max).IsInductiveInvariant
      (Set.univ ×ˢ Set.Icc T_min T_max) := by
  refine ⟨hinit, ?_, ?_⟩
  · rintro b t x y ⟨_, hx_min, hx_max⟩ hflow
    have ht : 0 ≤ t := hflow.nonneg
    have hy_eq : y = (thermostatAutomaton initSet T_min T_on T_off T_max).flowMap b t x :=
      hflow.eq_flowMap
    have hy_inv : y ∈ (thermostatAutomaton initSet T_min T_on T_off T_max).invSet b :=
      hflow.mem_invSet_right
    cases b
    · simp only [thermostatAutomaton_flowMap, thermostatAutomaton_invSet, Bool.false_eq_true,
        ↓reduceIte, Set.mem_Ici] at hy_eq hy_inv
      exact ⟨trivial, hy_inv, by linarith⟩
    · simp only [thermostatAutomaton_flowMap, thermostatAutomaton_invSet, ↓reduceIte,
        Set.mem_Iic] at hy_eq hy_inv
      exact ⟨trivial, by linarith, hy_inv⟩
  · rintro ⟨⟩ ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ ⟨_, hx₁⟩ hjump
    have hreset : x₂ ∈ ({x₁} : Set ℝ) := hjump.2.2.1
    rw [Set.mem_singleton_iff] at hreset
    exact ⟨trivial, hreset ▸ hx₁⟩

/-- Whenever `initSet ⊆ Set.univ ×ˢ Set.Icc T_min T_max`, `thermostatAutomaton` is safe for the
temperature band `Set.univ ×ˢ Set.Icc T_min T_max`. -/
theorem isSafeFor_thermostatAutomaton {initSet : Set (Bool × ℝ)} {T_min T_on T_off T_max : ℝ}
    (hinit : initSet ⊆ Set.univ ×ˢ Set.Icc T_min T_max) :
    (thermostatAutomaton initSet T_min T_on T_off T_max).IsSafeFor
      (Set.univ ×ˢ Set.Icc T_min T_max) :=
  (isInductiveInvariant_thermostatAutomaton hinit).isSafeFor Set.Subset.rfl

/-- Out-of-range unreachability for the hysteresis thermostat: whenever
`initSet ⊆ Set.univ ×ˢ Set.Icc T_min T_max`, `(false, T_max + 1)` is unreachable in
`thermostatAutomaton initSet T_min T_on T_off T_max`. -/
theorem not_mem_reachableSet_thermostatAutomaton_add_one {initSet : Set (Bool × ℝ)}
    {T_min T_on T_off T_max : ℝ} (hinit : initSet ⊆ Set.univ ×ˢ Set.Icc T_min T_max) :
    (false, T_max + 1) ∉ (thermostatAutomaton initSet T_min T_on T_off T_max).reachableSet := by
  intro hmem
  have hband := isSafeFor_thermostatAutomaton hinit hmem
  linarith [hband.2.2]

/-- Non-tautology witness for `IsSafeFor`: when `T_min ≤ T_max`, the full-band hysteresis thermostat
`thermostatAutomaton (Set.univ ×ˢ Set.Icc T_min T_max) T_min T_on T_off T_max` is safe for
`Set.univ ×ˢ Set.Icc T_min T_max` yet not safe for `∅`. -/
theorem not_isSafeFor_thermostatAutomaton_empty {T_min T_on T_off T_max : ℝ} (h : T_min ≤ T_max) :
    ¬ (thermostatAutomaton (Set.univ ×ˢ Set.Icc T_min T_max) T_min T_on T_off T_max).IsSafeFor ∅ :=
  fun hSafe ↦ hSafe (a := (false, T_min)) ((thermostatAutomaton
    (Set.univ ×ˢ Set.Icc T_min T_max) T_min T_on T_off T_max).subset_reachableSet_initSet
    ⟨trivial, le_rfl, h⟩)

/-- Non-tautology witness for `IsInductiveInvariant`: when `T_min ≤ T_max`, the empty set is not an
inductive hybrid invariant of the full-band hysteresis thermostat. -/
theorem not_isInductiveInvariant_thermostatAutomaton_empty {T_min T_on T_off T_max : ℝ}
    (h : T_min ≤ T_max) :
    ¬ (thermostatAutomaton (Set.univ ×ˢ Set.Icc T_min T_max) T_min T_on T_off T_max
      ).IsInductiveInvariant ∅ :=
  fun hInv ↦ hInv.initSet_subset (a := (false, T_min)) ⟨trivial, le_rfl, h⟩

/-- Non-tautology witness for `IsForwardSimulation`: `Eq` is not a forward simulation between two
full-band hysteresis thermostats on disjoint temperature bands `[0, 4]` and `[10, 14]`. -/
theorem not_isForwardSimulation_thermostatAutomaton_eq :
    ¬ HybridAutomaton.IsForwardSimulation
      (thermostatAutomaton (Set.univ ×ˢ Set.Icc 0 4) 0 1 2 4)
      (thermostatAutomaton (Set.univ ×ˢ Set.Icc 10 14) 10 11 12 14) Eq := by
  intro hSim
  have h0 : (false, (0 : ℝ)) ∈ (thermostatAutomaton (Set.univ ×ˢ Set.Icc 0 4) 0 1 2 4).initSet :=
    ⟨trivial, le_rfl, by norm_num⟩
  rcases hSim.1 (false, 0) h0 with ⟨s₂, hs₂, hEq⟩
  subst hEq
  linarith [hs₂.2.1]

/-- Existential non-tautology witness for `IsForwardSimulation` on `Bool × ℝ`. -/
theorem exists_not_isForwardSimulation_thermostatAutomaton :
    ∃ R : (Bool × ℝ) → (Bool × ℝ) → Prop,
      ¬ HybridAutomaton.IsForwardSimulation
        (thermostatAutomaton (Set.univ ×ˢ Set.Icc 0 4) 0 1 2 4)
        (thermostatAutomaton (Set.univ ×ˢ Set.Icc 10 14) 10 11 12 14) R :=
  ⟨Eq, not_isForwardSimulation_thermostatAutomaton_eq⟩

/-- Non-tautology witness for `IsBisimulation`: `Eq` is not a hybrid bisimulation between full-band
thermostats on `[0, 4]` and `[10, 14]`. -/
theorem not_isBisimulation_thermostatAutomaton_eq :
    ¬ HybridAutomaton.IsBisimulation
      (thermostatAutomaton (Set.univ ×ˢ Set.Icc 0 4) 0 1 2 4)
      (thermostatAutomaton (Set.univ ×ˢ Set.Icc 10 14) 10 11 12 14) Eq :=
  fun hBisim ↦ not_isForwardSimulation_thermostatAutomaton_eq hBisim.1

/-- Non-tautology witness for `HasSemigroupFlows` on `HybridAutomaton Bool Unit ℝ`: an automaton
with constant non-identity flow map `fun _ _ _ ↦ 1` does not have continuous semigroup mode flows.
-/
theorem exists_not_hasSemigroupFlows :
    ∃ A : HybridAutomaton Bool Unit ℝ, ¬ A.HasSemigroupFlows := by
  refine ⟨HybridAutomaton.mk ∅ (fun _ ↦ Set.univ) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ ∅)
    (fun _ _ _ x ↦ {x}), fun hA ↦ ?_⟩
  have h0 : (1 : ℝ) = 0 := (hA false).map_zero 0
  norm_num at h0

/-- Active reachable trajectory witness: starting from `(false, 20)` in
`thermostatAutomaton (Set.univ ×ˢ Set.Icc 18 22) 18 19 21 22`, cooling for `1` unit to `(false, 19)`
within `[18, ∞)`, switching on the heater to `(true, 19)` within `(-∞, 22]`, and heating for `2`
units reaches `(true, 21)`. -/
theorem mem_reachableSet_thermostatAutomaton_heating :
    (true, (21 : ℝ)) ∈
      (thermostatAutomaton (Set.univ ×ˢ Set.Icc 18 22) 18 19 21 22).reachableSet := by
  let init18 : Set (Bool × ℝ) := Set.univ ×ˢ Set.Icc 18 22
  have h0 : (false, (20 : ℝ)) ∈ (thermostatAutomaton init18 18 19 21 22).initSet :=
    ⟨trivial, by norm_num, by norm_num⟩
  have hf1 : (thermostatAutomaton init18 18 19 21 22).FlowStep false 1 20 19 := by
    refine ⟨by norm_num, ?_, fun s hs ↦ ?_⟩
    · simp only [thermostatAutomaton_flowMap, Bool.false_eq_true, ↓reduceIte]; norm_num
    · simp only [thermostatAutomaton_flowMap, thermostatAutomaton_invSet, Bool.false_eq_true,
        ↓reduceIte, Set.mem_Ici]
      linarith [hs.2]
  have hj : (thermostatAutomaton init18 18 19 21 22).JumpStep () (false, 19) (true, 19) := by
    simp only [HybridAutomaton.jumpStep_iff, thermostatAutomaton_invSet,
      thermostatAutomaton_guardSet, thermostatAutomaton_resetMap]
    norm_num
  have hf2 : (thermostatAutomaton init18 18 19 21 22).FlowStep true 2 19 21 := by
    refine ⟨by norm_num, ?_, fun s hs ↦ ?_⟩
    · simp only [thermostatAutomaton_flowMap, ↓reduceIte]; norm_num
    · simp only [thermostatAutomaton_flowMap, thermostatAutomaton_invSet, ↓reduceIte, Set.mem_Iic]
      linarith [hs.2]
  exact ⟨(false, 20), h0, (hf1.reachableFrom.trans hj.reachableFrom).trans hf2.reachableFrom⟩

end

end PaperLib.Dynamics
end
