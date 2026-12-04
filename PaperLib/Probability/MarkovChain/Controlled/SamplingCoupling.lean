module

public import PaperLib.Probability.MarkovChain.Controlled.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Billingsley-Style Sampling Coupling for Controlled Markov Chains

This module constructs the Billingsley-style row-wise i.i.d. transition array coupling for a
discrete-time controlled Markov chain `(X, a)` with transition matrices `M : A → S → S → ℝ` on a
probability space `(Ω, mΩ, P)` with finite state space `S` and finite action space `A`:

1. **Auxiliary product space (`ProbabilityTheory.CMCCoupledIndex`,
   `ProbabilityTheory.CMCCoupledFiber`, `ProbabilityTheory.CMCCoupledSample`,
   `ProbabilityTheory.cmcCoupledFiberMeasure`, `ProbabilityTheory.cmcCoupledMeasure`)**:
   infinite product space `Measure.infinitePi` indexing initial draws `(X 0, a 0)`, row-wise
   i.i.d. state transition draws from `M l s`, and conditional step-`(i + 1)` action draws.
2. **Recursive coupled process and row-wise array (`ProbabilityTheory.cmcCoupledPrefix`,
   `ProbabilityTheory.cmcCoupledPair`, `ProbabilityTheory.cmcCoupledState`,
   `ProbabilityTheory.cmcCoupledAction`, `ProbabilityTheory.cmcCoupledArray`)**: recursive
   coupling reading the `τ`-th entry of the `(s, l)`-row upon the `(τ + 1)`-st visit to `(s, l)`,
   together with measurability.
3. **Finite-cylinder representation (`ProbabilityTheory.cmcPathPrefix`,
   `ProbabilityTheory.cmcPathVisitCount`, `ProbabilityTheory.cmcCoupledStateIndex`,
   `ProbabilityTheory.cmcCoupledActionIndex`, `ProbabilityTheory.cmcCoupledPathFinset`,
   `ProbabilityTheory.cmcCoupledPathSet`, `ProbabilityTheory.cmcCoupledPathFinset_card`,
   `ProbabilityTheory.cmcCoupled_historyEvent_eq_pi`)**: expressing each coupled finite-history
   cylinder as a finite product cylinder on `1 + 2 * n` pairwise distinct coordinates.

## Main declarations

* `ProbabilityTheory.CMCCoupledIndex`, `ProbabilityTheory.CMCCoupledFiber`,
  `ProbabilityTheory.CMCCoupledSample`, `ProbabilityTheory.cmcCoupledFiberMeasure`,
  `ProbabilityTheory.cmcCoupledMeasure`.
* `ProbabilityTheory.cmcCoupledPrefix`, `ProbabilityTheory.cmcCoupledPair`,
  `ProbabilityTheory.cmcCoupledState`, `ProbabilityTheory.cmcCoupledAction`,
  `ProbabilityTheory.cmcCoupledArray`.
* `ProbabilityTheory.measurable_cmcCoupledPair`, `ProbabilityTheory.measurable_cmcCoupledState`,
  `ProbabilityTheory.measurable_cmcCoupledAction`, `ProbabilityTheory.measurable_cmcCoupledArray`.
* `ProbabilityTheory.cmcPathPrefix`, `ProbabilityTheory.cmcPathVisitCount`,
  `ProbabilityTheory.cmcCoupledStateIndex`, `ProbabilityTheory.cmcCoupledActionIndex`,
  `ProbabilityTheory.cmcCoupledPathFinset`, `ProbabilityTheory.cmcCoupledPathSet`,
  `ProbabilityTheory.cmcCoupledPathFinset_card`,
  `ProbabilityTheory.cmcCoupled_historyEvent_eq_pi`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory MeasurableSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

universe u

section AuxiliaryProductSpace

/-- Index set for the Billingsley-style auxiliary product space underlying the row-wise i.i.d.
transition array coupling of a controlled Markov chain:
* `Sum.inl ()`: initial state-action pair `(X 0, a 0) ∈ S × A`;
* `Sum.inr (Sum.inl ((s, l), τ))`: `τ`-th i.i.d. next-state draw from the row `M l s`;
* `Sum.inr (Sum.inr ⟨i, (h, s_next)⟩)`: conditional step-`(i + 1)` action draw given prefix
  history `h : Fin (i + 1) → S × A` and next state `s_next : S`. -/
abbrev CMCCoupledIndex (S A : Type u) : Type u :=
  Unit ⊕ ((S × A) × ℕ) ⊕ (Σ i : ℕ, (Fin (i + 1) → S × A) × S)

/-- Coordinate fiber type over `idx : CMCCoupledIndex S A`: `S × A` at `Sum.inl _`, next-state
type `S` at `Sum.inr (Sum.inl _)`, and action type `A` at `Sum.inr (Sum.inr _)`. -/
abbrev CMCCoupledFiber (S A : Type u) : CMCCoupledIndex S A → Type u
  | Sum.inl _ => S × A
  | Sum.inr (Sum.inl _) => S
  | Sum.inr (Sum.inr _) => A

/-- Sample space `∀ idx : CMCCoupledIndex S A, CMCCoupledFiber S A idx` of the Billingsley-style
auxiliary product construction. -/
abbrev CMCCoupledSample (S A : Type u) : Type u :=
  ∀ idx : CMCCoupledIndex S A, CMCCoupledFiber S A idx

noncomputable instance instDecidableEqCMCCoupledIndex {S A : Type u} :
    DecidableEq (CMCCoupledIndex S A) := by
  classical exact inferInstance

instance instMeasurableSpaceCMCCoupledFiber {S A : Type u}
    [MeasurableSpace S] [MeasurableSpace A] :
    ∀ idx : CMCCoupledIndex S A, MeasurableSpace (CMCCoupledFiber S A idx)
  | Sum.inl _ => inferInstance
  | Sum.inr (Sum.inl _) => inferInstance
  | Sum.inr (Sum.inr _) => inferInstance

instance instMeasurableSingletonClassCMCCoupledFiber {S A : Type u}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    ∀ idx : CMCCoupledIndex S A, MeasurableSingletonClass (CMCCoupledFiber S A idx)
  | Sum.inl _ => inferInstance
  | Sum.inr (Sum.inl _) => inferInstance
  | Sum.inr (Sum.inr _) => inferInstance

variable {Ω : Type*} {S A : Type u} [MeasurableSpace Ω]
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Coordinate probability measure on `CMCCoupledFiber S A idx` induced by `(X, a, M, P)`:
initial joint law at `Sum.inl ()`, discrete transition row `M l s` at
`Sum.inr (Sum.inl ((s, l), τ))`, and conditional step-`(i + 1)` action law at
`Sum.inr (Sum.inr ⟨i, (h, s_next)⟩)`. -/
noncomputable def cmcCoupledFiberMeasure
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (idx : CMCCoupledIndex S A) : Measure (CMCCoupledFiber S A idx) := by
  classical
  exact match idx with
  | Sum.inl _ =>
    if h0 : AEMeasurable (fun ω ↦ (X 0 ω, a 0 ω)) P then
      P.map (fun ω ↦ (X 0 ω, a 0 ω))
    else
      Measure.dirac (X 0 (nonempty_of_isProbabilityMeasure P).some,
        a 0 (nonempty_of_isProbabilityMeasure P).some)
  | Sum.inr (Sum.inl ((s, l), _τ)) =>
    if hM : (∀ t : S, 0 ≤ M l s t) ∧ ∑ t : S, M l s t = 1 then
      (PMF.ofFintype (fun t : S ↦ ENNReal.ofReal (M l s t)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hM.1 t), hM.2,
          ENNReal.ofReal_one])).toMeasure
    else
      Measure.dirac s
  | Sum.inr (Sum.inr ⟨i, (h, s_next)⟩) =>
    let E : Set Ω := cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next}
    let E_act : A → Set Ω := fun l ↦
      cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next ∧ a (i + 1) ω = l}
    if h_sum : ∑ l : A, ENNReal.ofReal (P.real (E_act l) / P.real E) = 1 then
      (PMF.ofFintype (fun l : A ↦ ENNReal.ofReal (P.real (E_act l) / P.real E))
        h_sum).toMeasure
    else
      Measure.dirac (a 0 (nonempty_of_isProbabilityMeasure P).some)

instance instIsProbabilityMeasureCMCCoupledFiberMeasure
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (idx : CMCCoupledIndex S A) :
    IsProbabilityMeasure (cmcCoupledFiberMeasure X a M P idx) := by
  rcases idx with ⟨⟩ | ⟨⟨s, l⟩, τ⟩ | ⟨i, ⟨h, s_next⟩⟩ <;>
    dsimp only [cmcCoupledFiberMeasure] <;> split_ifs with hcond
  · exact (Measure.isProbabilityMeasure_map_iff hcond).2 inferInstance
  · exact Measure.dirac.isProbabilityMeasure
  · exact PMF.toMeasure.isProbabilityMeasure _
  · exact Measure.dirac.isProbabilityMeasure
  · exact PMF.toMeasure.isProbabilityMeasure _
  · exact Measure.dirac.isProbabilityMeasure

omit [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
/-- Initial coordinate fiber measure at `Sum.inl ()` when `(X 0, a 0)` is measurable. -/
lemma cmcCoupledFiberMeasure_inl_eq
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX0 : Measurable (X 0)) (ha0 : Measurable (a 0)) :
    cmcCoupledFiberMeasure X a M P (Sum.inl ()) = P.map (fun ω ↦ (X 0 ω, a 0 ω)) := by
  dsimp only [cmcCoupledFiberMeasure]
  exact dite_eq_left (hX0.prodMk ha0).aemeasurable

omit [MeasurableSingletonClass A] in
/-- Singleton measure on a state-transition coordinate `Sum.inr (Sum.inl ((s, l), τ))`. -/
lemma cmcCoupledFiberMeasure_state_singleton
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] {l : A}
    (hM : IsStochasticMatrix (Matrix.of fun s' t ↦ M l s' t)) (s t : S) (τ : ℕ) :
    cmcCoupledFiberMeasure X a M P (Sum.inr (Sum.inl ((s, l), τ))) {t} =
      ENNReal.ofReal (M l s t) := by
  have hrow : (∀ t' : S, 0 ≤ M l s t') ∧ ∑ t' : S, M l s t' = 1 := ⟨hM.nonneg s, hM.row_sum s⟩
  dsimp only [cmcCoupledFiberMeasure]
  rw [dite_eq_left hrow, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t),
    PMF.ofFintype_apply]

omit [MeasurableSingletonClass A] in
/-- Real singleton probability on a state-transition coordinate `Sum.inr (Sum.inl ((s, l), τ))`. -/
lemma cmcCoupledFiberMeasure_state_measureReal
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] {l : A}
    (hM : IsStochasticMatrix (Matrix.of fun s' t ↦ M l s' t)) (s t : S) (τ : ℕ) :
    (cmcCoupledFiberMeasure X a M P (Sum.inr (Sum.inl ((s, l), τ)))).real {t} = M l s t := by
  rw [Measure.real, cmcCoupledFiberMeasure_state_singleton X a M P hM s t τ]
  exact ENNReal.toReal_ofReal (hM.nonneg s t)

/-- Singleton measure on a conditional action coordinate `Sum.inr (Sum.inr ⟨i, (h, s_next)⟩)`
when `cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next}` has positive `P`-measure. -/
lemma cmcCoupledFiberMeasure_action_singleton
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ j, Measurable (X j)) (ha : ∀ j, Measurable (a j))
    (i : ℕ) (h : Fin (i + 1) → S × A) (s_next : S) (l : A)
    (hpos : 0 < P.real (cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next})) :
    cmcCoupledFiberMeasure X a M P (Sum.inr (Sum.inr ⟨i, (h, s_next)⟩)) {l} =
      ENNReal.ofReal
        (P.real (cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next ∧ a (i + 1) ω = l}) /
          P.real (cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next})) := by
  let E : Set Ω := cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next}
  let E_act : A → Set Ω := fun l' ↦
    cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next ∧ a (i + 1) ω = l'}
  have h_union : E = ⋃ l' : A, E_act l' := by
    ext ω; simp only [E, E_act, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨a (i + 1) ω, h1, h2, rfl⟩, fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  have h_meas : ∀ l' : A, MeasurableSet (E_act l') := fun l' ↦
    (measurableSet_cmcHistoryEvent X a hX ha i h).inter
      ((hX (i + 1) (measurableSet_singleton s_next)).inter
        (ha (i + 1) (measurableSet_singleton l')))
  have h_disj : Pairwise (Disjoint on E_act) := fun l₁ l₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro ω h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)
  have h_real_sum : P.real E = ∑ l' : A, P.real (E_act l') := by
    rw [h_union]; simp_rw [← setIntegral_one_eq_measureReal]
    exact integral_iUnion_fintype h_meas h_disj (fun _ ↦ (integrable_const (1 : ℝ)).integrableOn)
  have h_sum : ∑ l' : A, ENNReal.ofReal (P.real (E_act l') / P.real E) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg),
      ← Finset.sum_div, ← h_real_sum, div_self hpos.ne', ENNReal.ofReal_one]
  dsimp only [cmcCoupledFiberMeasure]
  rw [dite_eq_left h_sum, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton l),
    PMF.ofFintype_apply]

/-- Real singleton probability on a conditional action coordinate
`Sum.inr (Sum.inr ⟨i, (h, s_next)⟩)` when the conditioning event has positive `P`-measure. -/
lemma cmcCoupledFiberMeasure_action_measureReal
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ j, Measurable (X j)) (ha : ∀ j, Measurable (a j))
    (i : ℕ) (h : Fin (i + 1) → S × A) (s_next : S) (l : A)
    (hpos : 0 < P.real (cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next})) :
    (cmcCoupledFiberMeasure X a M P (Sum.inr (Sum.inr ⟨i, (h, s_next)⟩))).real {l} =
      P.real (cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next ∧ a (i + 1) ω = l}) /
        P.real (cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next}) := by
  rw [Measure.real, cmcCoupledFiberMeasure_action_singleton X a M P hX ha i h s_next l hpos,
    ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg measureReal_nonneg)]

omit [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
/-- On a zero-probability conditioning event, `cmcCoupledFiberMeasure` at
`Sum.inr (Sum.inr ⟨i, (h, s_next)⟩)` reduces to `Measure.dirac (a 0 ω₀)`. -/
lemma cmcCoupledFiberMeasure_action_eq_dirac_of_zero
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (i : ℕ) (h : Fin (i + 1) → S × A) (s_next : S)
    (hzero : P.real (cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next}) = 0) :
    cmcCoupledFiberMeasure X a M P (Sum.inr (Sum.inr ⟨i, (h, s_next)⟩)) =
      Measure.dirac (a 0 (nonempty_of_isProbabilityMeasure P).some) := by
  have hne : ∑ l : A, ENNReal.ofReal
      (P.real (cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next ∧ a (i + 1) ω = l}) /
        P.real (cmcHistoryEvent X a i h ∩ {ω | X (i + 1) ω = s_next})) ≠ 1 := by
    simp [hzero]
  dsimp only [cmcCoupledFiberMeasure]
  exact dite_eq_right hne

/-- Infinite product probability measure on `CMCCoupledSample S A` coupling the initial pair
`(X 0, a 0)`, independent rows of transition draws `M l s`, and conditional action draws. -/
noncomputable def cmcCoupledMeasure
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] : Measure (CMCCoupledSample S A) :=
  Measure.infinitePi (cmcCoupledFiberMeasure X a M P)

omit [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
/-- Definitional formula for `cmcCoupledMeasure`. -/
lemma cmcCoupledMeasure_def
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    cmcCoupledMeasure X a M P = Measure.infinitePi (cmcCoupledFiberMeasure X a M P) := rfl

instance instIsProbabilityMeasureCMCCoupledMeasure
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsProbabilityMeasure (cmcCoupledMeasure X a M P) := by
  rw [cmcCoupledMeasure_def]; infer_instance

end AuxiliaryProductSpace

section CoupledProcess

variable {Ω : Type*} {S A : Type u} [MeasurableSpace Ω]

/-- Recursive finite-horizon state-action prefix trajectory `Fin (i + 1) → S × A` constructed on
`CMCCoupledSample S A` by reading the next unused entry of the `(s, l)` transition row and the
corresponding conditional action coordinate at each step. -/
noncomputable def cmcCoupledPrefix
    (_X : ℕ → Ω → S) (_a : ℕ → Ω → A) (_M : A → S → S → ℝ) (_P : Measure Ω) :
    (i : ℕ) → CMCCoupledSample S A → (Fin (i + 1) → S × A)
  | 0, ω => fun _ ↦ ω (Sum.inl ())
  | i + 1, ω => by
    classical
    let prev := cmcCoupledPrefix _X _a _M _P i ω
    let p := prev ⟨i, Nat.lt_succ_self i⟩
    let τ := ∑ j : Fin i, if prev ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = p then 1 else 0
    let s_next := ω (Sum.inr (Sum.inl (p, τ)))
    exact Fin.snoc prev (s_next, ω (Sum.inr (Sum.inr ⟨i, (prev, s_next)⟩)))

/-- Recursive state-action trajectory `(X̃ i ω, ã i ω)` on `CMCCoupledSample S A`. -/
noncomputable def cmcCoupledPair
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (i : ℕ) (ω : CMCCoupledSample S A) : S × A :=
  cmcCoupledPrefix X a M P i ω ⟨i, Nat.lt_succ_self i⟩

/-- Coupled state process `X̃ : ℕ → CMCCoupledSample S A → S`. -/
noncomputable def cmcCoupledState
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (i : ℕ) (ω : CMCCoupledSample S A) : S :=
  (cmcCoupledPair X a M P i ω).1

/-- Coupled action process `ã : ℕ → CMCCoupledSample S A → A`. -/
noncomputable def cmcCoupledAction
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (i : ℕ) (ω : CMCCoupledSample S A) : A :=
  (cmcCoupledPair X a M P i ω).2

/-- Independent row-wise next-state array `Y_{s, l, τ}(ω) = ω (Sum.inr (Sum.inl ((s, l), τ)))`. -/
def cmcCoupledArray
    (_X : ℕ → Ω → S) (_a : ℕ → Ω → A) (_M : A → S → S → ℝ) (_P : Measure Ω)
    (s : S) (l : A) (τ : ℕ) (ω : CMCCoupledSample S A) : S :=
  ω (Sum.inr (Sum.inl ((s, l), τ)))

/-- Time-0 value of `cmcCoupledPrefix`. -/
lemma cmcCoupledPrefix_zero
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (ω : CMCCoupledSample S A) :
    cmcCoupledPrefix X a M P 0 ω = fun _ ↦ ω (Sum.inl ()) := rfl

/-- One-step `Fin.snoc` recurrence for `cmcCoupledPrefix` at step `i + 1`. -/
lemma cmcCoupledPrefix_succ
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (i : ℕ) (ω : CMCCoupledSample S A) :
    cmcCoupledPrefix X a M P (i + 1) ω =
      Fin.snoc (α := fun _ ↦ S × A) (cmcCoupledPrefix X a M P i ω)
        (cmcCoupledPair X a M P (i + 1) ω) := by
  funext j
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 j.2) with hj | hj
  · have hj_eq : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
    rw [hj_eq, Fin.snoc_castSucc]
    dsimp only [cmcCoupledPrefix]
    rw [Fin.snoc_castSucc]
  · have hj_eq : j = Fin.last (i + 1) := Fin.ext hj
    rw [hj_eq, Fin.snoc_last]
    rfl

/-- Coordinate evaluation of `cmcCoupledPrefix`: entry `j` of the length-`(i + 1)` prefix equals
`cmcCoupledPair X a M P j.1 ω`. -/
@[simp, grind =] lemma cmcCoupledPrefix_apply
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (i : ℕ) (ω : CMCCoupledSample S A) (j : Fin (i + 1)) :
    cmcCoupledPrefix X a M P i ω j = cmcCoupledPair X a M P j.1 ω := by
  induction i with
  | zero =>
    have hj : j = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
    subst hj; rfl
  | succ i ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 j.2) with hj | hj
    · have hj_eq : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
      rw [hj_eq]; dsimp only [cmcCoupledPrefix]
      rw [Fin.snoc_castSucc]; exact ih ⟨j.1, hj⟩
    · have hj_eq : j = ⟨i + 1, Nat.lt_succ_self (i + 1)⟩ := Fin.ext hj
      subst hj_eq; rfl

/-- Definitional formula for `cmcCoupledState`. -/
lemma cmcCoupledState_def (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (i : ℕ) (ω : CMCCoupledSample S A) :
    cmcCoupledState X a M P i ω = (cmcCoupledPair X a M P i ω).1 := rfl

/-- Definitional formula for `cmcCoupledAction`. -/
lemma cmcCoupledAction_def (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (i : ℕ) (ω : CMCCoupledSample S A) :
    cmcCoupledAction X a M P i ω = (cmcCoupledPair X a M P i ω).2 := rfl

/-- Definitional formula for `cmcCoupledArray`. -/
lemma cmcCoupledArray_def (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (s : S) (l : A) (τ : ℕ) (ω : CMCCoupledSample S A) :
    cmcCoupledArray X a M P s l τ ω = ω (Sum.inr (Sum.inl ((s, l), τ))) := rfl

/-- Evaluation formula for `cmcCoupledArray`. -/
@[simp, grind =] lemma cmcCoupledArray_apply
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (s : S) (l : A) (τ : ℕ) (ω : CMCCoupledSample S A) :
    cmcCoupledArray X a M P s l τ ω = ω (Sum.inr (Sum.inl ((s, l), τ))) := rfl

/-- Time-0 value of `cmcCoupledPair`. -/
@[simp, grind =] lemma cmcCoupledPair_zero
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (ω : CMCCoupledSample S A) :
    cmcCoupledPair X a M P 0 ω = ω (Sum.inl ()) := rfl

/-- Time-0 value of `cmcCoupledState`. -/
@[simp, grind =] lemma cmcCoupledState_zero
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (ω : CMCCoupledSample S A) :
    cmcCoupledState X a M P 0 ω = (ω (Sum.inl ())).1 := rfl

/-- Time-0 value of `cmcCoupledAction`. -/
@[simp, grind =] lemma cmcCoupledAction_zero
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (ω : CMCCoupledSample S A) :
    cmcCoupledAction X a M P 0 ω = (ω (Sum.inl ())).2 := rfl

/-- One-step recurrence for `cmcCoupledPair` at step `i + 1`. -/
lemma cmcCoupledPair_succ (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (i : ℕ) (ω : CMCCoupledSample S A) :
    cmcCoupledPair X a M P (i + 1) ω =
      let p := cmcCoupledPair X a M P i ω
      let τ := cmcVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) p.1 p.2 i ω
      let s_next := ω (Sum.inr (Sum.inl (p, τ)))
      let h : Fin (i + 1) → S × A := fun j ↦ cmcCoupledPair X a M P j.1 ω
      (s_next, ω (Sum.inr (Sum.inr ⟨i, (h, s_next)⟩))) := by
  classical
  have h_prev : cmcCoupledPrefix X a M P i ω = fun j : Fin (i + 1) ↦ cmcCoupledPair X a M P j.1 ω :=
    funext (cmcCoupledPrefix_apply X a M P i ω)
  have h_tau : (∑ j : Fin i, if cmcCoupledPair X a M P j.1 ω = cmcCoupledPair X a M P i ω
      then 1 else 0) =
      cmcVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P)
        (cmcCoupledPair X a M P i ω).1 (cmcCoupledPair X a M P i ω).2 i ω := by
    rw [cmcVisitCount_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ if_congr Prod.ext_iff rfl rfl
  dsimp only [cmcCoupledPair, cmcCoupledPrefix]
  change Fin.snoc (α := fun _ ↦ S × A) (cmcCoupledPrefix X a M P i ω) _ (Fin.last (i + 1)) = _
  rw [Fin.snoc_last, h_prev]
  dsimp only
  rw [h_tau]
  rfl

/-- One-step recurrence for `cmcCoupledState` at step `i + 1`. -/
lemma cmcCoupledState_succ (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (i : ℕ) (ω : CMCCoupledSample S A) :
    cmcCoupledState X a M P (i + 1) ω =
      let p := cmcCoupledPair X a M P i ω
      let τ := cmcVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) p.1 p.2 i ω
      ω (Sum.inr (Sum.inl (p, τ))) := by
  rw [cmcCoupledState_def, cmcCoupledPair_succ]

/-- One-step recurrence for `cmcCoupledAction` at step `i + 1`. -/
lemma cmcCoupledAction_succ (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (i : ℕ) (ω : CMCCoupledSample S A) :
    cmcCoupledAction X a M P (i + 1) ω =
      let s_next := cmcCoupledState X a M P (i + 1) ω
      let h : Fin (i + 1) → S × A := fun j ↦ cmcCoupledPair X a M P j.1 ω
      ω (Sum.inr (Sum.inr ⟨i, (h, s_next)⟩)) := by
  rw [cmcCoupledAction_def, cmcCoupledPair_succ, cmcCoupledState_succ]

private lemma measurable_comp_countable {Ω' ι β : Type*} [MeasurableSpace Ω']
    [Countable ι] [MeasurableSpace β]
    {f : Ω' → ι} (hf : ∀ u, MeasurableSet {ω | f ω = u})
    {g : ι → Ω' → β} (hg : ∀ u, Measurable (g u)) :
    Measurable (fun ω ↦ g (f ω) ω) := by
  intro s hs
  have h_eq : (fun ω ↦ g (f ω) ω) ⁻¹' s = ⋃ u : ι, {ω | f ω = u} ∩ g u ⁻¹' s := by ext ω; simp
  rw [h_eq]
  exact MeasurableSet.iUnion fun u ↦ (hf u).inter (hg u hs)

private lemma measurableSet_prod_eq_singleton {Ω' α β : Type*} [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : Ω' → α} (hf : Measurable f) {g : Ω' → β} (hg : Measurable g) (u : α × β) :
    MeasurableSet {ω | (f ω, g ω) = u} := by
  have h_eq : {ω | (f ω, g ω) = u} = f ⁻¹' {u.1} ∩ g ⁻¹' {u.2} := by
    ext ω; simp [Prod.ext_iff]
  rw [h_eq]
  exact (hf (measurableSet_singleton u.1)).inter (hg (measurableSet_singleton u.2))

private lemma measurableSet_eq_of_finite {Ω' α : Type*} [MeasurableSpace Ω']
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {f g : Ω' → α} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | f ω = g ω} := by
  rcases nonempty_fintype α with ⟨_⟩
  have h_eq : {ω | f ω = g ω} = ⋃ x : α, f ⁻¹' {x} ∩ g ⁻¹' {x} := by ext ω; simp [eq_comm]
  rw [h_eq]
  exact MeasurableSet.iUnion fun x ↦
    (hf (measurableSet_singleton x)).inter (hg (measurableSet_singleton x))

private lemma measurable_cmcCoupledPrefix
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω) (i : ℕ) :
    Measurable (cmcCoupledPrefix X a M P i) := by
  classical
  induction i with
  | zero => exact measurable_pi_iff.2 fun _ ↦ measurable_pi_apply (Sum.inl ())
  | succ i ih =>
    let prev := cmcCoupledPrefix X a M P i
    let p : CMCCoupledSample S A → S × A := fun ω ↦ prev ω ⟨i, Nat.lt_succ_self i⟩
    have hp : Measurable p := (measurable_pi_apply _).comp ih
    let τ : CMCCoupledSample S A → ℕ := fun ω ↦
      ∑ j : Fin i, if prev ω ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = p ω then 1 else 0
    have hτ : Measurable τ := Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_eq_of_finite ((measurable_pi_apply _).comp ih) hp)
        measurable_const measurable_const
    let s_next : CMCCoupledSample S A → S := fun ω ↦ ω (Sum.inr (Sum.inl (p ω, τ ω)))
    have hs_next : Measurable s_next := measurable_comp_countable
      (g := fun (u : (S × A) × ℕ) (ω : CMCCoupledSample S A) ↦ ω (Sum.inr (Sum.inl u)))
      (measurableSet_prod_eq_singleton hp hτ) (fun u ↦ measurable_pi_apply (Sum.inr (Sum.inl u)))
    let a_next : CMCCoupledSample S A → A :=
      fun ω ↦ ω (Sum.inr (Sum.inr ⟨i, (prev ω, s_next ω)⟩))
    have ha_next : Measurable a_next := measurable_comp_countable
      (g := fun (u : (Fin (i + 1) → S × A) × S) (ω : CMCCoupledSample S A) ↦
        ω (Sum.inr (Sum.inr ⟨i, u⟩)))
      (measurableSet_prod_eq_singleton ih hs_next)
      (fun u ↦ measurable_pi_apply
        (Sum.inr (Sum.inr (⟨i, u⟩ : Σ k : ℕ, (Fin (k + 1) → S × A) × S))))
    refine measurable_pi_iff.2 fun j ↦ Fin.lastCases (motive := fun j ↦
        Measurable (fun ω ↦ cmcCoupledPrefix X a M P (i + 1) ω j)) ?_ (fun j' ↦ ?_) j
    · have h_fun : (fun ω ↦ cmcCoupledPrefix X a M P (i + 1) ω (Fin.last (i + 1))) =
          fun ω ↦ (s_next ω, a_next ω) := funext fun ω ↦ by
        dsimp only [cmcCoupledPrefix, prev, p, τ, s_next, a_next]
        exact Fin.snoc_last (α := fun _ ↦ S × A) _ _
      rw [h_fun]
      exact hs_next.prodMk ha_next
    · have h_fun : (fun ω ↦ cmcCoupledPrefix X a M P (i + 1) ω j'.castSucc) =
          fun ω ↦ prev ω j' := funext fun ω ↦ by
        dsimp only [cmcCoupledPrefix, prev]
        exact Fin.snoc_castSucc (α := fun _ ↦ S × A) _ _ j'
      rw [h_fun]
      exact (measurable_pi_apply j').comp ih

/-- Measurability of `cmcCoupledPair X a M P i` on `CMCCoupledSample S A`. -/
lemma measurable_cmcCoupledPair
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω) (i : ℕ) :
    Measurable (cmcCoupledPair X a M P i) :=
  (measurable_pi_apply _).comp (measurable_cmcCoupledPrefix X a M P i)

/-- Measurability of `cmcCoupledState X a M P i` on `CMCCoupledSample S A`. -/
lemma measurable_cmcCoupledState
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω) (i : ℕ) :
    Measurable (cmcCoupledState X a M P i) :=
  measurable_fst.comp (measurable_cmcCoupledPair X a M P i)

/-- Measurability of `cmcCoupledAction X a M P i` on `CMCCoupledSample S A`. -/
lemma measurable_cmcCoupledAction
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω) (i : ℕ) :
    Measurable (cmcCoupledAction X a M P i) :=
  measurable_snd.comp (measurable_cmcCoupledPair X a M P i)

/-- Measurability of `cmcCoupledArray X a M P s l τ` on `CMCCoupledSample S A`. -/
lemma measurable_cmcCoupledArray [MeasurableSpace S] [MeasurableSpace A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (s : S) (l : A) (τ : ℕ) :
    Measurable (cmcCoupledArray X a M P s l τ) :=
  measurable_pi_apply (Sum.inr (Sum.inl ((s, l), τ)))

end CoupledProcess

section FiniteCylinderRepresentation

/-- Prefix restriction of a finite trajectory `w : Fin (n + 1) → S × A` to steps `0, ..., k`. -/
@[reducible] def cmcPathPrefix {S A : Type u} {n : ℕ}
    (w : Fin (n + 1) → S × A) (k : ℕ) (hk : k ≤ n) : Fin (k + 1) → S × A :=
  fun j ↦ w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ hk)⟩

/-- Evaluation formula for `cmcPathPrefix`. -/
lemma cmcPathPrefix_apply {S A : Type u} {n : ℕ}
    (w : Fin (n + 1) → S × A) (k : ℕ) (hk : k ≤ n) (j : Fin (k + 1)) :
    cmcPathPrefix w k hk j = w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ hk)⟩ := rfl

/-- Number of prior visits to `w k` among steps `j < k` along `w : Fin (n + 1) → S × A`. -/
noncomputable def cmcPathVisitCount {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) (k : ℕ) (hk : k ≤ n) : ℕ := by
  classical
  exact ∑ j : Fin k, if w ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.2 hk)⟩ =
    w ⟨k, Nat.lt_succ_of_le hk⟩ then 1 else 0

/-- Definitional formula for `cmcPathVisitCount`. -/
lemma cmcPathVisitCount_def {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) (k : ℕ) (hk : k ≤ n) :
    cmcPathVisitCount w k hk = by
      classical
      exact ∑ j : Fin k, if w ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.2 hk)⟩ =
        w ⟨k, Nat.lt_succ_of_le hk⟩ then 1 else 0 := rfl

/-- Next-state coordinate index in `CMCCoupledIndex S A` queried at step `k` along path `w`. -/
@[reducible] noncomputable def cmcCoupledStateIndex {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) (k : Fin n) : CMCCoupledIndex S A :=
  Sum.inr (Sum.inl (w ⟨k.1, Nat.lt_succ_of_lt k.2⟩,
    cmcPathVisitCount w k.1 (Nat.le_of_lt k.2)))

/-- Definitional formula for `cmcCoupledStateIndex`. -/
lemma cmcCoupledStateIndex_def {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) (k : Fin n) :
    cmcCoupledStateIndex w k =
      Sum.inr (Sum.inl (w ⟨k.1, Nat.lt_succ_of_lt k.2⟩,
        cmcPathVisitCount w k.1 (Nat.le_of_lt k.2))) := rfl

/-- Next-action coordinate index in `CMCCoupledIndex S A` queried at step `k` along path `w`. -/
@[reducible] def cmcCoupledActionIndex {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) (k : Fin n) : CMCCoupledIndex S A :=
  Sum.inr (Sum.inr ⟨k.1, (cmcPathPrefix w k.1 (Nat.le_of_lt k.2),
    (w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).1)⟩)

/-- Definitional formula for `cmcCoupledActionIndex`. -/
lemma cmcCoupledActionIndex_def {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) (k : Fin n) :
    cmcCoupledActionIndex w k =
      Sum.inr (Sum.inr ⟨k.1, (cmcPathPrefix w k.1 (Nat.le_of_lt k.2),
        (w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).1)⟩) := rfl

/-- Strict monotonicity of `cmcPathVisitCount` between two times `k₁ < k₂` visiting the same
state-action pair along `w`. -/
lemma cmcPathVisitCount_lt_of_lt {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) {k₁ k₂ : ℕ} (hk₁₂ : k₁ < k₂) (hk₂ : k₂ ≤ n)
    (hw : w ⟨k₁, Nat.lt_succ_of_lt (hk₁₂.trans_le hk₂)⟩ = w ⟨k₂, Nat.lt_succ_of_le hk₂⟩) :
    cmcPathVisitCount w k₁ (hk₁₂.le.trans hk₂) < cmcPathVisitCount w k₂ hk₂ := by
  classical
  dsimp only [cmcPathVisitCount]
  let f₁ : Fin k₁ → ℕ := fun j ↦
    if w ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.2 (hk₁₂.le.trans hk₂))⟩ =
      w ⟨k₁, Nat.lt_succ_of_lt (hk₁₂.trans_le hk₂)⟩ then 1 else 0
  let f₂ : Fin k₂ → ℕ := fun j ↦
    if w ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.2 hk₂)⟩ =
      w ⟨k₂, Nat.lt_succ_of_le hk₂⟩ then 1 else 0
  let ι : Fin k₁ → Fin k₂ := Fin.castLE hk₁₂.le
  let j₀ : Fin k₂ := ⟨k₁, hk₁₂⟩
  have hj₀ : j₀ ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j hj ↦ Nat.ne_of_lt j.2 (congrArg Fin.val hj)
  have h_eq : (∑ j : Fin k₁, f₁ j) = ∑ j ∈ Finset.univ.image ι, f₂ j := by
    rw [Finset.sum_image (f := f₂) (g := ι)
      (fun a _ b _ hab ↦ by simpa [ι] using hab)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [f₁, f₂, ι, Fin.val_castLE, hw]
  have h_lt : (∑ j ∈ Finset.univ.image ι, f₂ j) <
      ∑ j ∈ insert j₀ (Finset.univ.image ι), f₂ j := by
    rw [Finset.sum_insert hj₀]
    have hf₂_j₀ : f₂ j₀ = 1 := by simp [f₂, j₀, hw]
    omega
  exact h_eq ▸ (h_lt.trans_le (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)))

/-- Injectivity of the state-transition coordinate index `k ↦ cmcCoupledStateIndex w k`. -/
lemma cmcCoupledStateIndex_injective {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) :
    Function.Injective (cmcCoupledStateIndex w) := by
  intro k₁ k₂ heq
  dsimp only [cmcCoupledStateIndex] at heq
  have hpair : w ⟨k₁.1, Nat.lt_succ_of_lt k₁.2⟩ = w ⟨k₂.1, Nat.lt_succ_of_lt k₂.2⟩ ∧
      cmcPathVisitCount w k₁.1 (Nat.le_of_lt k₁.2) =
        cmcPathVisitCount w k₂.1 (Nat.le_of_lt k₂.2) := by
    simpa [Prod.ext_iff] using heq
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq_val | hgt
  · exact absurd hpair.2 (Nat.ne_of_lt
      (cmcPathVisitCount_lt_of_lt w hlt (Nat.le_of_lt k₂.2) hpair.1))
  · exact Fin.ext heq_val
  · exact absurd hpair.2.symm (Nat.ne_of_lt
      (cmcPathVisitCount_lt_of_lt w hgt (Nat.le_of_lt k₁.2) hpair.1.symm))

/-- Injectivity of the conditional action coordinate index `k ↦ cmcCoupledActionIndex w k`. -/
lemma cmcCoupledActionIndex_injective {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) :
    Function.Injective (cmcCoupledActionIndex w) := by
  intro k₁ k₂ heq
  dsimp only [cmcCoupledActionIndex] at heq
  have hsig : (⟨k₁.1, (cmcPathPrefix w k₁.1 (Nat.le_of_lt k₁.2),
      (w ⟨k₁.1 + 1, Nat.succ_lt_succ k₁.2⟩).1)⟩ :
      Σ i : ℕ, (Fin (i + 1) → S × A) × S) =
      ⟨k₂.1, (cmcPathPrefix w k₂.1 (Nat.le_of_lt k₂.2),
      (w ⟨k₂.1 + 1, Nat.succ_lt_succ k₂.2⟩).1)⟩ :=
    Sum.inr.inj (Sum.inr.inj heq)
  exact Fin.ext (congrArg Sigma.fst hsig)

/-- Finite set of `1 + 2 * n` coordinates in `CMCCoupledIndex S A` determining a path `w` of
horizon `n`. -/
noncomputable def cmcCoupledPathFinset {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) : Finset (CMCCoupledIndex S A) :=
  insert (Sum.inl ())
    (Finset.univ.image (cmcCoupledStateIndex w) ∪
      Finset.univ.image (cmcCoupledActionIndex w))

/-- Definitional formula for `cmcCoupledPathFinset`. -/
lemma cmcCoupledPathFinset_def {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) :
    cmcCoupledPathFinset w =
      insert (Sum.inl ())
        (Finset.univ.image (cmcCoupledStateIndex w) ∪
          Finset.univ.image (cmcCoupledActionIndex w)) := rfl

/-- Target fiber sets on `CMCCoupledIndex S A` for a path `w : Fin (n + 1) → S × A`. -/
noncomputable def cmcCoupledPathSet {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) :
    (idx : CMCCoupledIndex S A) → Set (CMCCoupledFiber S A idx) := by
  classical
  exact fun idx ↦ match idx with
  | Sum.inl _ => {w 0}
  | Sum.inr (Sum.inl (p, τ)) =>
    if h : ∃ k : Fin n, w ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = p ∧
        cmcPathVisitCount w k.1 (Nat.le_of_lt k.2) = τ then
      {(w ⟨h.choose.1 + 1, Nat.succ_lt_succ h.choose.2⟩).1}
    else
      Set.univ
  | Sum.inr (Sum.inr ⟨i, _⟩) =>
    if hi : i < n then {(w ⟨i + 1, Nat.succ_lt_succ hi⟩).2} else Set.univ

/-- The coordinate finset `cmcCoupledPathFinset w` has exact cardinality `1 + 2 * n` (all
coordinates are pairwise distinct). -/
theorem cmcCoupledPathFinset_card {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) :
    (cmcCoupledPathFinset w).card = 1 + 2 * n := by
  have hnotmem : Sum.inl () ∉
      Finset.univ.image (cmcCoupledStateIndex w) ∪
        Finset.univ.image (cmcCoupledActionIndex w) := by
    simp [cmcCoupledStateIndex, cmcCoupledActionIndex]
  have hdisj : Disjoint (Finset.univ.image (cmcCoupledStateIndex w))
      (Finset.univ.image (cmcCoupledActionIndex w)) := by
    rw [Finset.disjoint_left]
    simp [cmcCoupledStateIndex, cmcCoupledActionIndex]
  rw [cmcCoupledPathFinset, Finset.card_insert_of_notMem hnotmem,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (cmcCoupledStateIndex_injective w),
    Finset.card_image_of_injective _ (cmcCoupledActionIndex_injective w),
    Finset.card_fin]
  omega

/-- Every coordinate fiber set `cmcCoupledPathSet w idx` is measurable. -/
lemma measurableSet_cmcCoupledPathSet {S A : Type u}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {n : ℕ} (w : Fin (n + 1) → S × A) (idx : CMCCoupledIndex S A) :
    MeasurableSet (cmcCoupledPathSet w idx) := by
  rcases idx with ⟨⟩ | ⟨p, τ⟩ | ⟨i, _⟩
  · exact measurableSet_singleton _
  · dsimp only [cmcCoupledPathSet]; split_ifs <;> simp
  · dsimp only [cmcCoupledPathSet]; split_ifs <;> simp

/-- Fiber set of `cmcCoupledPathSet w` at the initial coordinate `Sum.inl ()`. -/
@[simp, grind =] lemma cmcCoupledPathSet_inl {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) :
    cmcCoupledPathSet w (Sum.inl ()) = {w 0} := rfl

/-- Fiber set of `cmcCoupledPathSet w` at the step-`k` state-transition coordinate
`cmcCoupledStateIndex w k`. -/
lemma cmcCoupledPathSet_stateIndex {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) (k : Fin n) :
    cmcCoupledPathSet w (cmcCoupledStateIndex w k) =
      {(w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).1} := by
  classical
  have hex : ∃ k' : Fin n, w ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩ = w ⟨k.1, Nat.lt_succ_of_lt k.2⟩ ∧
      cmcPathVisitCount w k'.1 (Nat.le_of_lt k'.2) =
        cmcPathVisitCount w k.1 (Nat.le_of_lt k.2) := ⟨k, rfl, rfl⟩
  dsimp only [cmcCoupledStateIndex, cmcCoupledPathSet]
  rw [dite_eq_left hex]
  have hk_eq : hex.choose = k := cmcCoupledStateIndex_injective w (by
    dsimp only [cmcCoupledStateIndex]
    rw [hex.choose_spec.1, hex.choose_spec.2])
  have hidx : (⟨hex.choose.1 + 1, Nat.succ_lt_succ hex.choose.2⟩ : Fin (n + 1)) =
      ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ := Fin.ext (by simp [hk_eq])
  rw [hidx]

/-- Fiber set of `cmcCoupledPathSet w` at the step-`k` conditional action coordinate
`cmcCoupledActionIndex w k`. -/
lemma cmcCoupledPathSet_actionIndex {S A : Type u}
    {n : ℕ} (w : Fin (n + 1) → S × A) (k : Fin n) :
    cmcCoupledPathSet w (cmcCoupledActionIndex w k) =
      {(w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).2} := by
  classical
  dsimp only [cmcCoupledActionIndex, cmcCoupledPathSet]
  exact dite_eq_left k.2

/-- Agreement between the empirical visit count of the coupled process along a prefix matching `w`
and the path-deterministic count `cmcPathVisitCount w m hm`. -/
lemma cmcVisitCount_cmcCoupled_eq_pathVisitCount {Ω : Type*} {S A : Type u}
    [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    {n : ℕ} (w : Fin (n + 1) → S × A) (ω : CMCCoupledSample S A)
    (m : ℕ) (hm : m ≤ n)
    (hle : ∀ j : ℕ, (hj : j ≤ m) →
      cmcCoupledPair X a M P j ω = w ⟨j, Nat.lt_succ_of_le (hj.trans hm)⟩) :
    cmcVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P)
      (cmcCoupledPair X a M P m ω).1 (cmcCoupledPair X a M P m ω).2 m ω =
      cmcPathVisitCount w m hm := by
  classical
  rw [cmcVisitCount_def, cmcPathVisitCount, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_pair := hle j.1 (Nat.le_of_lt j.2)
  have hm_pair := hle m le_rfl
  simp only [cmcCoupledState_def, cmcCoupledAction_def, ← Prod.ext_iff, hj_pair, hm_pair]

private lemma cmcCoupledPair_succ_eq_of_le {Ω : Type*} {S A : Type u} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    {n : ℕ} (w : Fin (n + 1) → S × A) (ω : CMCCoupledSample S A) (k : Fin n)
    (hle : ∀ j : ℕ, (hj : j ≤ k.1) →
      cmcCoupledPair X a M P j ω = w ⟨j, Nat.lt_succ_of_le (hj.trans (Nat.le_of_lt k.2))⟩)
    (hs_eq : ω (cmcCoupledStateIndex w k) = (w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).1) :
    cmcCoupledPair X a M P (k.1 + 1) ω =
      (ω (cmcCoupledStateIndex w k), ω (cmcCoupledActionIndex w k)) := by
  have hk_pair := hle k.1 le_rfl
  have htau := cmcVisitCount_cmcCoupled_eq_pathVisitCount X a M P w ω k.1 (Nat.le_of_lt k.2) hle
  have hh_eq : (fun j : Fin (k.1 + 1) ↦ cmcCoupledPair X a M P j.1 ω) =
      cmcPathPrefix w k.1 (Nat.le_of_lt k.2) :=
    funext fun j ↦ hle j.1 (Nat.lt_succ_iff.1 j.2)
  rw [cmcCoupledPair_succ]
  dsimp only
  rw [htau, hk_pair]
  change (ω (cmcCoupledStateIndex w k),
    ω (Sum.inr (Sum.inr ⟨k.1, (fun j : Fin (k.1 + 1) ↦ cmcCoupledPair X a M P j.1 ω,
      ω (cmcCoupledStateIndex w k))⟩))) = _
  rw [hh_eq, hs_eq]

/-- Exact finite-cylinder characterization of `cmcHistoryEvent` for the coupled process
`(cmcCoupledState X a M P, cmcCoupledAction X a M P)` on `CMCCoupledSample S A`. -/
theorem cmcCoupled_historyEvent_eq_pi {Ω : Type*} {S A : Type u} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (n : ℕ) (w : Fin (n + 1) → S × A) :
    cmcHistoryEvent (cmcCoupledState X a M P) (cmcCoupledAction X a M P) n w =
      (cmcCoupledPathFinset w : Set (CMCCoupledIndex S A)).pi (cmcCoupledPathSet w) := by
  ext ω
  simp only [mem_cmcHistoryEvent_iff, cmcCoupledState_def, cmcCoupledAction_def, Prod.mk.eta,
    Set.mem_pi, Finset.mem_coe, cmcCoupledPathFinset, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hω
    have hfst : ∀ k : Fin n,
        ω (cmcCoupledStateIndex w k) = (w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).1 := by
      intro k
      have hk_pair := hω ⟨k.1, Nat.lt_succ_of_lt k.2⟩
      have htau := cmcVisitCount_cmcCoupled_eq_pathVisitCount X a M P w ω k.1 (Nat.le_of_lt k.2)
        (fun j hj ↦ hω ⟨j, Nat.lt_succ_of_le (hj.trans (Nat.le_of_lt k.2))⟩)
      have h1 := congrArg Prod.fst (hω ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
      rw [cmcCoupledPair_succ] at h1
      dsimp only at h1
      rwa [htau, hk_pair] at h1
    intro idx hidx
    rcases hidx with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [cmcCoupledPathSet_inl, Set.mem_singleton_iff]
      simpa using hω 0
    · rw [cmcCoupledPathSet_stateIndex]; exact hfst k
    · rw [cmcCoupledPathSet_actionIndex]
      have hsucc := cmcCoupledPair_succ_eq_of_le X a M P w ω k
        (fun j hj ↦ hω ⟨j, Nat.lt_succ_of_le (hj.trans (Nat.le_of_lt k.2))⟩) (hfst k)
      exact (congrArg Prod.snd hsucc).symm.trans
        (congrArg Prod.snd (hω ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))
  · intro hpi ⟨m, hm⟩
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero =>
        have h0 := hpi (Sum.inl ()) (Or.inl rfl)
        rw [cmcCoupledPathSet_inl, Set.mem_singleton_iff] at h0
        simpa using h0
      | succ m =>
        have hm' : m < n := Nat.lt_of_succ_lt_succ hm
        let k : Fin n := ⟨m, hm'⟩
        have hs_mem : ω (cmcCoupledStateIndex w k) = (w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).1 := by
          have h1 := hpi (cmcCoupledStateIndex w k) (Or.inr (Or.inl ⟨k, rfl⟩))
          rwa [cmcCoupledPathSet_stateIndex] at h1
        have ha_mem : ω (cmcCoupledActionIndex w k) = (w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).2 := by
          have h1 := hpi (cmcCoupledActionIndex w k) (Or.inr (Or.inr ⟨k, rfl⟩))
          rwa [cmcCoupledPathSet_actionIndex] at h1
        have hsucc := cmcCoupledPair_succ_eq_of_le X a M P w ω k
          (fun j hj ↦ ih j (Nat.lt_succ_of_le hj) _) hs_mem
        exact hsucc.trans (Prod.ext hs_mem ha_mem)

end FiniteCylinderRepresentation

end ProbabilityTheory
