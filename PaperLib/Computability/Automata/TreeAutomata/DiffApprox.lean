module

public import PaperLib.Computability.Automata.TreeAutomata.Basic

/-!
# Reachability, Multi-Valued States, and Disequality Over-Approximation for Tree Automata

This module develops state reachability (`Reachable`), multi-valued states (`IsMultiValued`),
reachable-state restriction (`restrictReachable`), and the minimal sound disequality
over-approximation (`DiffApprox`) on bottom-up deterministic tree automata over arbitrary
multi-sorted languages `FirstOrder.MSLanguage`, together with inductive rule-based
characterizations (`ReachableInd`, `MultiValuedInd`) suitable for finite-state encodings.

## Main definitions

- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.Reachable`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.ReachableInd`: semantic and inductive
  characterizations of reachable states.
- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.IsMultiValued`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.MultiValuedInd`: semantic and inductive
  characterizations of states recognizing at least two distinct ground terms.
- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.DiffApprox`: exact minimal sound
  over-approximation of term disequality on states.
- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.restrictReachable`,
  `PaperLib.FirstOrder.MSLanguage.RelTreeAutomaton.restrictReachable`: restriction of a
  (relational) tree automaton to its reachable states.

## Main results

- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.reachable_iff_reachableInd`: equivalence of
  semantic and inductive reachability.
- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.isMultiValued_iff_multiValuedInd`: equivalence of
  semantic and inductive multi-valuedness.
- `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.diffApprox_iff`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.diffApprox_of_ne`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.diffApprox_minimal`,
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.diffApprox_reindex_iff`: characterization,
  soundness, minimality, and state-relabelling invariance of `DiffApprox`.
- `PaperLib.FirstOrder.MSLanguage.RelTreeAutomaton.herbrandRel_restrictReachable`: restriction
  to reachable states preserves the recognized Herbrand interpretation identically.

## References

- F. Gécseg and M. Steinby, *Tree Automata*, Akadémiai Kiadó, Budapest (1984), arXiv:1509.06233.
- B. Kafle and J. P. Gallagher, *Horn clause verification with convex polyhedral abstraction and
  tree automata-based refinement*, Comput. Lang. Syst. Struct. 47 (2017), 2–18,
  doi:10.1016/j.cl.2015.11.001.

## Tags

tree automata, reachability, multi-valued states, disequality abstraction, herbrand models
-/

public section

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder
open _root_.FirstOrder.MSLanguage hiding Equiv

universe u v w w₁ w₂

section DiffApprox

variable {S : Type w} {L : MSLanguage.{u, v, w} S} {Q : S → Type w₁} {Q' : S → Type w₂}

namespace TreeAutomaton

/-- A state `q : Q s` is reachable in `A` if it recognizes at least one ground term. -/
@[expose] def Reachable (A : TreeAutomaton L Q) {s : S} (q : Q s) : Prop :=
  ∃ t : GroundTerm L s, A.run t = q

/-- Definitional unfolding of `TreeAutomaton.Reachable`. -/
lemma reachable_def (A : TreeAutomaton L Q) {s : S} (q : Q s) :
    A.Reachable q = ∃ t : GroundTerm L s, A.run t = q := rfl

/-- Characterization of `TreeAutomaton.Reachable`. -/
@[grind =] lemma reachable_iff (A : TreeAutomaton L Q) {s : S} {q : Q s} :
    A.Reachable q ↔ ∃ t : GroundTerm L s, A.run t = q := Iff.rfl

/-- Every run state `A.run t` is reachable. -/
lemma reachable_run (A : TreeAutomaton L Q) {s : S} (t : GroundTerm L s) :
    A.Reachable (A.run t) := ⟨t, rfl⟩

/-- Reachability is closed under every transition rule. -/
lemma reachable_delta (A : TreeAutomaton L Q) {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) {qs : ∀ i : Fin n, Q (σ i)} (hqs : ∀ i, A.Reachable (qs i)) :
    A.Reachable (A.delta f qs) := by
  choose ts hts using hqs
  refine ⟨MSTerm.func f ts, ?_⟩
  simp only [run_func]
  congr 1
  funext i
  exact hts i

/-- Reachability is preserved and reflected by state relabelling. -/
lemma reachable_reindex_iff (A : TreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s)
    {s : S} (q : Q s) :
    (A.reindex π).Reachable (π s q) ↔ A.Reachable q := by
  simp only [reachable_iff, run_reindex, EmbeddingLike.apply_eq_iff_eq]

/-- Inductive (rule-based) characterization of reachable states. -/
inductive ReachableInd (A : TreeAutomaton L Q) : ∀ {s : S}, Q s → Prop
  /-- A transition applied to inductively reachable argument states yields a reachable state. -/
  | step {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
      (qs : ∀ i : Fin n, Q (σ i)) (hqs : ∀ i, ReachableInd A (qs i)) :
      ReachableInd A (A.delta f qs)

/-- Semantic reachability coincides with the inductive rule-based reachability predicate. -/
theorem reachable_iff_reachableInd (A : TreeAutomaton L Q) {s : S} (q : Q s) :
    A.Reachable q ↔ A.ReachableInd q := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t with
    | var a => exact a.elim
    | func f ts ih => exact ReachableInd.step f (fun i ↦ A.run (ts i)) ih
  · intro h
    induction h with
    | step f qs _ ih => exact A.reachable_delta f ih

/-- A state `q : Q s` is multi-valued if it recognizes at least two distinct ground terms. -/
@[expose] def IsMultiValued (A : TreeAutomaton L Q) {s : S} (q : Q s) : Prop :=
  ∃ t₁ t₂ : GroundTerm L s, t₁ ≠ t₂ ∧ A.run t₁ = q ∧ A.run t₂ = q

/-- Definitional unfolding of `TreeAutomaton.IsMultiValued`. -/
lemma isMultiValued_def (A : TreeAutomaton L Q) {s : S} (q : Q s) :
    A.IsMultiValued q = ∃ t₁ t₂ : GroundTerm L s, t₁ ≠ t₂ ∧ A.run t₁ = q ∧ A.run t₂ = q := rfl

/-- Characterization of `TreeAutomaton.IsMultiValued`. -/
@[grind =] lemma isMultiValued_iff (A : TreeAutomaton L Q) {s : S} {q : Q s} :
    A.IsMultiValued q ↔ ∃ t₁ t₂ : GroundTerm L s, t₁ ≠ t₂ ∧ A.run t₁ = q ∧ A.run t₂ = q := Iff.rfl

/-- Every multi-valued state is reachable. -/
lemma IsMultiValued.reachable {A : TreeAutomaton L Q} {s : S} {q : Q s}
    (h : A.IsMultiValued q) : A.Reachable q := by
  rcases h with ⟨t₁, _, _, ht₁, _⟩
  exact ⟨t₁, ht₁⟩

/-- Multi-valuedness is preserved and reflected by state relabelling. -/
lemma isMultiValued_reindex_iff (A : TreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s)
    {s : S} (q : Q s) :
    (A.reindex π).IsMultiValued (π s q) ↔ A.IsMultiValued q := by
  simp only [isMultiValued_iff, run_reindex, EmbeddingLike.apply_eq_iff_eq]

/-- Inductive (rule-based) characterization of multi-valued states: either two distinct reachable
transitions collide on the same target state, or a reachable transition propagates a multi-valued
argument state. -/
inductive MultiValuedInd (A : TreeAutomaton L Q) : ∀ {s : S}, Q s → Prop
  /-- Collision of two distinct reachable transition instances evaluating to the same state. -/
  | collide {n₁ n₂ : ℕ} {σ₁ : Fin n₁ → S} {σ₂ : Fin n₂ → S} {s : S}
      (f₁ : L.Functions n₁ σ₁ s) (f₂ : L.Functions n₂ σ₂ s)
      (qs₁ : ∀ i : Fin n₁, Q (σ₁ i)) (qs₂ : ∀ i : Fin n₂, Q (σ₂ i))
      (hreach₁ : ∀ i, A.Reachable (qs₁ i)) (hreach₂ : ∀ i, A.Reachable (qs₂ i))
      (heq : A.delta f₁ qs₁ = A.delta f₂ qs₂)
      (hne : (⟨n₁, σ₁, f₁, qs₁⟩ :
        Σ (n : ℕ) (σ : Fin n → S), L.Functions n σ s × (∀ i : Fin n, Q (σ i))) ≠
        ⟨n₂, σ₂, f₂, qs₂⟩) :
      MultiValuedInd A (A.delta f₁ qs₁)
  /-- Propagation of multi-valuedness through any reachable transition argument. -/
  | prop {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
      (qs : ∀ i : Fin n, Q (σ i)) (hreach : ∀ i, A.Reachable (qs i))
      (i₀ : Fin n) (hmulti : MultiValuedInd A (qs i₀)) :
      MultiValuedInd A (A.delta f qs)

private lemma isMultiValued_of_multiValuedInd (A : TreeAutomaton L Q) {s : S} {q : Q s}
    (h : A.MultiValuedInd q) : A.IsMultiValued q := by
  induction h with
  | collide f₁ f₂ qs₁ qs₂ hreach₁ hreach₂ heq hne =>
    choose ts₁ hts₁ using hreach₁
    choose ts₂ hts₂ using hreach₂
    refine ⟨MSTerm.func f₁ ts₁, MSTerm.func f₂ ts₂, ?_, ?_, ?_⟩
    · intro hterm
      cases hterm
      apply hne
      have hqeq : qs₁ = qs₂ := funext fun i ↦ (hts₁ i).symm.trans (hts₂ i)
      cases hqeq
      rfl
    · simp only [run_func]
      congr 1
      funext i
      exact hts₁ i
    · simp only [run_func]
      rw [heq]
      congr 1
      funext i
      exact hts₂ i
  | @prop n σ s' f qs hreach i₀ _ ih =>
    classical
    choose ts hts using hreach
    rcases ih with ⟨u₁, u₂, hune, hu₁, hu₂⟩
    let ts₁ : ∀ i : Fin n, GroundTerm L (σ i) := fun i ↦
      if h : i = i₀ then h ▸ u₁ else ts i
    let ts₂ : ∀ i : Fin n, GroundTerm L (σ i) := fun i ↦
      if h : i = i₀ then h ▸ u₂ else ts i
    refine ⟨MSTerm.func f ts₁, MSTerm.func f ts₂, ?_, ?_, ?_⟩
    · intro hterm
      injection hterm with _ _ _ _ hts_eq
      have heq_i0 := congr_fun hts_eq i₀
      simp only [ts₁, ts₂, ↓reduceDIte] at heq_i0
      exact hune heq_i0
    · simp only [run_func]
      congr 1
      funext i
      by_cases h : i = i₀
      · subst h
        simp only [ts₁, ↓reduceDIte, hu₁]
      · simp only [ts₁, h, ↓reduceDIte, hts i]
    · simp only [run_func]
      congr 1
      funext i
      by_cases h : i = i₀
      · subst h
        simp only [ts₂, ↓reduceDIte, hu₂]
      · simp only [ts₂, h, ↓reduceDIte, hts i]

private lemma multiValuedInd_of_ne_run_eq (A : TreeAutomaton L Q) {s : S}
    (t₁ : GroundTerm L s) :
    ∀ t₂ : GroundTerm L s, t₁ ≠ t₂ → A.run t₁ = A.run t₂ → A.MultiValuedInd (A.run t₁) := by
  induction t₁ with
  | var a => exact a.elim
  | @func n₁ σ₁ s₁ f₁ ts₁ ih =>
    intro t₂ hne hrun
    cases t₂ with
    | var a => exact a.elim
    | @func n₂ σ₂ _ f₂ ts₂ =>
      simp only [run_func] at hrun ⊢
      let qs₁ : ∀ i : Fin n₁, Q (σ₁ i) := fun i ↦ A.run (ts₁ i)
      let qs₂ : ∀ i : Fin n₂, Q (σ₂ i) := fun i ↦ A.run (ts₂ i)
      by_cases hsig : (⟨n₁, σ₁, f₁, qs₁⟩ :
          Σ (n : ℕ) (σ : Fin n → S), L.Functions n σ s₁ × (∀ i : Fin n, Q (σ i))) =
          ⟨n₂, σ₂, f₂, qs₂⟩
      · have hn : n₁ = n₂ := congrArg Sigma.fst hsig
        subst hn
        have hrest : (⟨σ₁, (f₁, qs₁)⟩ :
            Σ (σ : Fin n₁ → S), L.Functions n₁ σ s₁ × (∀ i : Fin n₁, Q (σ i))) =
            ⟨σ₂, (f₂, qs₂)⟩ := by
          injection hsig
        have hσ : σ₁ = σ₂ := congrArg Sigma.fst hrest
        subst hσ
        have hpair : (f₁, qs₁) = (f₂, qs₂) := by
          injection hrest
        have hf : f₁ = f₂ := congrArg Prod.fst hpair
        subst hf
        have hqs : qs₁ = qs₂ := congrArg Prod.snd hpair
        have hex : ∃ i₀, ts₁ i₀ ≠ ts₂ i₀ := by
          by_contra hall
          push Not at hall
          exact hne (congrArg (MSTerm.func f₁) (funext hall))
        rcases hex with ⟨i₀, hi₀⟩
        have hrun_i0 : A.run (ts₁ i₀) = A.run (ts₂ i₀) := congr_fun hqs i₀
        exact MultiValuedInd.prop f₁ qs₁ (fun i ↦ A.reachable_run (ts₁ i)) i₀
          (ih i₀ (ts₂ i₀) hi₀ hrun_i0)
      · exact MultiValuedInd.collide f₁ f₂ qs₁ qs₂
          (fun i ↦ A.reachable_run (ts₁ i)) (fun i ↦ A.reachable_run (ts₂ i)) hrun hsig

/-- Semantic multi-valuedness coincides with the inductive collision/propagation predicate. -/
theorem isMultiValued_iff_multiValuedInd (A : TreeAutomaton L Q) {s : S} (q : Q s) :
    A.IsMultiValued q ↔ A.MultiValuedInd q := by
  constructor
  · rintro ⟨t₁, t₂, hne, rfl, ht₂⟩
    exact A.multiValuedInd_of_ne_run_eq t₁ t₂ hne ht₂.symm
  · exact A.isMultiValued_of_multiValuedInd

/-- Exact semantic disequality over-approximation `diffApprox`: holds of `(q₁, q₂)` iff there
exist two distinct ground terms `t₁ ≠ t₂` recognized by `q₁` and `q₂`, respectively. -/
@[expose] def DiffApprox (A : TreeAutomaton L Q) {s : S} (q₁ q₂ : Q s) : Prop :=
  ∃ t₁ t₂ : GroundTerm L s, t₁ ≠ t₂ ∧ A.run t₁ = q₁ ∧ A.run t₂ = q₂

/-- Definitional unfolding of `TreeAutomaton.DiffApprox`. -/
lemma diffApprox_def (A : TreeAutomaton L Q) {s : S} (q₁ q₂ : Q s) :
    A.DiffApprox q₁ q₂ = ∃ t₁ t₂ : GroundTerm L s, t₁ ≠ t₂ ∧ A.run t₁ = q₁ ∧ A.run t₂ = q₂ := rfl

/-- Characterization of `DiffApprox`: either `q₁ ≠ q₂` and both states are reachable, or `q₁ = q₂`
and the state is multi-valued. -/
theorem diffApprox_iff (A : TreeAutomaton L Q) {s : S} (q₁ q₂ : Q s) :
    A.DiffApprox q₁ q₂ ↔
      (q₁ ≠ q₂ ∧ A.Reachable q₁ ∧ A.Reachable q₂) ∨ (q₁ = q₂ ∧ A.IsMultiValued q₁) := by
  constructor
  · rintro ⟨t₁, t₂, hne, ht₁, ht₂⟩
    by_cases hq : q₁ = q₂
    · right
      exact ⟨hq, t₁, t₂, hne, ht₁, ht₂.trans hq.symm⟩
    · left
      exact ⟨hq, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  · rintro (⟨hq, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ | ⟨rfl, t₁, t₂, hne, ht₁, ht₂⟩)
    · refine ⟨t₁, t₂, ?_, ht₁, ht₂⟩
      intro heq
      exact hq (ht₁.symm.trans (congrArg A.run heq |>.trans ht₂))
    · exact ⟨t₁, t₂, hne, ht₁, ht₂⟩

/-- Soundness: distinct ground terms always map to a `DiffApprox`-related pair of states. -/
theorem diffApprox_of_ne (A : TreeAutomaton L Q) {s : S} {t₁ t₂ : GroundTerm L s} (hne : t₁ ≠ t₂) :
    A.DiffApprox (A.run t₁) (A.run t₂) :=
  ⟨t₁, t₂, hne, rfl, rfl⟩

/-- Minimality: `A.DiffApprox` is contained in every sound over-approximation of term disequality
on `Q s`. -/
theorem diffApprox_minimal (A : TreeAutomaton L Q) {s : S} (D : Q s → Q s → Prop)
    (hD : ∀ t₁ t₂ : GroundTerm L s, t₁ ≠ t₂ → D (A.run t₁) (A.run t₂))
    {q₁ q₂ : Q s} (h : A.DiffApprox q₁ q₂) : D q₁ q₂ := by
  rcases h with ⟨t₁, t₂, hne, rfl, rfl⟩
  exact hD t₁ t₂ hne

/-- Symmetry of `DiffApprox`. -/
theorem DiffApprox.symm {A : TreeAutomaton L Q} {s : S} {q₁ q₂ : Q s}
    (h : A.DiffApprox q₁ q₂) : A.DiffApprox q₂ q₁ := by
  rcases h with ⟨t₁, t₂, hne, ht₁, ht₂⟩
  exact ⟨t₂, t₁, hne.symm, ht₂, ht₁⟩

/-- `DiffApprox` is invariant under state relabelling. -/
@[simp, grind =] theorem diffApprox_reindex_iff (A : TreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s)
    {s : S} (q₁ q₂ : Q s) :
    (A.reindex π).DiffApprox (π s q₁) (π s q₂) ↔ A.DiffApprox q₁ q₂ := by
  simp only [DiffApprox, run_reindex, EmbeddingLike.apply_eq_iff_eq]

/-- Restriction of a bottom-up DTA `A` to its reachable state subtypes
`{q : Q s // A.Reachable q}`. -/
@[expose] def restrictReachable (A : TreeAutomaton L Q) :
    TreeAutomaton L (fun s ↦ {q : Q s // A.Reachable q}) where
  delta f qs := ⟨A.delta f (fun i ↦ (qs i).1), A.reachable_delta f (fun i ↦ (qs i).2)⟩

/-- Runs of `A.restrictReachable` agree with `A.run` on underlying states. -/
@[simp, grind =] theorem run_restrictReachable_val (A : TreeAutomaton L Q) {s : S}
    (t : GroundTerm L s) :
    (A.restrictReachable.run t).1 = A.run t := by
  induction t with
  | var a => exact a.elim
  | func f ts ih =>
    simp only [restrictReachable, run_func]
    congr 1
    funext i
    exact ih i

/-- Every state of `A.restrictReachable` is reachable. -/
theorem reachable_restrictReachable (A : TreeAutomaton L Q) {s : S}
    (q : {q : Q s // A.Reachable q}) : A.restrictReachable.Reachable q := by
  rcases q with ⟨q, t, rfl⟩
  refine ⟨t, ?_⟩
  ext
  exact A.run_restrictReachable_val t

end TreeAutomaton

namespace RelTreeAutomaton

/-- Restriction of a relational tree automaton to its reachable states. -/
@[expose] def restrictReachable (A : RelTreeAutomaton L Q) :
    RelTreeAutomaton L (fun s ↦ {q : Q s // A.toAutomaton.Reachable q}) where
  toAutomaton := A.toAutomaton.restrictReachable
  rel R := {qs | (fun i ↦ (qs i).1) ∈ A.rel R}

/-- Restricting a relational tree automaton to reachable states preserves its recognized Herbrand
interpretation identically. -/
@[simp, grind =] theorem herbrandRel_restrictReachable (A : RelTreeAutomaton L Q)
    {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) :
    A.restrictReachable.herbrandRel R = A.herbrandRel R := by
  ext ts
  simp only [mem_herbrandRel_iff, restrictReachable, TreeAutomaton.run_restrictReachable_val,
    Set.mem_ofPred_eq]

end RelTreeAutomaton

end DiffApprox

end PaperLib.FirstOrder.MSLanguage
