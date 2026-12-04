module

public import Mathlib.Computability.NFA
public import Mathlib.Computability.RegularExpressions

import Mathlib.Data.Fintype.Option

/-!
# Kleene Regularity Closure via Explicit NFA Constructions

This module proves closure of regular languages (`Language.IsRegular`) over arbitrary alphabets
under the Kleene operations and deduces regularity of every `RegularExpression`:

1. Regularity of the empty language `0`, the unit language `1 = {[]}`, and every 1-letter
   singleton language `{[a]}`.
2. Explicit concatenation automaton `DFA.mulNFA M₁ M₂` on `σ₁ ⊕ σ₂` with
   `(M₁.mulNFA M₂).accepts = M₁.accepts * M₂.accepts` and `Language.IsRegular.mul`.
3. Explicit Kleene-star automaton `DFA.kstarNFA M` on `Option σ` with
   `M.kstarNFA.accepts = M.accepts∗` and `Language.IsRegular.kstar`.
4. Structural induction yielding `RegularExpression.matches'_isRegular`.

## Main declarations

* `Language.isRegular_zero`, `Language.isRegular_one`, `Language.isRegular_singleton_char`:
  regularity of empty, unit, and single-letter languages over arbitrary alphabets.
* `DFA.mulNFA`, `DFA.mulNFA_def`, `DFA.accepts_mulNFA`, `Language.IsRegular.mul`: explicit
  concatenation `NFA` and regularity of language concatenation.
* `DFA.kstarNFA`, `DFA.kstarNFA_def`, `DFA.accepts_kstarNFA`, `Language.IsRegular.kstar`:
  explicit Kleene-star `NFA` and regularity of Kleene star.
* `RegularExpression.matches'_isRegular`: every `RegularExpression` recognizes a regular language.
-/

@[expose] public section

open scoped Computability

namespace Language

variable {α : Type*}

/-- The empty language `0 : Language α` is regular. -/
theorem isRegular_zero : (0 : Language α).IsRegular :=
  ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), ∅⟩, by ext w; simp [DFA.mem_accepts]⟩

/-- The unit language `1 : Language α` containing only the empty word `[]` is regular. -/
theorem isRegular_one : (1 : Language α).IsRegular := by
  refine ⟨Bool, inferInstance, ⟨fun _ _ ↦ false, true, {true}⟩, ?_⟩
  ext w
  cases w with
  | nil => simp [DFA.mem_accepts]
  | cons a w =>
    have hfalse : ∀ u : List α, (DFA.mk (fun _ _ ↦ false) true {true}).evalFrom false u = false :=
      fun u ↦ by induction u with | nil => rfl | cons b u ih => simpa using ih
    simp [DFA.mem_accepts, DFA.eval, hfalse]

/-- Every 1-letter singleton language `{[a]} : Language α` is regular. -/
theorem isRegular_singleton_char (a : α) : ({[a]} : Language α).IsRegular := by
  classical
  let M : DFA α (Fin 3) :=
    { step := fun s b ↦ if s = 0 ∧ b = a then 1 else 2
      start := 0
      accept := {1} }
  have htwo : ∀ u : List α, M.evalFrom 2 u = 2 := fun u ↦ by
    induction u with
    | nil => rfl
    | cons b u ih =>
      have hstep : M.step 2 b = 2 := by simp [M]
      simpa [DFA.evalFrom_cons, hstep] using ih
  have hone : ∀ u : List α, u ≠ [] → M.evalFrom 1 u = 2 := fun u hu ↦ by
    cases u with
    | nil => exact (hu rfl).elim
    | cons b u =>
      have hstep : M.step 1 b = 2 := by simp [M]
      simpa [DFA.evalFrom_cons, hstep] using htwo u
  have hmem : ∀ x : List α, x ∈ ({[a]} : Language α) ↔ x = [a] := fun _ ↦ Iff.rfl
  refine ⟨Fin 3, inferInstance, M, ?_⟩
  ext w
  rcases w with _ | ⟨b, _ | ⟨c, u⟩⟩
  · simp [DFA.mem_accepts, DFA.eval, hmem, M]
  · simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_singleton, hmem, List.cons.injEq,
      and_true, M, Set.mem_singleton_iff]
    by_cases hba : b = a <;> simp [hba]
  · have hstep : M.step 0 b = 1 ∨ M.step 0 b = 2 := by
      by_cases hba : b = a <;> simp [M, hba]
    have hnot : M.eval (b :: c :: u) ≠ 1 := by
      rcases hstep with h1 | h2
      · rw [DFA.eval, DFA.evalFrom_cons, h1, hone (c :: u) (List.cons_ne_nil _ _)]
        decide
      · rw [DFA.eval, DFA.evalFrom_cons, h2, htwo (c :: u)]
        decide
    have hnot_acc : M.eval (b :: c :: u) ∉ M.accept := by simpa [M] using hnot
    simp [DFA.mem_accepts, hnot_acc, hmem]

end Language

namespace DFA

variable {α σ σ₁ σ₂ : Type*}

private lemma evalFrom_empty_nfa {N : NFA α σ} (w : List α) : N.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa using ih

/-- Explicit concatenation `NFA α (σ₁ ⊕ σ₂)` built from two deterministic finite automata `M₁` and
`M₂`, accepting `M₁.accepts * M₂.accepts`. -/
noncomputable def mulNFA (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) : NFA α (σ₁ ⊕ σ₂) where
  step s a :=
    match s with
    | Sum.inl s₁ =>
      {Sum.inl (M₁.step s₁ a)} ∪
        (@ite _ (M₁.step s₁ a ∈ M₁.accept) (Classical.propDecidable _) {Sum.inr M₂.start} ∅)
    | Sum.inr s₂ => {Sum.inr (M₂.step s₂ a)}
  start :=
    {Sum.inl M₁.start} ∪
      (@ite _ (M₁.start ∈ M₁.accept) (Classical.propDecidable _) {Sum.inr M₂.start} ∅)
  accept := {s | ∃ s₂ ∈ M₂.accept, s = Sum.inr s₂}

/-- Definitional unfolding of `DFA.mulNFA`. -/
theorem mulNFA_def (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) :
    M₁.mulNFA M₂ =
      { step := fun s a ↦
          match s with
          | Sum.inl s₁ =>
            {Sum.inl (M₁.step s₁ a)} ∪
              (@ite _ (M₁.step s₁ a ∈ M₁.accept) (Classical.propDecidable _) {Sum.inr M₂.start} ∅)
          | Sum.inr s₂ => {Sum.inr (M₂.step s₂ a)}
        start :=
          {Sum.inl M₁.start} ∪
            (@ite _ (M₁.start ∈ M₁.accept) (Classical.propDecidable _) {Sum.inr M₂.start} ∅)
        accept := {s | ∃ s₂ ∈ M₂.accept, s = Sum.inr s₂} } := rfl

private lemma mulNFA_evalFrom_inr (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) (q₂ : σ₂) (w : List α) :
    (M₁.mulNFA M₂).evalFrom {Sum.inr q₂} w = {Sum.inr (M₂.evalFrom q₂ w)} := by
  induction w generalizing q₂ with
  | nil => rfl
  | cons a w ih =>
    have hstep : (M₁.mulNFA M₂).stepSet {Sum.inr q₂} a = {Sum.inr (M₂.step q₂ a)} := by
      simp [NFA.stepSet, mulNFA]
    rw [NFA.evalFrom_cons, hstep, ih, DFA.evalFrom_cons]

private lemma mem_mulNFA_evalFrom_inl_inr (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) (q₁ : σ₁)
    (s₂ : σ₂) (w : List α) :
    Sum.inr s₂ ∈ (M₁.mulNFA M₂).evalFrom {Sum.inl q₁} w ↔
      ∃ u v : List α, u ++ v = w ∧ u ≠ [] ∧ M₁.evalFrom q₁ u ∈ M₁.accept ∧
        s₂ = M₂.evalFrom M₂.start v := by
  classical
  induction w generalizing q₁ with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, reduceCtorEq, false_iff, not_exists,
      not_and]
    intro u v huv hu _ _
    exact hu (List.append_eq_nil_iff.mp huv).1
  | cons a w ih =>
    have hstep : (M₁.mulNFA M₂).stepSet {Sum.inl q₁} a =
        {Sum.inl (M₁.step q₁ a)} ∪
          (@ite _ (M₁.step q₁ a ∈ M₁.accept) (Classical.propDecidable _) {Sum.inr M₂.start} ∅) :=
      by rw [NFA.stepSet_singleton, mulNFA_def]
    rw [NFA.evalFrom_cons, hstep, NFA.evalFrom_union, Set.mem_union]
    constructor
    · intro hx
      rcases hx with hx1 | hx2
      · obtain ⟨u, v, huv, hu, hacc, hs₂⟩ := (ih (M₁.step q₁ a)).mp hx1
        exact ⟨a :: u, v, by simp [huv], List.cons_ne_nil _ _, hacc, hs₂⟩
      · by_cases hacc : M₁.step q₁ a ∈ M₁.accept
        · simp only [hacc, ↓reduceIte, mulNFA_evalFrom_inr, Set.mem_singleton_iff,
            Sum.inr.injEq] at hx2
          exact ⟨[a], w, rfl, List.cons_ne_nil _ _, hacc, hx2⟩
        · simp [hacc, evalFrom_empty_nfa] at hx2
    · rintro ⟨u, v, huv, hu, hacc, hs₂⟩
      cases u with
      | nil => exact (hu rfl).elim
      | cons b u' =>
        simp only [List.cons_append, List.cons.injEq] at huv
        rcases huv with ⟨rfl, hu'v⟩
        cases u' with
        | nil =>
          simp only [List.nil_append] at hu'v
          subst hu'v
          right
          simp only [DFA.evalFrom_singleton] at hacc
          simp [hacc, mulNFA_evalFrom_inr, hs₂]
        | cons c u'' =>
          left
          exact (ih (M₁.step q₁ b)).mpr ⟨c :: u'', v, hu'v, List.cons_ne_nil _ _, hacc, hs₂⟩

/-- The NFA `M₁.mulNFA M₂` accepts `M₁.accepts * M₂.accepts`. -/
@[simp]
theorem accepts_mulNFA (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) :
    (M₁.mulNFA M₂).accepts = M₁.accepts * M₂.accepts := by
  classical
  ext w
  rw [NFA.mem_accepts, Language.mem_mul]
  have hstart : (M₁.mulNFA M₂).start =
      {Sum.inl M₁.start} ∪
        (@ite _ (M₁.start ∈ M₁.accept) (Classical.propDecidable _) {Sum.inr M₂.start} ∅) := rfl
  simp only [hstart, NFA.evalFrom_union]
  constructor
  · rintro ⟨s, ⟨s₂, hs₂, rfl⟩, hs⟩
    rcases hs with hs1 | hs2
    · obtain ⟨u, v, huv, -, hacc, hvs⟩ := (mem_mulNFA_evalFrom_inl_inr M₁ M₂ M₁.start s₂ w).mp hs1
      refine ⟨u, hacc, v, ?_, huv⟩
      simpa [DFA.mem_accepts, DFA.eval, ← hvs] using hs₂
    · by_cases hacc : M₁.start ∈ M₁.accept
      · simp only [hacc, ↓reduceIte, mulNFA_evalFrom_inr, Set.mem_singleton_iff,
          Sum.inr.injEq] at hs2
        refine ⟨[], hacc, w, ?_, rfl⟩
        simpa [DFA.mem_accepts, DFA.eval, ← hs2] using hs₂
      · simp [hacc, evalFrom_empty_nfa] at hs2
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨Sum.inr (M₂.eval v), ⟨M₂.eval v, hv, rfl⟩, ?_⟩
    cases u with
    | nil =>
      right
      have hstart_acc : M₁.start ∈ M₁.accept := hu
      simp [hstart_acc, mulNFA_evalFrom_inr, DFA.eval]
    | cons a u' =>
      left
      exact (mem_mulNFA_evalFrom_inl_inr M₁ M₂ M₁.start (M₂.eval v) (a :: u' ++ v)).mpr
        ⟨a :: u', v, rfl, List.cons_ne_nil _ _, hu, rfl⟩

/-- Explicit Kleene-star `NFA α (Option σ)` built from a deterministic finite automaton `M`,
accepting `M.accepts∗`. -/
noncomputable def kstarNFA (M : DFA α σ) : NFA α (Option σ) where
  step q a :=
    let s' := M.step (q.getD M.start) a
    {some s'} ∪ (@ite _ (s' ∈ M.accept) (Classical.propDecidable _) {none} ∅)
  start := {none}
  accept := {none}

/-- Definitional unfolding of `DFA.kstarNFA`. -/
theorem kstarNFA_def (M : DFA α σ) :
    M.kstarNFA =
      { step := fun q a ↦
          let s' := M.step (q.getD M.start) a
          {some s'} ∪ (@ite _ (s' ∈ M.accept) (Classical.propDecidable _) {none} ∅)
        start := {none}
        accept := {none} } := rfl

private lemma kstarNFA_evalFrom_word (M : DFA α σ) (q : Option σ) (y : List α) (hy : y ≠ []) :
    some (M.evalFrom (q.getD M.start) y) ∈ M.kstarNFA.evalFrom {q} y ∧
      (M.evalFrom (q.getD M.start) y ∈ M.accept → none ∈ M.kstarNFA.evalFrom {q} y) := by
  classical
  induction y generalizing q with
  | nil => exact (hy rfl).elim
  | cons a y ih =>
    have hstep : M.kstarNFA.stepSet {q} a =
        {some (M.step (q.getD M.start) a)} ∪
          (@ite _ (M.step (q.getD M.start) a ∈ M.accept) (Classical.propDecidable _) {none} ∅) :=
      by rw [NFA.stepSet_singleton, kstarNFA_def]
    rw [NFA.evalFrom_cons, hstep, NFA.evalFrom_union]
    cases y with
    | nil =>
      simp only [NFA.evalFrom_nil, DFA.evalFrom_singleton, Set.mem_union]
      refine ⟨Or.inl (Set.mem_singleton _), fun hacc ↦ Or.inr ?_⟩
      simp [hacc]
    | cons b y' =>
      obtain ⟨hsome, hnone⟩ := ih (some (M.step (q.getD M.start) a)) (List.cons_ne_nil _ _)
      simp only [Option.getD_some] at hsome hnone
      refine ⟨Set.mem_union_left _ hsome, fun hacc ↦ Set.mem_union_left _ (hnone hacc)⟩

private lemma mem_kstarNFA_evalFrom_cases (M : DFA α σ) (q t : Option σ) (w : List α)
    (ht : t ∈ M.kstarNFA.evalFrom {q} w) :
    (w = [] ∧ t = q) ∨
    t = some (M.evalFrom (q.getD M.start) w) ∨
    (∃ u v : List α, u ++ v = w ∧ u ≠ [] ∧ M.evalFrom (q.getD M.start) u ∈ M.accept ∧
      t ∈ M.kstarNFA.evalFrom {none} v) := by
  classical
  induction w generalizing q with
  | nil =>
    rw [NFA.evalFrom_nil, Set.mem_singleton_iff] at ht
    exact Or.inl ⟨rfl, ht⟩
  | cons a w ih =>
    have hstep : M.kstarNFA.stepSet {q} a =
        {some (M.step (q.getD M.start) a)} ∪
          (@ite _ (M.step (q.getD M.start) a ∈ M.accept) (Classical.propDecidable _) {none} ∅) :=
      by rw [NFA.stepSet_singleton, kstarNFA_def]
    rw [NFA.evalFrom_cons, hstep, NFA.evalFrom_union, Set.mem_union] at ht
    rcases ht with ht1 | ht2
    · rcases ih (some (M.step (q.getD M.start) a)) ht1 with ⟨rfl, rfl⟩ | h2 | h3
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl (by simpa [DFA.evalFrom_cons] using h2))
      · obtain ⟨u, v, huv, hu, hacc, htv⟩ := h3
        exact Or.inr (Or.inr ⟨a :: u, v, by simp [huv], List.cons_ne_nil _ _, hacc, htv⟩)
    · by_cases hacc : M.step (q.getD M.start) a ∈ M.accept
      · simp only [hacc, ↓reduceIte] at ht2
        exact Or.inr (Or.inr ⟨[a], w, rfl, List.cons_ne_nil _ _, hacc, ht2⟩)
      · simp [hacc, evalFrom_empty_nfa] at ht2

/-- The NFA `M.kstarNFA` accepts `M.accepts∗`. -/
@[simp]
theorem accepts_kstarNFA (M : DFA α σ) : M.kstarNFA.accepts = M.accepts∗ := by
  ext w
  rw [NFA.mem_accepts]
  have hstart : M.kstarNFA.start = {none} := rfl
  have hacc : M.kstarNFA.accept = {none} := rfl
  simp only [hstart, hacc, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hw
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      subst hlen
      rcases mem_kstarNFA_evalFrom_cases M none none w hw with
        ⟨rfl, -⟩ | hsome | ⟨u, v, rfl, hu, hacc_u, hv⟩
      · exact Language.nil_mem_kstar _
      · simp at hsome
      · have hv_lt : v.length < (u ++ v).length := by
          rw [List.length_append]
          have : 0 < u.length := List.length_pos_iff.mpr hu
          omega
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp (ih v.length hv_lt v hv rfl)
        exact ⟨u :: S, rfl, List.forall_mem_cons.mpr ⟨hacc_u, hS⟩⟩
  · rw [Language.mem_kstar_iff_exists_nonempty]
    rintro ⟨S, rfl, hS⟩
    induction S with
    | nil => simp
    | cons y S ih =>
      have hy_mem : y ∈ M.accepts := (hS y List.mem_cons_self).1
      have hy_ne : y ≠ [] := (hS y List.mem_cons_self).2
      have hnone_y : none ∈ M.kstarNFA.evalFrom {none} y :=
        (kstarNFA_evalFrom_word M none y hy_ne).2 hy_mem
      have hnone_S : none ∈ M.kstarNFA.evalFrom {none} S.flatten :=
        ih fun z hz ↦ hS z (List.mem_cons_of_mem y hz)
      rw [List.flatten_cons, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      exact ⟨none, hnone_y, hnone_S⟩

end DFA

namespace Language

variable {α : Type*}

/-- Regular languages are closed under concatenation `L₁ * L₂`. -/
theorem IsRegular.mul {L₁ L₂ : Language α} (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) :
    (L₁ * L₂).IsRegular := by
  classical
  obtain ⟨σ₁, _, M₁, rfl⟩ := h₁
  obtain ⟨σ₂, _, M₂, rfl⟩ := h₂
  exact ⟨Set (σ₁ ⊕ σ₂), inferInstance, (M₁.mulNFA M₂).toDFA, by simp⟩

/-- Regular languages are closed under Kleene star `L∗`. -/
theorem IsRegular.kstar {L : Language α} (h : L.IsRegular) : L∗.IsRegular := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := h
  exact ⟨Set (Option σ), inferInstance, M.kstarNFA.toDFA, by simp⟩

end Language

namespace RegularExpression

/-- Every `RegularExpression` recognizes a regular language (`Language.IsRegular`). -/
theorem matches'_isRegular {α : Type*} (P : RegularExpression α) : P.matches'.IsRegular := by
  induction P with
  | zero => exact Language.isRegular_zero
  | epsilon => exact Language.isRegular_one
  | char a => exact Language.isRegular_singleton_char a
  | plus P Q ihP ihQ => exact ihP.add ihQ
  | comp P Q ihP ihQ => exact ihP.mul ihQ
  | star P ihP => exact ihP.kstar

end RegularExpression
