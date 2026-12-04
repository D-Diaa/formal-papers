module

public import PaperLib.ModelTheory.Stability.Categoricity.Defs
public import PaperLib.ModelTheory.Semantics.Lindenbaum.Quantifiers

/-!
# Nontrivial Complete and Incomplete Witnesses for Lindenbaum–Tarski Algebras

This module constructs concrete separation witnesses for Lindenbaum–Tarski algebras:
over `Language.empty.infiniteTheory`, the sentence algebra is isomorphic to `Bool` while the
two-variable formula algebra contains an element strictly between `⊥` and `⊤`; over the empty
theory in `Language.empty` and in `propFlagLanguage`, the sentence algebra admits strictly
intermediate classes realized on nontrivial models.

## Main declarations

- `FirstOrder.Language.existsDistinctPairSentence`,
  `FirstOrder.Language.existsDistinctPairSentence_def`,
  `FirstOrder.Language.realize_existsDistinctPairSentence_iff`: the pure-equality sentence
  asserting existence of two distinct elements.
- `FirstOrder.Language.Theory.instNontrivialSentenceLindenbaumInfiniteTheoryEmpty`,
  `FirstOrder.Language.Theory.bot_lt_top_sentenceLindenbaum_infiniteTheory_empty`,
  `FirstOrder.Language.Theory.infiniteTheoryEmptySentenceLindenbaumOrderIsoBool`,
  `FirstOrder.Language.Theory.bot_lt_mk_equal_infiniteTheory_empty`,
  `FirstOrder.Language.Theory.mk_equal_lt_top_infiniteTheory_empty`,
  `FirstOrder.Language.Theory.exists_strict_between_lindenbaum_infiniteTheory_empty`: complete
  theory witness separating $\mathbf{B}(T_{\infty}) \simeq \mathrm{Bool}$ from the nontrivial
  two-variable formula algebra $\mathbf{B}(T_{\infty}, \{0, 1\})$.
- `FirstOrder.Language.Theory.bot_lt_mk_existsDistinctPairSentence_empty`,
  `FirstOrder.Language.Theory.mk_existsDistinctPairSentence_lt_top_empty`,
  `FirstOrder.Language.Theory.exists_strict_between_sentenceLindenbaum_empty`,
  `FirstOrder.Language.Theory.bot_lt_mk_propFlagSentence_empty`,
  `FirstOrder.Language.Theory.mk_propFlagSentence_lt_top_empty`,
  `FirstOrder.Language.Theory.exists_nontrivial_models_strict_between_sentenceLindenbaum`:
  incomplete-theory sentence witnesses over `Language.empty` and `propFlagLanguage`.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

open FirstOrder

/-! ### Nontrivial Complete and Incomplete Separation Witnesses -/

section Witnesses

/-- The pure-equality sentence $\exists x\,\exists y\,\neg(x = y)$ asserting that a structure has
at least two distinct elements. -/
def existsDistinctPairSentence (L : Language.{u, v}) : L.Sentence :=
  ∃' ∃' ∼((&0 : L.Term (Empty ⊕ Fin 2)).bdEqual (&1))

/-- Explicit syntactic definition of `existsDistinctPairSentence`. -/
theorem existsDistinctPairSentence_def (L : Language.{u, v}) :
    existsDistinctPairSentence L = ∃' ∃' ∼((&0 : L.Term (Empty ⊕ Fin 2)).bdEqual (&1)) := rfl

/-- `existsDistinctPairSentence` holds in an $\mathcal{L}$-structure $M$ iff $M$ contains two
distinct elements. -/
@[grind =]
theorem realize_existsDistinctPairSentence_iff {L : Language.{u, v}} (M : Type w)
    [L.Structure M] :
    M ⊨ existsDistinctPairSentence L ↔ ∃ x y : M, x ≠ y := by
  simp only [Sentence.Realize, Formula.Realize, existsDistinctPairSentence,
    BoundedFormula.realize_ex, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine exists_congr fun x ↦ exists_congr fun y ↦ not_congr ?_
  have h0 : @Fin.snoc 1 (fun _ ↦ M) (@Fin.snoc 0 (fun _ ↦ M) default x) y 0 = x := by
    simp [Fin.snoc]
  have h1 : @Fin.snoc 1 (fun _ ↦ M) (@Fin.snoc 0 (fun _ ↦ M) default x) y 1 = y := by
    simp [Fin.snoc]
  rw [h0, h1]

namespace Theory

open PaperLib.FirstOrder.Language.Theory

/-- Over `Language.empty`, the sentence Lindenbaum–Tarski algebra of `infiniteTheory` is
nontrivial. -/
scoped instance instNontrivialSentenceLindenbaumInfiniteTheoryEmpty :
    Nontrivial Language.empty.infiniteTheory.SentenceLindenbaum :=
  BoundedLindenbaum.nontrivial_iff.2 Cardinal.empty_infinite_Theory_isComplete.1

/-- Over `Language.empty`, `⊥ < ⊤` holds in the sentence Lindenbaum–Tarski algebra of
`infiniteTheory`. -/
theorem bot_lt_top_sentenceLindenbaum_infiniteTheory_empty :
    (⊥ : Language.empty.infiniteTheory.SentenceLindenbaum) < ⊤ := bot_lt_top

/-- Canonical order isomorphism $\mathbf{B}(T_{\infty}) \simeq \mathrm{Bool}$ for the complete
theory $T_{\infty}$ of infinite pure sets. -/
noncomputable def infiniteTheoryEmptySentenceLindenbaumOrderIsoBool :
    Language.empty.infiniteTheory.SentenceLindenbaum ≃o Bool :=
  Cardinal.empty_infinite_Theory_isComplete.sentenceLindenbaumOrderIsoBool

/-- In two free variables `Fin 2`, the equality formula $x_0 = x_1$ is strictly above `⊥` in
$\mathbf{B}(T_{\infty}, \{0, 1\})$ (witnessed on the nontrivial infinite model $\mathbb{N}$). -/
theorem bot_lt_mk_equal_infiniteTheory_empty :
    (⊥ : Language.empty.infiniteTheory.Lindenbaum (Fin 2)) <
      BoundedLindenbaum.mk ((Term.var 0 : Language.empty.Term (Fin 2)).equal (Term.var 1)) := by
  rw [bot_lt_iff_ne_bot, ne_eq, BoundedLindenbaum.mk_eq_bot]
  intro h
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have _ : ℕ ⊨ Language.empty.infiniteTheory :=
    (Language.model_infiniteTheory_iff Language.empty).2 inferInstance
  have hf := h.realize_formula ℕ (v := fun _ ↦ (0 : ℕ))
  simp at hf

/-- In two free variables `Fin 2`, the equality formula $x_0 = x_1$ is strictly below `⊤` in
$\mathbf{B}(T_{\infty}, \{0, 1\})$ (witnessed on the nontrivial infinite model $\mathbb{N}$). -/
theorem mk_equal_lt_top_infiniteTheory_empty :
    BoundedLindenbaum.mk (T := Language.empty.infiniteTheory)
        ((Term.var 0 : Language.empty.Term (Fin 2)).equal (Term.var 1)) < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, BoundedLindenbaum.mk_eq_top]
  intro h
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have _ : ℕ ⊨ Language.empty.infiniteTheory :=
    (Language.model_infiniteTheory_iff Language.empty).2 inferInstance
  have ht := h.realize_formula ℕ (v := fun i : Fin 2 ↦ (i : ℕ))
  simp at ht

/-- Complete-theory formula witness on the nontrivial model $\mathbb{N}$: $T_{\infty}$ has a
two-element sentence algebra $\mathbf{B}(T_{\infty}) \simeq \mathrm{Bool}$ while
$\mathbf{B}(T_{\infty}, \{0, 1\})$ admits $[\bot] < [x_0 = x_1] < [\top]$. -/
theorem exists_strict_between_lindenbaum_infiniteTheory_empty :
    Language.empty.infiniteTheory.IsComplete ∧
      (⊥ : Language.empty.infiniteTheory.SentenceLindenbaum) < ⊤ ∧
      ∃ a : Language.empty.infiniteTheory.Lindenbaum (Fin 2), ⊥ < a ∧ a < ⊤ :=
  ⟨Cardinal.empty_infinite_Theory_isComplete,
    bot_lt_top_sentenceLindenbaum_infiniteTheory_empty,
    BoundedLindenbaum.mk ((Term.var 0 : Language.empty.Term (Fin 2)).equal (Term.var 1)),
    bot_lt_mk_equal_infiniteTheory_empty, mk_equal_lt_top_infiniteTheory_empty⟩

/-- Over `Language.empty`, `existsDistinctPairSentence` is strictly above `⊥` in
$\mathbf{B}(\emptyset)$ (realized by the nontrivial two-element pure set `Fin 2`). -/
theorem bot_lt_mk_existsDistinctPairSentence_empty :
    (⊥ : (∅ : Language.empty.Theory).SentenceLindenbaum) <
      BoundedLindenbaum.mk (existsDistinctPairSentence Language.empty) := by
  rw [bot_lt_iff_ne_bot, ne_eq, BoundedLindenbaum.mk_eq_bot]
  intro h
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  have hf := h.realize_sentence (Fin 2)
  rw [Sentence.realize_not, realize_existsDistinctPairSentence_iff] at hf
  exact hf ⟨0, 1, by decide⟩

/-- Over `Language.empty`, `existsDistinctPairSentence` is strictly below `⊤` in
$\mathbf{B}(\emptyset)$ (refuted by a one-element pure set). -/
theorem mk_existsDistinctPairSentence_lt_top_empty :
    BoundedLindenbaum.mk (T := (∅ : Language.empty.Theory))
        (existsDistinctPairSentence Language.empty) < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, BoundedLindenbaum.mk_eq_top]
  intro h
  let _ : Language.empty.Structure Unit := Language.emptyStructure
  have ht := (realize_existsDistinctPairSentence_iff Unit).1 (h.realize_sentence Unit)
  rcases ht with ⟨x, y, hxy⟩
  exact hxy (Subsingleton.elim x y)

/-- Incomplete-theory witness over `Language.empty`: $\mathbf{B}(\emptyset)$ contains
$[\bot]_{\emptyset} < [\exists x\,\exists y\,\neg(x = y)]_{\emptyset} < [\top]_{\emptyset}$. -/
theorem exists_strict_between_sentenceLindenbaum_empty :
    ∃ a : (∅ : Language.empty.Theory).SentenceLindenbaum, ⊥ < a ∧ a < ⊤ :=
  ⟨BoundedLindenbaum.mk (existsDistinctPairSentence Language.empty),
    bot_lt_mk_existsDistinctPairSentence_empty, mk_existsDistinctPairSentence_lt_top_empty⟩

/-- Over `propFlagLanguage`, `[propFlagSentence]` is strictly above `⊥` in $\mathbf{B}(\emptyset)$
(witnessed on the `[Nontrivial]` two-element carrier `Fin 2` via `propFlagTrueStructure`). -/
theorem bot_lt_mk_propFlagSentence_empty :
    (⊥ : (∅ : propFlagLanguage.Theory).SentenceLindenbaum) <
      BoundedLindenbaum.mk propFlagSentence := by
  rw [bot_lt_iff_ne_bot, ne_eq, BoundedLindenbaum.mk_eq_bot]
  intro h
  let _ : propFlagLanguage.Structure (Fin 2) := propFlagTrueStructure (Fin 2)
  have hf := (Sentence.realize_not (Fin 2)).1 (h.realize_sentence (Fin 2))
  exact hf ((realize_propFlagSentence_iff (Fin 2)).2 trivial)

/-- Over `propFlagLanguage`, `[propFlagSentence]` is strictly below `⊤` in $\mathbf{B}(\emptyset)$
(witnessed on the `[Nontrivial]` two-element carrier `Fin 2` via `propFlagFalseStructure`). -/
theorem mk_propFlagSentence_lt_top_empty :
    BoundedLindenbaum.mk (T := (∅ : propFlagLanguage.Theory)) propFlagSentence < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, BoundedLindenbaum.mk_eq_top]
  intro h
  let _ : propFlagLanguage.Structure (Fin 2) := propFlagFalseStructure (Fin 2)
  exact (realize_propFlagSentence_iff (Fin 2)).1 (h.realize_sentence (Fin 2))

/-- Incomplete-theory witness realized entirely on `[Nontrivial]` two-element models `Fin 2`:
over `propFlagLanguage`, $[\bot]_{\emptyset} < [P]_{\emptyset} < [\top]_{\emptyset}$ in
$\mathbf{B}(\emptyset)$. -/
theorem exists_nontrivial_models_strict_between_sentenceLindenbaum :
    Nontrivial (Fin 2) ∧
      @Sentence.Realize propFlagLanguage (Fin 2) (propFlagTrueStructure (Fin 2))
        propFlagSentence ∧
      ¬ @Sentence.Realize propFlagLanguage (Fin 2) (propFlagFalseStructure (Fin 2))
        propFlagSentence ∧
      (⊥ : (∅ : propFlagLanguage.Theory).SentenceLindenbaum) <
        BoundedLindenbaum.mk propFlagSentence ∧
      BoundedLindenbaum.mk (T := (∅ : propFlagLanguage.Theory)) propFlagSentence < ⊤ := by
  refine ⟨inferInstance, ?_, ?_, bot_lt_mk_propFlagSentence_empty,
    mk_propFlagSentence_lt_top_empty⟩
  · let _ : propFlagLanguage.Structure (Fin 2) := propFlagTrueStructure (Fin 2)
    exact (realize_propFlagSentence_iff (Fin 2)).2 trivial
  · let _ : propFlagLanguage.Structure (Fin 2) := propFlagFalseStructure (Fin 2)
    exact (realize_propFlagSentence_iff (Fin 2)).not.2 id

end Theory

end Witnesses

end FirstOrder.Language
