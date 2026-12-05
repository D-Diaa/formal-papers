module

public import PaperLib.ModelTheory.SequentialTheory.CraigMorleyization
public import PaperLib.ModelTheory.SequentialTheory.TheoryR

import PaperLib.Computability.Primrec.NormalForm
import PaperLib.ModelTheory.Decidability.EffectiveProof
import TauCeti.Computability.RE
import TauCeti.ModelTheory.Semantics

/-!
# Tarski's Undefinability of Truth and Abstract Rosser Incompleteness

This module develops partial truth predicates relative to syntactic interpretations of arithmetic,
proves Tarski's Undefinability of Truth over any satisfiable theory interpreting
`FirstOrder.Arithmetic.theoryR`, formalizes Rosser provability from `T₀^{Craig} + (Γ ∩ τ)`
(promoting a partial truth predicate on `Γ` to a full truth predicate on `Set.univ` when `T` is
complete), and deduces the abstract Rosser incompleteness theorem together with Rosser's First
Incompleteness Theorem for recursively enumerable theories interpreting `theoryR`.

## Main declarations

- `FirstOrder.Language.Theory.HasTruthPredicateFor`,
  `FirstOrder.Language.Theory.hasTruthPredicateFor_iff_forall_model`,
  `FirstOrder.Language.Theory.HasTruthPredicateFor.of_entails`,
  `FirstOrder.Language.Theory.HasTruthPredicateFor.mono_theory`,
  `FirstOrder.Language.Theory.HasTruthPredicateFor.mono_set`,
  `FirstOrder.Language.Theory.hasTruthPredicateFor_empty`: partial truth predicate interface for a
  set of sentences `Γ` relative to an arithmetic interpretation `I`.
- `FirstOrder.Language.primrec_encodeBoundedFormula_numeralFormula`,
  `FirstOrder.Language.atNumeralCode`, `FirstOrder.Language.diagCode`,
  `FirstOrder.Language.computable_diagCode`,
  `FirstOrder.Language.Theory.not_exists_truthPredicate_of_interpretsVia_theoryR`,
  `FirstOrder.Language.Theory.not_hasTruthPredicateFor_univ_of_interpretsVia_theoryR`:
  computability of interpreted numeral and diagonal substitution codes and Tarski's Undefinability
  of Truth (without requiring extensionality of the candidate truth formula).
- `FirstOrder.Language.Theory.prfFormula`, `FirstOrder.Language.Theory.rosserTruthFormula`,
  `FirstOrder.Language.Theory.exists_rosser_truthPredicate`: Rosser provability from
  `T₀^{Craig} + (Γ ∩ τ)` and promotion of partial truth predicates for complete theories.
- `FirstOrder.Language.Theory.not_isComplete_of_interpretsVia_theoryR_of_hasTruthPredicateFor`,
  `Theory.not_isComplete_union_of_interpretsVia_theoryR_of_hasTruthPredicateFor`,
  `FirstOrder.Language.Theory.not_isComplete_of_isRE_of_interprets_theoryR`,
  `FirstOrder.Language.Theory.exists_undecided_of_interpretsVia_theoryR_of_hasTruthPredicateFor`,
  `FirstOrder.Language.Theory.exists_undecided_of_isRE_of_interprets_theoryR`: abstract Rosser
  incompleteness, Rosser's First Incompleteness Theorem, and existence of undecided sentences.
- `FirstOrder.Language.Theory.paMinusTheory_hasTruthPredicateFor_singleton_top`,
  `FirstOrder.Language.Theory.not_paMinusTheory_hasTruthPredicateFor_univ`,
  `FirstOrder.Arithmetic.not_isComplete_robinsonQ`,
  `FirstOrder.Arithmetic.not_isComplete_paMinusTheory`: `[Nontrivial]` positive and negative
  witnesses.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Truth Predicate Interface (`Theory.HasTruthPredicateFor`) -/

namespace Theory

section TruthPredicate

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- A theory `T` has `τ` as a *truth predicate for `Γ`* relative to an arithmetic syntactic
interpretation `I` if `τ` is `I`-extensional over `T` and `T` entails the Tarski biconditional
`σ ⇔ I.atNumeral τ (encodeSentence σ)` for every sentence `σ ∈ Γ`. -/
def HasTruthPredicateFor (T : L.Theory)
    (I : L.SyntacticInterpretation Language.arithmetic)
    (Γ : Set L.Sentence) (τ : L.BoundedFormula Empty 1) : Prop :=
  I.IsExtensional T τ ∧ ∀ σ ∈ Γ, T ⊨ᵇ (σ ⇔ I.atNumeral τ (encodeSentence σ))

/-- Definitional unfolding of `Theory.HasTruthPredicateFor`. -/
theorem hasTruthPredicateFor_def (T : L.Theory)
    (I : L.SyntacticInterpretation Language.arithmetic)
    (Γ : Set L.Sentence) (τ : L.BoundedFormula Empty 1) :
    T.HasTruthPredicateFor I Γ τ =
      (I.IsExtensional T τ ∧ ∀ σ ∈ Γ, T ⊨ᵇ (σ ⇔ I.atNumeral τ (encodeSentence σ))) := rfl

@[grind =]
theorem hasTruthPredicateFor_iff (T : L.Theory)
    (I : L.SyntacticInterpretation Language.arithmetic)
    (Γ : Set L.Sentence) (τ : L.BoundedFormula Empty 1) :
    T.HasTruthPredicateFor I Γ τ ↔
      I.IsExtensional T τ ∧ ∀ σ ∈ Γ, T ⊨ᵇ (σ ⇔ I.atNumeral τ (encodeSentence σ)) := Iff.rfl

/-- Extracts `I`-extensionality of `τ` from `T.HasTruthPredicateFor I Γ τ`. -/
theorem HasTruthPredicateFor.isExtensional {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {Γ : Set L.Sentence} {τ : L.BoundedFormula Empty 1}
    (h : T.HasTruthPredicateFor I Γ τ) : I.IsExtensional T τ := h.1

/-- Extracts the Tarski biconditional entailment for `σ ∈ Γ` from `T.HasTruthPredicateFor I Γ τ`. -/
theorem HasTruthPredicateFor.models_iff_atNumeral {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {Γ : Set L.Sentence} {τ : L.BoundedFormula Empty 1}
    (h : T.HasTruthPredicateFor I Γ τ) {σ : L.Sentence} (hσ : σ ∈ Γ) :
    T ⊨ᵇ (σ ⇔ I.atNumeral τ (encodeSentence σ)) := h.2 σ hσ

private lemma realize_sentence_iff_iff {L' : Language} (M : Type*) [L'.Structure M]
    (σ ψ : L'.Sentence) : (M ⊨ (σ ⇔ ψ)) ↔ ((M ⊨ σ) ↔ (M ⊨ ψ)) :=
  BoundedFormula.realize_iff

/-- In any nonempty model `M ⊨ T`, `T.HasTruthPredicateFor I Γ τ` equates satisfaction of any
`σ ∈ Γ` with satisfaction of `I.atNumeral τ (encodeSentence σ)`. -/
theorem HasTruthPredicateFor.realize_iff_atNumeral {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {Γ : Set L.Sentence} {τ : L.BoundedFormula Empty 1}
    (h : T.HasTruthPredicateFor I Γ τ) (M : Type*) [Nonempty M] [L.Structure M] [M ⊨ T]
    {σ : L.Sentence} (hσ : σ ∈ Γ) :
    (M ⊨ σ) ↔ (M ⊨ I.atNumeral τ (encodeSentence σ)) :=
  (realize_sentence_iff_iff M _ _).mp ((h.2 σ hσ).realize_sentence M)

/-- Model-level characterization of `Theory.HasTruthPredicateFor`: `τ` is a truth predicate for `Γ`
over `T` relative to `I` if and only if in every nonempty model `M ⊨ T`, `τ` satisfies
`I.extensionalitySentence τ` and the Tarski biconditional holds for all `σ ∈ Γ`. -/
theorem hasTruthPredicateFor_iff_forall_model (T : L.Theory)
    (I : L.SyntacticInterpretation Language.arithmetic)
    (Γ : Set L.Sentence) (τ : L.BoundedFormula Empty 1) :
    T.HasTruthPredicateFor I Γ τ ↔
      ∀ (M : Type) [Nonempty M] [L.Structure M] [M ⊨ T],
        (M ⊨ I.extensionalitySentence τ) ∧
          ∀ σ ∈ Γ, ((M ⊨ σ) ↔ (M ⊨ I.atNumeral τ (encodeSentence σ))) := by
  rw [hasTruthPredicateFor_iff, I.isExtensional_iff, models_sentence_iff]
  refine ⟨fun ⟨hext, hbic⟩ M _ _ _ ↦ ⟨hext (ModelType.of T M), fun σ hσ ↦
      (realize_sentence_iff_iff M _ _).mp ((hbic σ hσ).realize_sentence M)⟩,
    fun hm ↦ ⟨fun M ↦ (hm M).1, fun σ hσ ↦ models_sentence_iff.mpr fun M ↦
      (realize_sentence_iff_iff M _ _).mpr ((hm M).2 σ hσ)⟩⟩

/-- Left transfer of `Theory.HasTruthPredicateFor` along semantic entailment between theories. -/
theorem HasTruthPredicateFor.of_entails {T₁ T₂ : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {Γ : Set L.Sentence} {τ : L.BoundedFormula Empty 1}
    (h : T₁.HasTruthPredicateFor I Γ τ) (hent : ∀ φ ∈ T₁, T₂ ⊨ᵇ φ) :
    T₂.HasTruthPredicateFor I Γ τ :=
  ⟨(I.isExtensional_iff T₂ τ).mpr
      (models_of_models_theory hent ((I.isExtensional_iff T₁ τ).mp h.1)),
   fun σ hσ ↦ models_of_models_theory hent (h.2 σ hσ)⟩

/-- Monotonicity of `Theory.HasTruthPredicateFor` in the ambient theory `T`. -/
theorem HasTruthPredicateFor.mono_theory {T₁ T₂ : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {Γ : Set L.Sentence} {τ : L.BoundedFormula Empty 1}
    (h : T₁.HasTruthPredicateFor I Γ τ) (hsub : T₁ ⊆ T₂) :
    T₂.HasTruthPredicateFor I Γ τ :=
  h.of_entails fun _ hφ ↦ models_sentence_of_mem (hsub hφ)

/-- Anti-monotonicity of `Theory.HasTruthPredicateFor` in the sentence class `Γ`. -/
theorem HasTruthPredicateFor.mono_set {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {Γ₁ Γ₂ : Set L.Sentence} {τ : L.BoundedFormula Empty 1}
    (h : T.HasTruthPredicateFor I Γ₂ τ) (hsub : Γ₁ ⊆ Γ₂) :
    T.HasTruthPredicateFor I Γ₁ τ :=
  ⟨h.1, fun σ hσ ↦ h.2 σ (hsub hσ)⟩

/-- Every theory `T` trivially admits `⊥` as an `I`-extensional truth predicate for the empty set
of sentences `∅`. -/
@[simp]
theorem hasTruthPredicateFor_empty (T : L.Theory)
    (I : L.SyntacticInterpretation Language.arithmetic) :
    T.HasTruthPredicateFor I ∅ ⊥ := by
  refine ⟨(I.isExtensional_iff T ⊥).mpr (models_sentence_iff.mpr fun M ↦ ?_),
    fun _ h ↦ False.elim (Set.notMem_empty _ h)⟩
  rw [SyntacticInterpretation.realize_extensionalitySentence_iff]
  intro _ _ _ _ _; rfl

end TruthPredicate

end Theory

/-! ### 2. Computability of `atNumeral` Coding and Tarski's Undefinability of Truth -/

section NumeralAndDiagonalCoding

private lemma list_map_range_getD_nat (f : ℕ → ℕ) (c x : ℕ) :
    ((List.range c).map f).getD x 0 = if x < c then f x else 0 := by
  by_cases hlt : x < c <;> simp [hlt, List.getD_eq_getElem?_getD]

private def relabelVarCode (m : ℕ) (fg : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v % 2 = 0 then fg (v / 2) else 2 * (m + v / 2) + 1

private lemma primrec_relabelVarCode (m : ℕ) {fg : ℕ → ℕ} (hfg : Primrec fg) :
    Primrec (relabelVarCode m fg) :=
  Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
    (hfg.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.const m)
        (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))))

private def relabelTermCode (m : ℕ) (fg : ℕ → ℕ) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => varCode (relabelVarCode m fg body)
  | 1 =>
    let n := body.unpair.1
    let f := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    funcCode n f (Encodable.encode
      (l.map fun x ↦ if _ : x < c then relabelTermCode m fg x else 0))
  | _ => c
termination_by c

private lemma primrec_relabelTermCode {m : ℕ} {fg : ℕ → ℕ} (hfg : Primrec fg) :
    Primrec (relabelTermCode m fg) := by
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hvarBranch := primrec_varCode.comp ((primrec_relabelVarCode m hfg).comp hbody)
  have hn := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap : Primrec fun hist : List ℕ ↦
      (Denumerable.ofNat (List ℕ) hist.length.unpair.2.unpair.2.unpair.2).map
        fun x ↦ hist.getD x 0 :=
    Primrec.list_map hl ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd).to₂
  have hfuncBranch := primrec_funcCode.comp ((hn.pair hf).pair (Primrec.encode.comp hmap))
  have hstep : Primrec fun hist : List ℕ ↦
      some (if hist.length.unpair.1 = 0 then
        varCode (relabelVarCode m fg hist.length.unpair.2)
      else if hist.length.unpair.1 = 1 then
        funcCode hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map fun x ↦ hist.getD x 0))
      else hist.length) :=
    Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvarBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfuncBranch hlen))
  refine (Primrec.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ relabelTermCode m fg c)
    (hstep.comp Primrec.snd).to₂ fun _ c ↦ ?_).comp (Primrec.const PUnit.unit) Primrec.id
  conv_rhs => rw [relabelTermCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 2; apply List.map_congr_left; intro x _
    exact list_map_range_getD_nat (relabelTermCode m fg) c x
  · simp

private lemma encode_relabelAux_eq {α β : Type*} [Encodable α] [Encodable β] {m : ℕ}
    (g : α → β ⊕ Fin m) {fg : ℕ → ℕ}
    (hfg : ∀ a : α, fg (Encodable.encode a) = Encodable.encode (g a)) (k : ℕ)
    (u : α ⊕ Fin k) :
    relabelVarCode m fg (Encodable.encode u) =
      Encodable.encode (BoundedFormula.relabelAux g k u) := by
  rcases u with a | i
  · have henc : Encodable.encode (Sum.inl a : α ⊕ Fin k) = 2 * Encodable.encode a := rfl
    rw [henc, relabelVarCode]
    simp only [Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by decide : 0 < 2), hfg a, BoundedFormula.relabelAux,
      Function.comp_apply, Sum.map_inl]
    rcases g a with b | j <;> rfl
  · have henc : Encodable.encode (Sum.inr i : α ⊕ Fin k) = 2 * i.val + 1 := rfl
    rw [henc, relabelVarCode]
    have hmod : ¬ (2 * i.val + 1) % 2 = 0 := by omega
    have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [hmod, ↓reduceIte, hdiv, BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inr]
    rfl

private lemma relabelTermCode_encodeTerm {L : Language.{0, 0}} [ComputableLanguage L]
    {α β : Type*} [Encodable α] [Encodable β] {m : ℕ} (g : α → β ⊕ Fin m) {fg : ℕ → ℕ}
    (hfg : ∀ a : α, fg (Encodable.encode a) = Encodable.encode (g a)) {k : ℕ}
    (t : L.Term (α ⊕ Fin k)) :
    relabelTermCode m fg (encodeTerm t) =
      encodeTerm (t.relabel (BoundedFormula.relabelAux g k)) := by
  induction t with
  | var u =>
    simp only [relabelTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair,
      encode_relabelAux_eq g hfg k u, Term.relabel]
  | func f ts ih =>
    rw [relabelTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, Term.relabel, encodeTerm_func,
      List.map_ofFn]
    congr 2; refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < encodeTerm (Term.func f ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [encodeTerm_func, funcCode_def] at hlt
    simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]

private def relabelFormulaCode (m : ℕ) (fg : ℕ → ℕ) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (relabelTermCode m fg body.unpair.1) (relabelTermCode m fg body.unpair.2)
  | 2 =>
    let n := body.unpair.1
    let r := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    relCode n r (Encodable.encode (l.map (relabelTermCode m fg)))
  | 3 => impCode
      (if _ : body.unpair.1 < c then relabelFormulaCode m fg body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then relabelFormulaCode m fg body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then relabelFormulaCode m fg body else 0)
  | _ => c
termination_by c

private lemma primrec_relabelFormulaCode {m : ℕ} {fg : ℕ → ℕ} (hfg : Primrec fg) :
    Primrec (relabelFormulaCode m fg) := by
  have hft := primrec_relabelTermCode (m := m) hfg
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have heqBranch := primrec₂_equalCode.comp (hft.comp hb1) (hft.comp hb2)
  have hr := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hrelBranch := primrec_relCode.comp
    ((hb1.pair hr).pair (Primrec.encode.comp (Primrec.list_map hl (hft.comp Primrec.snd).to₂)))
  have himpBranch := primrec₂_impCode.comp
    ((Primrec.list_getD 0).comp Primrec.id hb1) ((Primrec.list_getD 0).comp Primrec.id hb2)
  have hallBranch := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.id hbody)
  have hstep : Primrec fun hist : List ℕ ↦
      some (if hist.length.unpair.1 = 1 then
        equalCode (relabelTermCode m fg hist.length.unpair.2.unpair.1)
          (relabelTermCode m fg hist.length.unpair.2.unpair.2)
      else if hist.length.unpair.1 = 2 then
        relCode hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map (relabelTermCode m fg)))
      else if hist.length.unpair.1 = 3 then
        impCode (hist.getD hist.length.unpair.2.unpair.1 0)
          (hist.getD hist.length.unpair.2.unpair.2 0)
      else if hist.length.unpair.1 = 4 then
        allCode (hist.getD hist.length.unpair.2 0)
      else hist.length) :=
    Primrec.option_some.comp
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heqBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrelBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himpBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hallBranch hlen))))
  refine (Primrec.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ relabelFormulaCode m fg c)
    (hstep.comp Primrec.snd).to₂ fun _ c ↦ ?_).comp (Primrec.const PUnit.unit) Primrec.id
  conv_rhs => rw [relabelFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _
  · simp
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, list_map_range_getD_nat, dite_eq_ite]
  · simp only [Nat.reduceEqDiff, ↓reduceIte, list_map_range_getD_nat, dite_eq_ite]
  · simp

private lemma relabelFormulaCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    {α β : Type*} [Encodable α] [Encodable β] {m : ℕ} (g : α → β ⊕ Fin m) {fg : ℕ → ℕ}
    (hfg : ∀ a : α, fg (Encodable.encode a) = Encodable.encode (g a)) {k : ℕ}
    (φ : L.BoundedFormula α k) :
    relabelFormulaCode m fg (encodeBoundedFormula φ) =
      encodeBoundedFormula (φ.relabel g) := by
  induction φ with
  | falsum =>
    rw [relabelFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]; rfl
  | equal t₁ t₂ =>
    rw [relabelFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    dsimp only
    rw [Nat.unpair_pair, relabelTermCode_encodeTerm g hfg, relabelTermCode_encodeTerm g hfg]; rfl
  | rel R ts =>
    rw [relabelFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, BoundedFormula.relabel,
      BoundedFormula.mapTermRel, id_eq, encodeBoundedFormula_rel, List.map_ofFn]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ relabelTermCode_encodeTerm g hfg (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [relabelFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte, ih₁, ih₂, BoundedFormula.relabel_imp, encodeBoundedFormula_imp]
  | all φ ih =>
    rw [relabelFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    dsimp only
    have hlt := lt_allCode (encodeBoundedFormula φ)
    simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, ih, BoundedFormula.relabel_all, encodeBoundedFormula_all]

private lemma relabelFormulaCode_relabelVars {L : Language.{0, 0}} [ComputableLanguage L]
    {α β : Type*} [Encodable α] [Encodable β] {m : ℕ} (g : α → β ⊕ Fin m) {fg : ℕ → ℕ}
    (hfg : ∀ a : α, fg (Encodable.encode a) = Encodable.encode (g a))
    (φ : L.BoundedFormula α 0) :
    relabelFormulaCode m fg (encodeBoundedFormula φ) =
      encodeBoundedFormula (BoundedFormula.relabelVars g φ) := by
  rw [BoundedFormula.relabelVars_def, encodeBoundedFormula_castLE,
    relabelFormulaCode_encodeBoundedFormula g hfg φ]

private lemma twoPoint_fg_spec {β : Type*} [Encodable β] {m : ℕ}
    (g : (Empty ⊕ Fin 1) ⊕ Fin 1 → β ⊕ Fin m) :
    ∃ fg : ℕ → ℕ, Primrec fg ∧
      ∀ a : (Empty ⊕ Fin 1) ⊕ Fin 1, fg (Encodable.encode a) = Encodable.encode (g a) := by
  refine ⟨fun z ↦ if z = 2 then Encodable.encode (g (Sum.inl (Sum.inr 0)))
      else Encodable.encode (g (Sum.inr 0)),
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2))
      (Primrec.const _) (Primrec.const _), fun a ↦ ?_⟩
  rcases a with (e | i) | j
  · exact e.elim
  · rw [Subsingleton.elim i 0]; rfl
  · rw [Subsingleton.elim j 0]; rfl

private lemma listInf_pair_eq {L : Language} {α : Type*} {k : ℕ}
    (f : Fin 2 → L.BoundedFormula α k) :
    BoundedFormula.listInf (List.ofFn f) = f 0 ⊓ (f 1 ⊓ ⊤) := rfl

private lemma exs_two_eq {L : Language} {α : Type*} (φ : L.BoundedFormula α 2) :
    φ.exs = φ.ex.ex := rfl

/-- For any syntactic interpretation `I : L.SyntacticInterpretation Language.arithmetic`, the Gödel
code map `n ↦ encodeBoundedFormula (I.numeralFormula n)` is primitive recursive. -/
theorem primrec_encodeBoundedFormula_numeralFormula {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) :
    Primrec fun n ↦ encodeBoundedFormula (I.numeralFormula n) := by
  let γ := Empty ⊕ Fin 1
  let gStep : (γ ⊕ Fin 1) → (γ ⊕ Fin 1) ⊕ Fin 2 :=
    Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr (0 : Fin 2))
  obtain ⟨fgStep, hfgStepP, hfgStep⟩ := twoPoint_fg_spec gStep
  let d₀ := encodeBoundedFormula
    (BoundedFormula.relabelVars (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 2)) I.domFormula :
      L.BoundedFormula (γ ⊕ Fin 1) 2)
  let b₁ := encodeBoundedFormula
    ((BoundedFormula.relabelVars (fun _ : Fin 1 ↦ Sum.inr (1 : Fin 2)) I.domFormula ⊓
      BoundedFormula.relabelVars
        (Sum.elim (fun x : γ ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr (1 : Fin 2)))
        (I.termFormulaEx (1 : Language.arithmetic.Term γ))) ⊓ ⊤ :
      L.BoundedFormula (γ ⊕ Fin 1) 2)
  let fAdd := encodeBoundedFormula
    (BoundedFormula.relabelVars
      (Sum.elim (fun i : Fin 2 ↦ Sum.inr i) (fun _ ↦ Sum.inl (Sum.inr 0)))
      (I.funFormula FirstOrder.Arithmetic.addFunc) :
      L.BoundedFormula (γ ⊕ Fin 1) 2)
  let stepFn : ℕ → ℕ := fun c ↦
    exCode (exCode (andCode (andCode (andCode d₀ (relabelFormulaCode 2 fgStep c)) b₁) fAdd))
  have hstepP : Primrec stepFn :=
    primrec_exCode.comp (primrec_exCode.comp (primrec₂_andCode.comp
      (primrec₂_andCode.comp (primrec₂_andCode.comp (Primrec.const d₀)
        (primrec_relabelFormulaCode hfgStepP)) (Primrec.const b₁)) (Primrec.const fAdd)))
  let cZero := encodeBoundedFormula (I.termFormulaEx ((0 : ℕ) : Language.arithmetic.Term γ))
  have hterm : Primrec fun n ↦
      encodeBoundedFormula (I.termFormulaEx ((n : ℕ) : Language.arithmetic.Term γ)) := by
    refine (Primrec.nat_iterate Primrec.id (Primrec.const cZero)
      (hstepP.comp Primrec.snd).to₂).of_eq fun n ↦ ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [id_eq] at ih ⊢
      rw [Function.iterate_succ_apply', ih, FirstOrder.Arithmetic.natCast_succ,
        FirstOrder.Arithmetic.add_def, Functions.apply₂,
        I.termFormulaEx_func FirstOrder.Arithmetic.addFunc ![(n : Language.arithmetic.Term γ), 1],
        exs_two_eq, listInf_pair_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        encodeBoundedFormula_ex, encodeBoundedFormula_inf, stepFn, d₀, b₁, fAdd,
        relabelFormulaCode_relabelVars gStep hfgStep, gStep]
  let gTuple : (γ ⊕ Fin 1) → γ ⊕ Fin 2 :=
    Sum.elim Sum.inl (fun _ ↦ Sum.inr (1 : Fin 2))
  obtain ⟨fgTuple, hfgTupleP, hfgTuple⟩ := twoPoint_fg_spec gTuple
  let fgId : ℕ → ℕ := fun _ ↦ Encodable.encode (_root_.id (Sum.inr 0 : γ))
  have hfgId : ∀ x : γ, fgId (Encodable.encode x) = Encodable.encode (_root_.id x) := fun x ↦ by
    rcases x with e | i; · exact e.elim
    rw [Subsingleton.elim i 0]
  let cDomOut := encodeBoundedFormula
    (BoundedFormula.relabelVars (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1)) I.domFormula :
      L.BoundedFormula Empty 1)
  let cA₀ := encodeBoundedFormula
    (BoundedFormula.relabelVars (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 2)) I.domFormula ⊓
      BoundedFormula.relabelVars (Sum.elim Sum.inl (fun _ ↦ Sum.inr (0 : Fin 2)))
        (I.termFormulaEx (&0 : Language.arithmetic.Term γ)) : L.BoundedFormula γ 2)
  let cDom₁ := encodeBoundedFormula
    (BoundedFormula.relabelVars (fun _ : Fin 1 ↦ Sum.inr (1 : Fin 2)) I.domFormula :
      L.BoundedFormula γ 2)
  let cEq := encodeBoundedFormula
    (BoundedFormula.relabelVars (Sum.inr : Fin 2 → γ ⊕ Fin 2) I.eqFormula)
  refine (primrec₂_andCode.comp (Primrec.const cDomOut)
    ((primrec_relabelFormulaCode (m := 1)
      (Primrec.const (Encodable.encode (_root_.id (Sum.inr 0 : γ))))).comp
      (primrec_exCode.comp (primrec_exCode.comp (primrec₂_andCode.comp
        (primrec₂_andCode.comp (Primrec.const cA₀)
          (primrec₂_andCode.comp (primrec₂_andCode.comp (Primrec.const cDom₁)
            ((primrec_relabelFormulaCode (m := 2) hfgTupleP).comp hterm)) (Primrec.const topCode)))
        (Primrec.const cEq)))))).of_eq fun n ↦ ?_
  have htr : I.translateFormula false
      ((&0 : Language.arithmetic.Term γ) =' (n : Language.arithmetic.Term γ)) =
      BoundedFormula.relabelVars _root_.id (I.tupleFormulaEx
        (Fin.cases (&0) (fun _ ↦ (n : Language.arithmetic.Term γ))) I.eqFormula) := rfl
  rw [SyntacticInterpretation.numeralFormula_def, encodeBoundedFormula_inf, htr,
    ← relabelFormulaCode_relabelVars _root_.id hfgId,
    SyntacticInterpretation.tupleFormulaEx_def, exs_two_eq, listInf_pair_eq]
  have hcases0 : (Fin.cases (&0 : Language.arithmetic.Term γ)
      (fun _ ↦ ((n : ℕ) : Language.arithmetic.Term γ)) (0 : Fin 2)) = &0 := rfl
  have hcases1 : (Fin.cases (&0 : Language.arithmetic.Term γ)
      (fun _ ↦ ((n : ℕ) : Language.arithmetic.Term γ)) (1 : Fin 2)) =
      (n : Language.arithmetic.Term γ) := rfl
  simp only [hcases0, hcases1, encodeBoundedFormula_ex, encodeBoundedFormula_inf,
    encodeBoundedFormula_top, relabelFormulaCode_relabelVars gTuple hfgTuple,
    cDomOut, cA₀, cDom₁, cEq, fgId, gTuple]

/-- Gödel code constructor for `I.atNumeral φ n` given `c = encodeBoundedFormula φ` and `n`. -/
def atNumeralCode {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (c n : ℕ) : ℕ :=
  exCode (andCode (encodeBoundedFormula (I.numeralFormula n)) c)

/-- Definitional unfolding of `atNumeralCode`. -/
theorem atNumeralCode_def {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (c n : ℕ) :
    atNumeralCode I c n = exCode (andCode (encodeBoundedFormula (I.numeralFormula n)) c) := rfl

/-- `atNumeralCode I` is binary primitive recursive. -/
theorem primrec₂_atNumeralCode {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) :
    Primrec₂ (atNumeralCode I) :=
  primrec_exCode.comp (primrec₂_andCode.comp
    ((primrec_encodeBoundedFormula_numeralFormula I).comp Primrec.snd) Primrec.fst)

/-- Evaluating `atNumeralCode I` on `encodeBoundedFormula φ` and `n` yields
`encodeSentence (I.atNumeral φ n)`. -/
@[simp, grind =]
theorem atNumeralCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic)
    (φ : L.BoundedFormula Empty 1) (n : ℕ) :
    atNumeralCode I (encodeBoundedFormula φ) n = encodeSentence (I.atNumeral φ n) := by
  rw [atNumeralCode_def, encodeSentence_def, encodeFormula_def,
    SyntacticInterpretation.atNumeral_def, encodeBoundedFormula_ex, encodeBoundedFormula_inf]

/-- For every unary formula `φ`, `n ↦ encodeSentence (I.atNumeral φ n)` is computable. -/
theorem computable_encodeSentence_atNumeral {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (φ : L.BoundedFormula Empty 1) :
    Computable fun n ↦ encodeSentence (I.atNumeral φ n) :=
  ((primrec₂_atNumeralCode I).comp (Primrec.const (encodeBoundedFormula φ)) Primrec.id).to_comp

/-- Diagonal substitution code function `diagCode I : ℕ → ℕ` sending `encodeBoundedFormula φ` to
`encodeSentence (I.atNumeral φ (encodeBoundedFormula φ))`. -/
def diagCode {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (c : ℕ) : ℕ :=
  atNumeralCode I c c

/-- Definitional unfolding of `diagCode`. -/
theorem diagCode_def {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (c : ℕ) :
    diagCode I c = atNumeralCode I c c := rfl

/-- `diagCode I` is primitive recursive. -/
theorem primrec_diagCode {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) :
    Primrec (diagCode I) :=
  (primrec₂_atNumeralCode I).comp Primrec.id Primrec.id

/-- `diagCode I` is computable. -/
theorem computable_diagCode {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) :
    Computable (diagCode I) :=
  (primrec_diagCode I).to_comp

/-- Evaluating `diagCode I` at `encodeBoundedFormula φ` computes the Gödel code of the diagonal
sentence `I.atNumeral φ (encodeBoundedFormula φ)`. -/
@[simp, grind =]
theorem diagCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (φ : L.BoundedFormula Empty 1) :
    diagCode I (encodeBoundedFormula φ) =
      encodeSentence (I.atNumeral φ (encodeBoundedFormula φ)) :=
  atNumeralCode_encodeBoundedFormula I φ (encodeBoundedFormula φ)

end NumeralAndDiagonalCoding

namespace Theory

section TarskiUndefinability

private lemma fin_snoc_one_tr {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_two_tr {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_three_tr {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma realize_domAt_tr {L L' : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (I : L.SyntacticInterpretation L') (i : Fin k) (xs : Fin k → M) :
    (BoundedFormula.relabelVars (fun _ ↦ Sum.inr i) I.domFormula).Realize Empty.elim xs ↔
      xs i ∈ I.domSet M := by
  rw [BoundedFormula.realize_relabelVars, SyntacticInterpretation.mem_domSet_iff]; rfl

private lemma realize_eqAt_tr {L L' : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (I : L.SyntacticInterpretation L') (i j : Fin k) (xs : Fin k → M) :
    (BoundedFormula.relabelVars (Fin.cases (Sum.inr i) fun _ ↦ Sum.inr j)
      I.eqFormula).Realize Empty.elim xs ↔
      I.eqFormula.Realize (Fin.cases (xs i) fun _ ↦ xs j) default := by
  rw [BoundedFormula.realize_relabelVars]
  exact iff_of_eq (congrArg (I.eqFormula.Realize · default)
    (funext fun u ↦ Fin.cases rfl (fun _ ↦ rfl) u))

private lemma realize_subst1_tr {L : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 1) (t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] := by
  rw [BoundedFormula.realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl))

private lemma realize_subst2_tr {L : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 2) (t₀ t₁ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [BoundedFormula.realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl))

private lemma realize_translate_empty {L L' : Language} {M N : Type*}
    [L.Structure M] [L'.Structure N] {I : L.SyntacticInterpretation L'} {πM : M → N}
    (J : I.Interprets M N πM) {k : ℕ} (ψ : L'.BoundedFormula Empty k) {xs : Fin k → M}
    (hxs : ∀ i, xs i ∈ I.domSet M) :
    (I.translateFormula false ψ).Realize Empty.elim xs ↔ ψ.Realize Empty.elim (πM ∘ xs) := by
  rw [I.realize_translateFormula_iff J ψ false (fun e ↦ e.elim) hxs,
    Subsingleton.elim (πM ∘ Empty.elim) Empty.elim]

/-- **Tarski's Undefinability of Truth**: if `T` is a satisfiable theory in a computable language
`L` that interprets `FirstOrder.Arithmetic.theoryR` via `I`, then there is no unary `L`-formula `τ`
(not even a non-extensional one) such that `T ⊨ᵇ (σ ⇔ I.atNumeral τ (encodeSentence σ))` for every
`L`-sentence `σ`. -/
theorem not_exists_truthPredicate_of_interpretsVia_theoryR {L : Language.{0, 0}}
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (hsat : T.IsSatisfiable) (hI : T.InterpretsVia FirstOrder.Arithmetic.theoryR I) :
    ¬ ∃ τ : L.BoundedFormula Empty 1,
      ∀ σ : L.Sentence, T ⊨ᵇ (σ ⇔ I.atNumeral τ (encodeSentence σ)) := by
  rintro ⟨τ, hτ⟩; obtain ⟨M⟩ := hsat
  let hV := hI.validIn_of_models M
  let N := I.InterpretedQuotient M hV.equivalence
  let _ : Language.arithmetic.Structure N := hV.quotientStructure
  have _ : N ⊨ FirstOrder.Arithmetic.theoryR := hI.models_quotient M
  have J : I.Interprets M N hV.proj := hV.interprets_quotient
  obtain ⟨δ, hδ⟩ := FirstOrder.Arithmetic.exists_functional_rep_of_computable.{0}
    (computable_diagCode I)
  let domY : L.BoundedFormula Empty 2 :=
    BoundedFormula.relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula
  let domZ : L.BoundedFormula Empty 3 :=
    BoundedFormula.relabelVars (fun _ ↦ Sum.inr (2 : Fin 3)) I.domFormula
  let eqZY : L.BoundedFormula Empty 3 :=
    BoundedFormula.relabelVars (Fin.cases (Sum.inr (2 : Fin 3)) fun _ ↦ Sum.inr (1 : Fin 3))
      I.eqFormula
  let θ : L.BoundedFormula Empty 1 :=
    ∀' (domY ⟹ (I.translateFormula false δ ⟹ ∼(∃' (domZ ⊓ eqZY ⊓ τ.substBound ![&2]))))
  have hθ_at : ∀ n : ℕ, (M ⊨ I.atNumeral θ n) ↔ ¬ (M ⊨ I.atNumeral τ (diagCode I n)) := by
    intro n
    have hθ_elem : ∀ x ∈ I.domSet M, hV.proj x = FirstOrder.Arithmetic.evalNumeral N n →
        (θ.Realize Empty.elim ![x] ↔ ¬ (M ⊨ I.atNumeral τ (diagCode I n))) := by
      intro x hx hπx
      simp only [θ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        fin_snoc_one_tr, fin_snoc_two_tr, domY, domZ, eqZY, realize_domAt_tr, realize_eqAt_tr,
        realize_subst1_tr, Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, I.realize_atNumeral_iff J]
      refine ⟨fun hall ⟨z, hz, hπz, hτz⟩ ↦ ?_, fun hno y hy hδy ⟨z, ⟨⟨hz, heq⟩, hτz⟩⟩ ↦ ?_⟩
      · have hδz : (I.translateFormula false δ).Realize Empty.elim ![x, z] := by
          rw [realize_translate_empty J δ (fun i ↦ by fin_cases i; exacts [hx, hz]),
            show hV.proj ∘ ![x, z] = ![FirstOrder.Arithmetic.evalNumeral N n, hV.proj z] by
              ext i; fin_cases i; exacts [hπx, rfl], hδ]
          exact hπz
        exact hall z hz hδz ⟨z, ⟨⟨hz, (J.eqFormula_iff hz hz).mpr rfl⟩, hτz⟩⟩
      · rw [realize_translate_empty J δ (fun i ↦ by fin_cases i; exacts [hx, hy]),
          show hV.proj ∘ ![x, y] = ![FirstOrder.Arithmetic.evalNumeral N n, hV.proj y] by
            ext i; fin_cases i; exacts [hπx, rfl], hδ] at hδy
        exact hno ⟨z, hz, ((J.eqFormula_iff hz hy).mp heq).trans hδy, hτz⟩
    rw [I.realize_atNumeral_iff J θ n]
    refine ⟨fun ⟨x, hx, hπx, hθx⟩ ↦ (hθ_elem x hx hπx).mp hθx, fun hno ↦ ?_⟩
    obtain ⟨x, hx, hπx⟩ := J.surjOn_dom (FirstOrder.Arithmetic.evalNumeral N n)
    exact ⟨x, hx, hπx, (hθ_elem x hx hπx).mpr hno⟩
  let ψ : L.Sentence := I.atNumeral θ (encodeBoundedFormula θ)
  have h1 : (M ⊨ ψ) ↔ ¬ (M ⊨ I.atNumeral τ (encodeSentence ψ)) := by
    simpa only [ψ, diagCode_encodeBoundedFormula] using hθ_at (encodeBoundedFormula θ)
  have h2 : (M ⊨ ψ) ↔ (M ⊨ I.atNumeral τ (encodeSentence ψ)) :=
    (realize_sentence_iff_iff M _ _).mp ((hτ ψ).realize_sentence M)
  exact iff_not_self (h2.symm.trans h1)

/-- Corollary of Tarski's Undefinability of Truth: no satisfiable theory `T` interpreting
`FirstOrder.Arithmetic.theoryR` via `I` admits a truth predicate for `Set.univ`. -/
theorem not_hasTruthPredicateFor_univ_of_interpretsVia_theoryR {L : Language.{0, 0}}
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (hsat : T.IsSatisfiable) (hI : T.InterpretsVia FirstOrder.Arithmetic.theoryR I)
    (τ : L.BoundedFormula Empty 1) : ¬ T.HasTruthPredicateFor I Set.univ τ := fun h ↦
  not_exists_truthPredicate_of_interpretsVia_theoryR hsat hI
    ⟨τ, fun σ ↦ h.2 σ (Set.mem_univ σ)⟩

end TarskiUndefinability

/-! ### 3. Rosser Provability from `T₀^{Craig} + (Γ ∩ τ)` and Truth Promotion -/

section RosserTruth

private lemma lt_encode_list_nat {l : List ℕ} {u : ℕ} (hu : u ∈ l) :
    u < Encodable.encode l := by
  induction l with
  | nil => cases hu
  | cons a t ih =>
    change u < (Nat.pair a (Encodable.encode t)).succ
    have h := Nat.unpair_add_le (Nat.pair a (Encodable.encode t))
    rw [Nat.unpair_pair] at h
    rcases List.mem_cons.mp hu with rfl | hut
    · omega
    · have := ih hut; omega

private lemma lt_of_mem_ofNat_list {a u : ℕ} (hu : u ∈ Denumerable.ofNat (List ℕ) a) : u < a := by
  have h := lt_encode_list_nat hu
  rwa [Denumerable.encode_ofNat] at h

private lemma le_of_mem_ofNat_unpair_snd {π₀ u : ℕ}
    (hu : u ∈ Denumerable.ofNat (List ℕ) π₀.unpair.2) : u ≤ π₀ := by
  have h1 : u < π₀.unpair.2 := lt_of_mem_ofNat_list hu
  have h2 := Nat.unpair_add_le π₀
  omega

private noncomputable def craigConsBool {L : Language.{0, 0}} [ComputableLanguage L]
    (T₀ : L.Theory) (hT₀ : T₀.IsRE) : ℕ → ℕ → Bool :=
  Classical.choose
    (rePred_iff_exists_primrec₂_bool.mp
      (isRE_consequenceCodes_of_isRE (T₀.isRE_craigAxiomatization hT₀)))

private lemma primrec₂_craigConsBool {L : Language.{0, 0}} [ComputableLanguage L]
    (T₀ : L.Theory) (hT₀ : T₀.IsRE) : Primrec₂ (craigConsBool T₀ hT₀) :=
  (Classical.choose_spec
    (rePred_iff_exists_primrec₂_bool.mp
      (isRE_consequenceCodes_of_isRE (T₀.isRE_craigAxiomatization hT₀)))).1

private lemma craigConsBool_encodeSentence_iff {L : Language.{0, 0}} [ComputableLanguage L]
    (T₀ : L.Theory) (hT₀ : T₀.IsRE) (σ : L.Sentence) :
    (T₀ ⊨ᵇ σ) ↔ ∃ p : ℕ, craigConsBool T₀ hT₀ (encodeSentence σ) p = true := by
  have hspec := (Classical.choose_spec
    (rePred_iff_exists_primrec₂_bool.mp
      (isRE_consequenceCodes_of_isRE (T₀.isRE_craigAxiomatization hT₀)))).2 (encodeSentence σ)
  rw [← T₀.models_craigAxiomatization_iff hT₀ σ,
    ← consequenceCodes_encodeSentence_iff (T₀.craigAxiomatization hT₀) σ]
  exact hspec

private lemma computablePred_listMemNat : ComputablePred fun r : List ℕ × ℕ ↦ r.2 ∈ r.1 :=
  (PrimrecRel.exists_mem_list (R := fun (a b : ℕ) ↦ a = b) Primrec.eq).computablePred.of_eq
    fun _ ↦ by simp

private def rosserMemPred (q : ℕ × ℕ) : Prop :=
  q.2 ∈ Denumerable.ofNat (List ℕ) q.1.unpair.2

private lemma computablePred_rosserMemPred : ComputablePred rosserMemPred := by
  classical
  exact (Computable.computablePred (computablePred_listMemNat.decide.comp
    (((Primrec.ofNat (List ℕ)).comp
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).to_comp.pair
      Computable.snd))).of_eq fun _ ↦ Iff.rfl

private def rosserSynPred {L : Language.{0, 0}} [ComputableLanguage L]
    (T₀ : L.Theory) (hT₀ : T₀.IsRE) (Γ : Set L.Sentence) (q : ℕ × ℕ) : Prop :=
  craigConsBool T₀ hT₀ ((Denumerable.ofNat (List ℕ) q.1.unpair.2).foldr impCode q.2)
      q.1.unpair.1 = true ∧
    ∀ u ∈ Denumerable.ofNat (List ℕ) q.1.unpair.2, theoryCodes L Γ u

private lemma computablePred_rosserSynPred {L : Language.{0, 0}} [ComputableLanguage L]
    (T₀ : L.Theory) (hT₀ : T₀.IsRE) (Γ : Set L.Sentence)
    (hΓ : ComputablePred (theoryCodes L Γ)) :
    ComputablePred (rosserSynPred T₀ hT₀ Γ) := by
  classical
  have hfold : Primrec fun q : ℕ × ℕ ↦
      (Denumerable.ofNat (List ℕ) q.1.unpair.2).foldr impCode q.2 :=
    Primrec.list_foldr
      ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
      Primrec.snd
      (primrec₂_impCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have h1 : ComputablePred fun q : ℕ × ℕ ↦
      craigConsBool T₀ hT₀ ((Denumerable.ofNat (List ℕ) q.1.unpair.2).foldr impCode q.2)
        q.1.unpair.1 = true :=
    Computable.computablePred ((primrec₂_craigConsBool T₀ hT₀).to_comp.comp hfold.to_comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).to_comp)
  have hbad : ComputablePred fun r : ℕ × ℕ ↦
      r.2 ∈ Denumerable.ofNat (List ℕ) r.1 ∧ ¬ theoryCodes L Γ r.2 :=
    (Computable.computablePred (computablePred_listMemNat.decide.comp
      (((Primrec.ofNat (List ℕ)).comp Primrec.fst).to_comp.pair Computable.snd))).and
      (Computable.computablePred (hΓ.not.decide.comp Computable.snd))
  have hall : ComputablePred fun a : ℕ ↦ ∀ u ∈ Denumerable.ofNat (List ℕ) a, theoryCodes L Γ u := by
    have hex : ComputablePred fun a : ℕ ↦
        ∃ u < a, u ∈ Denumerable.ofNat (List ℕ) a ∧ ¬ theoryCodes L Γ u :=
      Computable.computablePred
        ((ComputablePred.exists_lt
          (p := fun a u ↦ u ∈ Denumerable.ofNat (List ℕ) a ∧ ¬ theoryCodes L Γ u)
          hbad).decide.comp (Computable.id.pair Computable.id))
    refine hex.not.of_eq fun a ↦ ?_
    push Not
    exact ⟨fun h u hu ↦ h u (lt_of_mem_ofNat_list hu) hu, fun h u _ hu ↦ h u hu⟩
  exact (h1.and (Computable.computablePred (hall.decide.comp
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to_comp))).of_eq fun _ ↦ Iff.rfl

private def prfFormulaAux {L : Language.{0, 0}}
    (I : L.SyntacticInterpretation Language.arithmetic) (τ : L.BoundedFormula Empty 1)
    (φSyn φMem : Language.arithmetic.BoundedFormula Empty 2) : L.BoundedFormula Empty 2 :=
  I.translateFormula false φSyn ⊓
    ∀' (BoundedFormula.relabelVars (fun _ ↦ Sum.inr (2 : Fin 3)) I.domFormula ⟹
      (I.translateFormula false (Term.le (&2) (&0) ⊓ φMem.substBound ![&0, &2]) ⟹
        τ.substBound ![&2]))

private def rosserFormulaAux {L : Language.{0, 0}}
    (I : L.SyntacticInterpretation Language.arithmetic)
    (prf : L.BoundedFormula Empty 2)
    (φNeg : Language.arithmetic.BoundedFormula Empty 2) : L.BoundedFormula Empty 1 :=
  ∃' (BoundedFormula.relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula ⊓
    prf.substBound ![&1, &0] ⊓
    ∀' (BoundedFormula.relabelVars (fun _ ↦ Sum.inr (2 : Fin 3)) I.domFormula ⟹
      (I.translateFormula false (φNeg.substBound ![&0, &2]) ⟹
        ∀' (BoundedFormula.relabelVars (fun _ ↦ Sum.inr (3 : Fin 4)) I.domFormula ⟹
          (I.translateFormula false (Term.le (&3) (&1) ⊓ ∼((&3) =' (&1))) ⟹
            ∼(prf.substBound ![&3, &2]))))))

/-- Formal proof predicate `prfFormula T₀ hT₀ Γ hΓ I τ` (`L.BoundedFormula Empty 2` in `(&0 = π,
&1 = x)`), expressing in models interpreting `theoryR` via `I` that `π` codes a proof of `x` from
`T₀^{Craig}` together with finitely many `Γ`-sentences satisfying `τ`. -/
@[no_expose]
noncomputable def prfFormula {L : Language.{0, 0}} [ComputableLanguage L]
    (T₀ : L.Theory) (hT₀ : T₀.IsRE) (Γ : Set L.Sentence)
    (hΓ : ComputablePred (theoryCodes L Γ))
    (I : L.SyntacticInterpretation Language.arithmetic)
    (τ : L.BoundedFormula Empty 1) : L.BoundedFormula Empty 2 :=
  prfFormulaAux I τ
    (Classical.choose (FirstOrder.Arithmetic.exists_strong_rep₂_of_computablePred.{0}
      (computablePred_rosserSynPred T₀ hT₀ Γ hΓ)))
    (Classical.choose (FirstOrder.Arithmetic.exists_strong_rep₂_of_computablePred.{0}
      computablePred_rosserMemPred))

private lemma prfFormula_def {L : Language.{0, 0}} [ComputableLanguage L]
    (T₀ : L.Theory) (hT₀ : T₀.IsRE) (Γ : Set L.Sentence)
    (hΓ : ComputablePred (theoryCodes L Γ))
    (I : L.SyntacticInterpretation Language.arithmetic)
    (τ : L.BoundedFormula Empty 1) :
    prfFormula T₀ hT₀ Γ hΓ I τ = prfFormulaAux I τ
      (Classical.choose (FirstOrder.Arithmetic.exists_strong_rep₂_of_computablePred.{0}
        (computablePred_rosserSynPred T₀ hT₀ Γ hΓ)))
      (Classical.choose (FirstOrder.Arithmetic.exists_strong_rep₂_of_computablePred.{0}
        computablePred_rosserMemPred)) := rfl

/-- Rosser truth formula `rosserTruthFormula T₀ hT₀ Γ hΓ I τ` (`L.BoundedFormula Empty 1` in
`&0 = x`), expressing the existence of a `T₀^{Craig} + (Γ ∩ τ)`-proof `y` of `x` with no strictly
smaller proof `z <_I y` of the syntactic negation `∼x`. -/
@[no_expose]
noncomputable def rosserTruthFormula {L : Language.{0, 0}} [ComputableLanguage L]
    (T₀ : L.Theory) (hT₀ : T₀.IsRE) (Γ : Set L.Sentence)
    (hΓ : ComputablePred (theoryCodes L Γ))
    (I : L.SyntacticInterpretation Language.arithmetic)
    (τ : L.BoundedFormula Empty 1) : L.BoundedFormula Empty 1 :=
  rosserFormulaAux I (prfFormula T₀ hT₀ Γ hΓ I τ)
    (Classical.choose (FirstOrder.Arithmetic.exists_functional_rep_of_computable.{0}
      primrec_negCode.to_comp))

private lemma rosserTruthFormula_def {L : Language.{0, 0}} [ComputableLanguage L]
    (T₀ : L.Theory) (hT₀ : T₀.IsRE) (Γ : Set L.Sentence)
    (hΓ : ComputablePred (theoryCodes L Γ))
    (I : L.SyntacticInterpretation Language.arithmetic)
    (τ : L.BoundedFormula Empty 1) :
    rosserTruthFormula T₀ hT₀ Γ hΓ I τ =
      rosserFormulaAux I (prfFormula T₀ hT₀ Γ hΓ I τ)
        (Classical.choose (FirstOrder.Arithmetic.exists_functional_rep_of_computable.{0}
          primrec_negCode.to_comp)) := rfl

private lemma list_sentences_of_codes {L : Language.{0, 0}} [ComputableLanguage L]
    {Γ : Set L.Sentence} :
    ∀ (uList : List ℕ), (∀ u ∈ uList, theoryCodes L Γ u) →
      ∃ l : List L.Sentence, (∀ α ∈ l, α ∈ Γ) ∧ l.map encodeSentence = uList
  | [], _ => ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  | u :: us, h => by
    obtain ⟨α, hαΓ, rfl⟩ := h u (List.mem_cons_self ..)
    obtain ⟨ls, hlsΓ, hmap⟩ := list_sentences_of_codes us fun v hv ↦ h v (List.mem_cons_of_mem _ hv)
    exact ⟨α :: ls, fun β hβ ↦ (List.mem_cons.mp hβ).elim (· ▸ hαΓ) (hlsΓ β),
      by simp [hmap]⟩

private lemma exists_list_imp_of_models_union {L : Language} {T₀ : L.Theory} {A : Set L.Sentence}
    {σ : L.Sentence} (h : (T₀ ∪ A) ⊨ᵇ σ) :
    ∃ l : List L.Sentence, (∀ α ∈ l, α ∈ A) ∧ T₀ ⊨ᵇ l.foldr BoundedFormula.imp σ := by
  classical
  obtain ⟨F₀, hF₀sub, hF₀mod⟩ := models_iff_finset_models.mp h
  let F : Finset L.Sentence := F₀.filter (· ∈ A)
  have hUF : (T₀ ∪ (F : L.Theory)) ⊨ᵇ σ := by
    refine models_of_models_theory (fun ψ hψ ↦ models_sentence_of_mem ?_) hF₀mod
    rcases hF₀sub hψ with hT₀ψ | hAψ
    · exact Or.inl hT₀ψ
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hψ, hAψ⟩))
  exact ⟨F.toList, fun α hα ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hα)).2,
    (models_union_finset_iff T₀ F F.toList (fun _ ↦ Finset.mem_toList) σ).mp hUF⟩

private lemma prfFormulaAux_congr_snd {L : Language.{0, 0}}
    {I : L.SyntacticInterpretation Language.arithmetic} {τ : L.BoundedFormula Empty 1}
    {φSyn φMem : Language.arithmetic.BoundedFormula Empty 2}
    {M N : Type} [L.Structure M] [Language.arithmetic.Structure N] {πM : M → N}
    (J : I.Interprets M N πM) {y x₁ x₂ : M}
    (hy : y ∈ I.domSet M) (hx₁ : x₁ ∈ I.domSet M) (hx₂ : x₂ ∈ I.domSet M) (hπx : πM x₁ = πM x₂) :
    (prfFormulaAux I τ φSyn φMem).Realize Empty.elim ![y, x₁] ↔
      (prfFormulaAux I τ φSyn φMem).Realize Empty.elim ![y, x₂] := by
  let _ := FirstOrder.Arithmetic.leOfStructure N
  simp only [prfFormulaAux, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, fin_snoc_two_tr, realize_domAt_tr, realize_subst1_tr,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  refine and_congr ?_ (forall_congr' fun u ↦ imp_congr_right fun hu ↦ imp_congr_left ?_)
  · rw [realize_translate_empty J φSyn (fun i ↦ by fin_cases i; exacts [hy, hx₁]),
      realize_translate_empty J φSyn (fun i ↦ by fin_cases i; exacts [hy, hx₂])]
    exact iff_of_eq (congrArg (φSyn.Realize _) (funext fun i ↦ by fin_cases i; exacts [rfl, hπx]))
  · rw [realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hy, hx₁, hu]),
      realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hy, hx₂, hu])]
    simp only [BoundedFormula.realize_inf, Term.realize_le, realize_subst2_tr, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]

/-- `rosserTruthFormula` is always `I`-extensional over any theory `T` proving
`I.validityTheory`. -/
theorem isExtensional_rosserTruthFormula {L : Language.{0, 0}} [ComputableLanguage L]
    {T T₀ : L.Theory} (hT₀ : T₀.IsRE) {Γ : Set L.Sentence} (hΓ : ComputablePred (theoryCodes L Γ))
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hV : ∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) (τ : L.BoundedFormula Empty 1) :
    I.IsExtensional T (rosserTruthFormula T₀ hT₀ Γ hΓ I τ) := by
  rw [I.isExtensional_iff, models_sentence_iff]; intro M
  have hVM : I.ValidIn M := (SyntacticInterpretation.models_validityTheory_iff I M).mp <|
    (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (hV σ hσ).realize_sentence M
  let N := I.InterpretedQuotient M hVM.equivalence
  let _ : Language.arithmetic.Structure N := hVM.quotientStructure
  let _ := FirstOrder.Arithmetic.leOfStructure N
  have J : I.Interprets M N hVM.proj := hVM.interprets_quotient
  rw [SyntacticInterpretation.realize_extensionalitySentence_iff]; intro x₁ x₂ hx₁ hx₂ heq
  have hπx : hVM.proj x₁ = hVM.proj x₂ := (J.eqFormula_iff hx₁ hx₂).mp heq
  rw [rosserTruthFormula_def, prfFormula_def]
  simp only [rosserFormulaAux, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    fin_snoc_one_tr, fin_snoc_two_tr, fin_snoc_three_tr, realize_domAt_tr, realize_subst2_tr,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine exists_congr fun y ↦ ?_
  rw [and_assoc, and_assoc]
  refine and_congr_right fun hy ↦ and_congr (prfFormulaAux_congr_snd J hy hx₁ hx₂ hπx)
    (forall_congr' fun x' ↦ imp_congr_right fun hx' ↦ imp_congr ?_
      (forall_congr' fun z ↦ imp_congr_right fun hz ↦ imp_congr_left ?_))
  · rw [realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hx₁, hy, hx']),
      realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hx₂, hy, hx'])]
    simp only [realize_subst2_tr, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hπx]
  · rw [realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hx₁, hy, hx', hz]),
      realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hx₂, hy, hx', hz])]
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not, Term.realize_le,
      BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_one, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]

private lemma prfFormula_evalNumeral_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {T T₀ : L.Theory} (hT₀ : T₀.IsRE) {Γ : Set L.Sentence} (hΓ : ComputablePred (theoryCodes L Γ))
    {I : L.SyntacticInterpretation Language.arithmetic} {τ : L.BoundedFormula Empty 1}
    (hτ : T.HasTruthPredicateFor I Γ τ) {M N : Type} [Nonempty M] [L.Structure M] [M ⊨ T]
    [Language.arithmetic.Structure N] [N ⊨ FirstOrder.Arithmetic.theoryR] {πM : M → N}
    (J : I.Interprets M N πM) {y x : M} (hy : y ∈ I.domSet M) (hx : x ∈ I.domSet M) (π₀ c₀ : ℕ)
    (hπy : πM y = FirstOrder.Arithmetic.evalNumeral N π₀)
    (hπx : πM x = FirstOrder.Arithmetic.evalNumeral N c₀) :
    (prfFormula T₀ hT₀ Γ hΓ I τ).Realize Empty.elim ![y, x] ↔
      rosserSynPred T₀ hT₀ Γ (π₀, c₀) ∧
        ∀ k ∈ Denumerable.ofNat (List ℕ) π₀.unpair.2, M ⊨ I.atNumeral τ k := by
  let _ := FirstOrder.Arithmetic.leOfStructure N
  let φSyn := Classical.choose (FirstOrder.Arithmetic.exists_strong_rep₂_of_computablePred.{0}
    (computablePred_rosserSynPred T₀ hT₀ Γ hΓ))
  have hφSyn := Classical.choose_spec
    (FirstOrder.Arithmetic.exists_strong_rep₂_of_computablePred.{0}
      (computablePred_rosserSynPred T₀ hT₀ Γ hΓ)) N
  let φMem := Classical.choose (FirstOrder.Arithmetic.exists_strong_rep₂_of_computablePred.{0}
    computablePred_rosserMemPred)
  have hφMem := Classical.choose_spec
    (FirstOrder.Arithmetic.exists_strong_rep₂_of_computablePred.{0}
      computablePred_rosserMemPred) N
  have hextM : M ⊨ I.extensionalitySentence τ :=
    ((I.isExtensional_iff T τ).mp hτ.1).realize_sentence M
  rw [SyntacticInterpretation.realize_extensionalitySentence_iff] at hextM
  rw [prfFormula_def]
  simp only [prfFormulaAux, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, fin_snoc_two_tr, realize_domAt_tr, realize_subst1_tr,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hSynIff : (I.translateFormula false φSyn).Realize Empty.elim ![y, x] ↔
      rosserSynPred T₀ hT₀ Γ (π₀, c₀) := by
    rw [realize_translate_empty J φSyn (fun i ↦ by fin_cases i; exacts [hy, hx]),
      show πM ∘ ![y, x] =
        ![FirstOrder.Arithmetic.evalNumeral N π₀, FirstOrder.Arithmetic.evalNumeral N c₀] by
        ext i; fin_cases i; exacts [hπy, hπx] ]
    exact hφSyn π₀ c₀
  refine and_congr hSynIff ⟨fun hall k hk ↦ ?_, fun hmem u hu hprem ↦ ?_⟩
  · obtain ⟨u, hu, hπu⟩ := J.surjOn_dom (FirstOrder.Arithmetic.evalNumeral N k)
    rw [I.realize_atNumeral_iff J τ k]
    refine ⟨u, hu, hπu, hall u hu ?_⟩
    rw [realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hy, hx, hu])]
    simp only [BoundedFormula.realize_inf, Term.realize_le, realize_subst2_tr,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hπy, hπu,
      FirstOrder.Arithmetic.leOfStructure_le_iff,
      FirstOrder.Arithmetic.evalNumeral_le_evalNumeral_iff]
    exact ⟨le_of_mem_ofNat_unpair_snd hk, (hφMem π₀ k).mpr hk⟩
  · rw [realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hy, hx, hu])] at hprem
    simp only [BoundedFormula.realize_inf, Term.realize_le, realize_subst2_tr,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hπy,
      FirstOrder.Arithmetic.leOfStructure_le_iff,
      FirstOrder.Arithmetic.relMap_le_evalNumeral_iff] at hprem
    obtain ⟨⟨k, _, hπuk⟩, hmemk⟩ := hprem
    rw [hπuk, hφMem π₀ k] at hmemk
    obtain ⟨u', hu', hπu', hτu'⟩ := (I.realize_atNumeral_iff J τ k).mp (hmem k hmemk)
    exact (hextM u' u hu' hu ((J.eqFormula_iff hu' hu).mpr (hπu'.trans hπuk.symm))).mp hτu'

/-- Standard proof reflection for `prfFormula`: if `y, x ∈ I.domSet M` represent standard numerals
`π₀` and `encodeSentence σ` in a model `N ⊨ theoryR` interpreted in `M ⊨ T`, and `prfFormula`
holds of `(y, x)`, then `M ⊨ σ`. -/
theorem prfFormula_standard_sound {L : Language.{0, 0}} [ComputableLanguage L]
    {T T₀ : L.Theory} {A Γ : Set L.Sentence}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {τ : L.BoundedFormula Empty 1}
    (hequiv : ∀ σ : L.Sentence, (T ⊨ᵇ σ) ↔ ((T₀ ∪ A) ⊨ᵇ σ))
    (hT₀ : T₀.IsRE) (hΓ : ComputablePred (theoryCodes L Γ))
    (hτ : T.HasTruthPredicateFor I Γ τ)
    {M N : Type} [Nonempty M] [L.Structure M] [M ⊨ T]
    [Language.arithmetic.Structure N] [N ⊨ FirstOrder.Arithmetic.theoryR]
    {πM : M → N} (J : I.Interprets M N πM)
    {y x : M} (hy : y ∈ I.domSet M) (hx : x ∈ I.domSet M)
    (π₀ : ℕ) (σ : L.Sentence)
    (hπy : πM y = FirstOrder.Arithmetic.evalNumeral N π₀)
    (hπx : πM x = FirstOrder.Arithmetic.evalNumeral N (encodeSentence σ))
    (hprf : (prfFormula T₀ hT₀ Γ hΓ I τ).Realize Empty.elim ![y, x]) :
    M ⊨ σ := by
  obtain ⟨⟨hrpf, hcodes⟩, htrue⟩ :=
    (prfFormula_evalNumeral_iff hT₀ hΓ hτ J hy hx π₀ (encodeSentence σ) hπy hπx).mp hprf
  obtain ⟨l, hlΓ, hmap⟩ := list_sentences_of_codes _ hcodes
  rw [← hmap, ← encodeSentence_foldr_imp l σ] at hrpf
  have hT₀mod : T₀ ⊨ᵇ l.foldr BoundedFormula.imp σ :=
    (craigConsBool_encodeSentence_iff T₀ hT₀ _).mpr ⟨π₀.unpair.1, hrpf⟩
  have hTmod : T ⊨ᵇ l.foldr BoundedFormula.imp σ :=
    (hequiv _).mpr (models_of_models_theory
      (fun _ hψ ↦ models_sentence_of_mem (Set.subset_union_left hψ)) hT₀mod)
  have hMfold := hTmod.realize_sentence M
  change BoundedFormula.Realize (l.foldr BoundedFormula.imp σ) default default at hMfold
  rw [BoundedFormula.realize_foldr_imp] at hMfold
  refine hMfold fun α hαl ↦ (hτ.realize_iff_atNumeral M (hlΓ α hαl)).mpr ?_
  exact htrue (encodeSentence α) (hmap ▸ List.mem_map_of_mem hαl)

/-- Standard proof completeness for `prfFormula`: if `T` is complete and `M ⊨ σ`, there exists a
standard proof code `π₀ : ℕ` witnessed by `prfFormula` on all representatives of `(π₀, ⌈σ⌉)`. -/
theorem exists_standard_prfFormula_of_realize {L : Language.{0, 0}} [ComputableLanguage L]
    {T T₀ : L.Theory} {A Γ : Set L.Sentence}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {τ : L.BoundedFormula Empty 1}
    (hcomp : T.IsComplete)
    (hequiv : ∀ σ : L.Sentence, (T ⊨ᵇ σ) ↔ ((T₀ ∪ A) ⊨ᵇ σ))
    (hT₀ : T₀.IsRE) (hAΓ : A ⊆ Γ) (hΓ : ComputablePred (theoryCodes L Γ))
    (hτ : T.HasTruthPredicateFor I Γ τ)
    {M N : Type} [Nonempty M] [L.Structure M] [M ⊨ T]
    [Language.arithmetic.Structure N] [N ⊨ FirstOrder.Arithmetic.theoryR]
    {πM : M → N} (J : I.Interprets M N πM)
    {σ : L.Sentence} (hMσ : M ⊨ σ) :
    ∃ π₀ : ℕ, ∀ {y x : M}, y ∈ I.domSet M → x ∈ I.domSet M →
      πM y = FirstOrder.Arithmetic.evalNumeral N π₀ →
      πM x = FirstOrder.Arithmetic.evalNumeral N (encodeSentence σ) →
      (prfFormula T₀ hT₀ Γ hΓ I τ).Realize Empty.elim ![y, x] := by
  have hUA : (T₀ ∪ A) ⊨ᵇ σ := (hequiv σ).mp ((hcomp.realize_sentence_iff σ M).mp hMσ)
  obtain ⟨l, hlA, hT₀l⟩ := exists_list_imp_of_models_union hUA
  obtain ⟨p₀, hp₀⟩ := (craigConsBool_encodeSentence_iff T₀ hT₀ _).mp hT₀l
  let a₀ : ℕ := Encodable.encode (l.map encodeSentence)
  refine ⟨Nat.pair p₀ a₀, fun {y x} hy hx hπy hπx ↦ ?_⟩
  rw [prfFormula_evalNumeral_iff hT₀ hΓ hτ J hy hx (Nat.pair p₀ a₀) (encodeSentence σ) hπy hπx]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Nat.unpair_pair, a₀, Denumerable.ofNat_encode, ← encodeSentence_foldr_imp]
    exact hp₀
  · simp only [Nat.unpair_pair, a₀, Denumerable.ofNat_encode, List.mem_map]
    rintro _ ⟨α, hαl, rfl⟩
    exact ⟨α, hAΓ (hlA α hαl), rfl⟩
  · simp only [Nat.unpair_pair, a₀, Denumerable.ofNat_encode, List.mem_map]
    rintro _ ⟨α, hαl, rfl⟩
    have hTα : T ⊨ᵇ α := (hequiv α).mpr (models_sentence_of_mem (Or.inr (hlA α hαl)))
    exact (hτ.realize_iff_atNumeral M (hAΓ (hlA α hαl))).mp (hTα.realize_sentence M)

/-- Specification of `rosserTruthFormula`: for a complete theory `T` equivalent to `T₀ ∪ A` with
`T₀` RE, `A ⊆ Γ` decidable, and a partial truth predicate `τ` for `Γ`,
`rosserTruthFormula T₀ hT₀ Γ hΓ I τ` is a full truth predicate for `Set.univ` over `T` relative to
`I`. -/
theorem rosserTruthFormula_hasTruthPredicateFor_univ {L : Language.{0, 0}} [ComputableLanguage L]
    {T T₀ : L.Theory} {A Γ : Set L.Sentence} {I : L.SyntacticInterpretation Language.arithmetic}
    {τ : L.BoundedFormula Empty 1} (hcomp : T.IsComplete)
    (hI : T.InterpretsVia FirstOrder.Arithmetic.theoryR I)
    (hequiv : ∀ σ : L.Sentence, (T ⊨ᵇ σ) ↔ ((T₀ ∪ A) ⊨ᵇ σ))
    (hT₀ : T₀.IsRE) (hAΓ : A ⊆ Γ) (hΓ : ComputablePred (theoryCodes L Γ))
    (hτ : T.HasTruthPredicateFor I Γ τ) :
    T.HasTruthPredicateFor I Set.univ (rosserTruthFormula T₀ hT₀ Γ hΓ I τ) := by
  let ρ := rosserTruthFormula T₀ hT₀ Γ hΓ I τ
  refine ⟨isExtensional_rosserTruthFormula hT₀ hΓ hI.1 τ, fun ψ _ ↦ models_sentence_iff.mpr ?_⟩
  intro M
  let hV := hI.validIn_of_models M
  let N := I.InterpretedQuotient M hV.equivalence
  let _ : Language.arithmetic.Structure N := hV.quotientStructure
  have _ : N ⊨ FirstOrder.Arithmetic.theoryR := hI.models_quotient M
  let _ := FirstOrder.Arithmetic.leOfStructure N
  have J : I.Interprets M N hV.proj := hV.interprets_quotient
  let φNeg := Classical.choose (FirstOrder.Arithmetic.exists_functional_rep_of_computable.{0}
    primrec_negCode.to_comp)
  have hφNeg := Classical.choose_spec
    (FirstOrder.Arithmetic.exists_functional_rep_of_computable.{0} primrec_negCode.to_comp) N
  rw [realize_sentence_iff_iff]
  refine ⟨fun hMψ ↦ ?_, fun hMρ ↦ Classical.byContradiction fun hnotψ ↦ ?_⟩
  · -- Steps (3)–(5): M ⊨ ψ → M ⊨ I.atNumeral ρ (encodeSentence ψ)
    obtain ⟨π₀, hπ₀⟩ := exists_standard_prfFormula_of_realize hcomp hequiv hT₀ hAΓ hΓ hτ J hMψ
    obtain ⟨x, hx, hπx⟩ := J.surjOn_dom (FirstOrder.Arithmetic.evalNumeral N (encodeSentence ψ))
    obtain ⟨y, hy, hπy⟩ := J.surjOn_dom (FirstOrder.Arithmetic.evalNumeral N π₀)
    rw [I.realize_atNumeral_iff J ρ (encodeSentence ψ)]
    refine ⟨x, hx, hπx, ?_⟩
    dsimp only [ρ]; rw [rosserTruthFormula_def]
    simp only [rosserFormulaAux, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      fin_snoc_one_tr, fin_snoc_two_tr, fin_snoc_three_tr, realize_domAt_tr, realize_subst2_tr,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨y, ⟨hy, hπ₀ hy hx hπy hπx⟩, fun x' hx' hneg z hz hlt hprfz ↦ ?_⟩
    rw [realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hx, hy, hx'])] at hneg
    simp only [realize_subst2_tr, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hπx,
      hφNeg] at hneg
    rw [realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hx, hy, hx', hz])] at hlt
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not, Term.realize_le,
      BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, FirstOrder.Arithmetic.leOfStructure_le_iff] at hlt
    rw [hπy, FirstOrder.Arithmetic.relMap_lt_evalNumeral_iff] at hlt
    obtain ⟨k, _, hπzk⟩ := hlt
    have hMnot : M ⊨ ∼ψ := prfFormula_standard_sound hequiv hT₀ hΓ hτ J hz hx' k (∼ψ) hπzk
      (by simpa [encodeSentence_def, encodeFormula_def, encodeBoundedFormula_not] using hneg) hprfz
    exact ((Sentence.realize_not M).mp hMnot) hMψ
  · -- Steps (6)–(7): M ⊨ ∼ψ → ¬ (M ⊨ I.atNumeral ρ (encodeSentence ψ))
    have hMnot : M ⊨ ∼ψ := (Sentence.realize_not M).mpr hnotψ
    obtain ⟨π₀, hπ₀⟩ := exists_standard_prfFormula_of_realize hcomp hequiv hT₀ hAΓ hΓ hτ J hMnot
    obtain ⟨x, hx, hπx, hρx⟩ := (I.realize_atNumeral_iff J ρ (encodeSentence ψ)).mp hMρ
    dsimp only [ρ] at hρx; rw [rosserTruthFormula_def] at hρx
    simp only [rosserFormulaAux, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      fin_snoc_one_tr, fin_snoc_two_tr, fin_snoc_three_tr, realize_domAt_tr, realize_subst2_tr,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons] at hρx
    obtain ⟨y, ⟨hy, hprfy⟩, hnostd⟩ := hρx
    have hy_nonstd : ∀ k : ℕ, hV.proj y ≠ FirstOrder.Arithmetic.evalNumeral N k := fun k hyk ↦
      hnotψ (prfFormula_standard_sound hequiv hT₀ hΓ hτ J hy hx k ψ hyk hπx hprfy)
    have hπ₀_le_y : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
        ![FirstOrder.Arithmetic.evalNumeral N π₀, hV.proj y] := by
      rcases FirstOrder.Arithmetic.relMap_le_evalNumeral_or (hV.proj y) π₀ with hle | hge
      · obtain ⟨k, _, hyk⟩ := (FirstOrder.Arithmetic.relMap_le_evalNumeral_iff _ _).mp hle
        exact False.elim (hy_nonstd k hyk)
      · exact hge
    obtain ⟨x', hx', hπx'⟩ := J.surjOn_dom (FirstOrder.Arithmetic.evalNumeral N (encodeSentence ∼ψ))
    obtain ⟨z, hz, hπz⟩ := J.surjOn_dom (FirstOrder.Arithmetic.evalNumeral N π₀)
    have hneg_xx' : (I.translateFormula false (φNeg.substBound ![&0, &2])).Realize
        Empty.elim ![x, y, x'] := by
      rw [realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hx, hy, hx'])]
      simp only [realize_subst2_tr, Function.comp_apply, Term.realize_var, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        hπx, hπx', encodeSentence_def, encodeFormula_def, encodeBoundedFormula_not]
      exact (hφNeg _ _).mpr rfl
    have hlt_zy : (I.translateFormula false (Term.le (&3) (&1) ⊓ ∼((&3) =' (&1)))).Realize
        Empty.elim ![x, y, x', z] := by
      rw [realize_translate_empty J _ (fun i ↦ by fin_cases i; exacts [hx, hy, hx', hz])]
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not, Term.realize_le,
        BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
        Matrix.cons_val_one, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hπz,
        FirstOrder.Arithmetic.leOfStructure_le_iff]
      exact ⟨hπ₀_le_y, fun heq ↦ hy_nonstd π₀ heq.symm⟩
    exact hnostd x' hx' hneg_xx' z hz hlt_zy (hπ₀ hz hx' hπz hπx')

/-- **Rosser Truth-Promotion Theorem**: if `T` is a complete theory in a computable language `L`
interpreting `FirstOrder.Arithmetic.theoryR` via `I`, and `T` is semantically equivalent to
`T₀ ∪ A` where `T₀` is recursively enumerable, `A ⊆ Γ` for a decidable sentence set `Γ`, and `T`
admits a partial truth predicate `τ` for `Γ`, then `T` admits a full truth predicate `ρ` for
`Set.univ`. -/
theorem exists_rosser_truthPredicate {L : Language.{0, 0}} [ComputableLanguage L]
    {T T₀ : L.Theory} {A Γ : Set L.Sentence} {I : L.SyntacticInterpretation Language.arithmetic}
    {τ : L.BoundedFormula Empty 1} (hcomp : T.IsComplete)
    (hI : T.InterpretsVia FirstOrder.Arithmetic.theoryR I)
    (hequiv : ∀ σ : L.Sentence, (T ⊨ᵇ σ) ↔ ((T₀ ∪ A) ⊨ᵇ σ))
    (hT₀ : T₀.IsRE) (hAΓ : A ⊆ Γ) (hΓ : ComputablePred (theoryCodes L Γ))
    (hτ : T.HasTruthPredicateFor I Γ τ) :
    ∃ ρ : L.BoundedFormula Empty 1, T.HasTruthPredicateFor I Set.univ ρ :=
  ⟨rosserTruthFormula T₀ hT₀ Γ hΓ I τ,
    rosserTruthFormula_hasTruthPredicateFor_univ hcomp hI hequiv hT₀ hAΓ hΓ hτ⟩

end RosserTruth

/-! ### 4. Abstract Rosser Incompleteness and Rosser's First Incompleteness Theorem -/

section RosserIncompleteness

private lemma exists_undecided_of_not_isComplete {L : Language} {T : L.Theory}
    (hsat : T.IsSatisfiable) (hnc : ¬ T.IsComplete) :
    ∃ σ : L.Sentence, ¬ (T ⊨ᵇ σ) ∧ ¬ (T ⊨ᵇ ∼σ) := by
  by_contra h; push Not at h
  exact hnc ⟨hsat, fun σ ↦ Classical.or_iff_not_imp_left.mpr (h σ)⟩

/-- **Abstract Rosser Incompleteness Theorem**: no complete (consistent) theory `T` interpreting
`FirstOrder.Arithmetic.theoryR` via `I` can be semantically equivalent to `T₀ ∪ A` for a
recursively enumerable theory `T₀` and a subset `A ⊆ Γ` of a decidable sentence class `Γ` for
which `T` admits a truth predicate `τ`. -/
theorem not_isComplete_of_interpretsVia_theoryR_of_hasTruthPredicateFor
    {L : Language.{0, 0}} [ComputableLanguage L] {T T₀ : L.Theory} {A Γ : Set L.Sentence}
    {I : L.SyntacticInterpretation Language.arithmetic} {τ : L.BoundedFormula Empty 1}
    (hI : T.InterpretsVia FirstOrder.Arithmetic.theoryR I)
    (hequiv : ∀ σ : L.Sentence, (T ⊨ᵇ σ) ↔ ((T₀ ∪ A) ⊨ᵇ σ))
    (hT₀ : T₀.IsRE) (hAΓ : A ⊆ Γ) (hΓ : ComputablePred (theoryCodes L Γ))
    (hτ : T.HasTruthPredicateFor I Γ τ) : ¬ T.IsComplete := fun hcomp ↦
  let ⟨ρ, hρ⟩ := exists_rosser_truthPredicate hcomp hI hequiv hT₀ hAΓ hΓ hτ
  not_hasTruthPredicateFor_univ_of_interpretsVia_theoryR hcomp.1 hI ρ hρ

/-- Direct union specialization of abstract Rosser incompleteness for `T = T₀ ∪ A`. -/
theorem not_isComplete_union_of_interpretsVia_theoryR_of_hasTruthPredicateFor
    {L : Language.{0, 0}} [ComputableLanguage L] {T₀ : L.Theory} {A Γ : Set L.Sentence}
    {I : L.SyntacticInterpretation Language.arithmetic} {τ : L.BoundedFormula Empty 1}
    (hI : (T₀ ∪ A).InterpretsVia FirstOrder.Arithmetic.theoryR I)
    (hT₀ : T₀.IsRE) (hAΓ : A ⊆ Γ) (hΓ : ComputablePred (theoryCodes L Γ))
    (hτ : (T₀ ∪ A).HasTruthPredicateFor I Γ τ) : ¬ (T₀ ∪ A).IsComplete :=
  not_isComplete_of_interpretsVia_theoryR_of_hasTruthPredicateFor
    hI (fun _ ↦ Iff.rfl) hT₀ hAΓ hΓ hτ

/-- Under `T.IsSatisfiable` and the abstract Rosser incompleteness hypotheses, there exists a
sentence `σ` undecided by `T` (`¬ (T ⊨ᵇ σ) ∧ ¬ (T ⊨ᵇ ∼σ)`). -/
theorem exists_undecided_of_interpretsVia_theoryR_of_hasTruthPredicateFor
    {L : Language.{0, 0}} [ComputableLanguage L] {T T₀ : L.Theory} {A Γ : Set L.Sentence}
    {I : L.SyntacticInterpretation Language.arithmetic} {τ : L.BoundedFormula Empty 1}
    (hsat : T.IsSatisfiable) (hI : T.InterpretsVia FirstOrder.Arithmetic.theoryR I)
    (hequiv : ∀ σ : L.Sentence, (T ⊨ᵇ σ) ↔ ((T₀ ∪ A) ⊨ᵇ σ))
    (hT₀ : T₀.IsRE) (hAΓ : A ⊆ Γ) (hΓ : ComputablePred (theoryCodes L Γ))
    (hτ : T.HasTruthPredicateFor I Γ τ) :
    ∃ σ : L.Sentence, ¬ (T ⊨ᵇ σ) ∧ ¬ (T ⊨ᵇ ∼σ) :=
  exists_undecided_of_not_isComplete hsat
    (not_isComplete_of_interpretsVia_theoryR_of_hasTruthPredicateFor hI hequiv hT₀ hAΓ hΓ hτ)

private lemma computablePred_theoryCodes_empty (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred (theoryCodes L (∅ : Set L.Sentence)) :=
  (Computable.computablePred (p := fun _ : ℕ ↦ false = true) (Computable.const false)).of_eq
    fun _ ↦ by simp

/-- **Rosser's First Incompleteness Theorem**: no recursively enumerable theory `T` in a computable
language `L` that interprets `FirstOrder.Arithmetic.theoryR` is complete (`T.IsComplete`). -/
theorem not_isComplete_of_isRE_of_interprets_theoryR {L : Language.{0, 0}} [ComputableLanguage L]
    {T : L.Theory} (hT : T.IsRE) (hI : T.Interprets FirstOrder.Arithmetic.theoryR) :
    ¬ T.IsComplete :=
  let ⟨I, hI'⟩ := hI
  not_isComplete_of_interpretsVia_theoryR_of_hasTruthPredicateFor hI' (fun σ ↦ by simp) hT
    Set.Subset.rfl (computablePred_theoryCodes_empty L) (hasTruthPredicateFor_empty T I)

/-- Every satisfiable recursively enumerable theory `T` in a computable language `L` interpreting
`FirstOrder.Arithmetic.theoryR` leaves some `L`-sentence `σ` undecided. -/
theorem exists_undecided_of_isRE_of_interprets_theoryR {L : Language.{0, 0}} [ComputableLanguage L]
    {T : L.Theory} (hsat : T.IsSatisfiable) (hT : T.IsRE)
    (hI : T.Interprets FirstOrder.Arithmetic.theoryR) :
    ∃ σ : L.Sentence, ¬ (T ⊨ᵇ σ) ∧ ¬ (T ⊨ᵇ ∼σ) :=
  exists_undecided_of_not_isComplete hsat (not_isComplete_of_isRE_of_interprets_theoryR hT hI)

end RosserIncompleteness

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section NontrivialWitnesses

/-- Positive witness for `Theory.HasTruthPredicateFor`: over `paMinusTheory` (modeled by the
nontrivial carrier `ℕ`), `⊤` is an extensional truth predicate for `{⊤}` under the identity
interpretation. -/
theorem paMinusTheory_hasTruthPredicateFor_singleton_top :
    FirstOrder.Arithmetic.paMinusTheory.HasTruthPredicateFor
      (SyntacticInterpretation.id Language.arithmetic) {⊤} ⊤ := by
  refine ⟨((SyntacticInterpretation.id Language.arithmetic).isExtensional_iff _ ⊤).mpr
    (models_sentence_iff.mpr fun M ↦ ?_), fun σ hσ ↦ ?_⟩
  · rw [SyntacticInterpretation.realize_extensionalitySentence_iff]; intro _ _ _ _ _; rfl
  · rw [Set.mem_singleton_iff.mp hσ]
    refine models_sentence_iff.mpr fun M ↦ ?_
    rw [realize_sentence_iff_iff]
    have hJ := SyntacticInterpretation.interprets_id (L := Language.arithmetic) M
    have hat : M ⊨ (SyntacticInterpretation.id Language.arithmetic).atNumeral ⊤
        (encodeSentence (⊤ : Language.arithmetic.Sentence)) := by
      rw [(SyntacticInterpretation.id Language.arithmetic).realize_atNumeral_iff hJ]
      exact ⟨FirstOrder.Arithmetic.evalNumeral M _,
        SyntacticInterpretation.mem_domSet_id _, rfl, BoundedFormula.realize_top.mpr trivial⟩
    exact ⟨fun _ ↦ hat, fun _ ↦ by simp [Sentence.Realize, Formula.Realize]⟩

/-- Existential `[Nontrivial]` positive witness for `Theory.HasTruthPredicateFor`. -/
theorem exists_nontrivial_hasTruthPredicateFor :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.arithmetic.Structure M)
      (T : Language.arithmetic.Theory) (_ : M ⊨ T)
      (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (Γ : Set Language.arithmetic.Sentence) (_ : Γ.Nonempty)
      (τ : Language.arithmetic.BoundedFormula Empty 1), T.HasTruthPredicateFor I Γ τ :=
  ⟨ℕ, inferInstance, inferInstance, FirstOrder.Arithmetic.paMinusTheory, inferInstance,
    SyntacticInterpretation.id Language.arithmetic, {⊤}, Set.singleton_nonempty ⊤, ⊤,
    paMinusTheory_hasTruthPredicateFor_singleton_top⟩

/-- Negative witness for `Theory.HasTruthPredicateFor`: `paMinusTheory` admits no truth predicate
for `Set.univ` relative to `SyntacticInterpretation.id Language.arithmetic`. -/
theorem not_paMinusTheory_hasTruthPredicateFor_univ
    (τ : Language.arithmetic.BoundedFormula Empty 1) :
    ¬ FirstOrder.Arithmetic.paMinusTheory.HasTruthPredicateFor
      (SyntacticInterpretation.id Language.arithmetic) Set.univ τ :=
  not_hasTruthPredicateFor_univ_of_interpretsVia_theoryR (Model.isSatisfiable ℕ)
    (FirstOrder.Arithmetic.robinsonQ_interpretsVia_theoryR.of_entails fun σ hσ ↦
      models_sentence_iff.mpr fun M ↦
        @Theory.realize_sentence_of_mem _ M _ FirstOrder.Arithmetic.robinsonQ
          (FirstOrder.Arithmetic.models_robinsonQ_of_models_paMinusTheory M) σ hσ) τ

/-- Existential `[Nontrivial]` negative witness for `Theory.HasTruthPredicateFor`. -/
theorem exists_nontrivial_not_hasTruthPredicateFor :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.arithmetic.Structure M)
      (T : Language.arithmetic.Theory) (_ : M ⊨ T)
      (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (Γ : Set Language.arithmetic.Sentence) (τ : Language.arithmetic.BoundedFormula Empty 1),
      ¬ T.HasTruthPredicateFor I Γ τ :=
  ⟨ℕ, inferInstance, inferInstance, FirstOrder.Arithmetic.paMinusTheory, inferInstance,
    SyntacticInterpretation.id Language.arithmetic, Set.univ, ⊥,
    not_paMinusTheory_hasTruthPredicateFor_univ ⊥⟩

end NontrivialWitnesses

end Theory

end FirstOrder.Language

namespace FirstOrder.Arithmetic

open FirstOrder.Language

/-- Robinson's arithmetic `robinsonQ` is incomplete. -/
theorem not_isComplete_robinsonQ : ¬ robinsonQ.IsComplete :=
  Theory.not_isComplete_of_isRE_of_interprets_theoryR (Theory.IsRE.of_finite robinsonQ_finite)
    ⟨SyntacticInterpretation.id Language.arithmetic, robinsonQ_interpretsVia_theoryR⟩

/-- Discrete ordered semiring arithmetic `paMinusTheory` ($\mathsf{PA}^-$) is incomplete. -/
theorem not_isComplete_paMinusTheory : ¬ paMinusTheory.IsComplete :=
  Theory.not_isComplete_of_isRE_of_interprets_theoryR (Theory.IsRE.of_finite paMinusTheory_finite)
    paMinusTheory_interprets_theoryR

end FirstOrder.Arithmetic
