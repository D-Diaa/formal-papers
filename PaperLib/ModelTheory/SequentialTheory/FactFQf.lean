module

public import PaperLib.ModelTheory.SequentialTheory.FactFTable

import TauCeti.ModelTheory.Semantics

/-!
# Quantifier-Free Satisfaction and Partial Truth Predicate

This module constructs level-0 (quantifier-free) satisfaction (`qfSatF`), quantifier-free truth
(`qfTrueF`), and a $T$-provable definable cut `seqCutQF` for any sequential theory `T` over a
finite computable language `L : Language.{0, 0}` (`[Finite L.Symbols] [ComputableLanguage L]`)
interpreting `paMinusTheory`. Term subgoals are delegated directly to `seqTermValF` on
`seqCutTerm` from `PaperLib.ModelTheory.SequentialTheory.FactFTerm`.

## Main declarations

- `FirstOrder.Language.qfSatF`: binary `L`-formula `![c, env]` deciding quantifier-free
  formula code `c` under variable environment `env`.
- `FirstOrder.Language.qfTrueF`, `FirstOrder.Language.qfTrueF_def`,
  `FirstOrder.Language.isExtensional_qfTrueF`, `FirstOrder.Language.realize_qfTrueF_iff`:
  unary `L`-formula for quantifier-free truth.
- `FirstOrder.Language.seqCutQF`, `FirstOrder.Language.isDefinableCut_seqCutQF`,
  `FirstOrder.Language.seqCutQF_imp_seqCutTerm`,
  `FirstOrder.Language.seqCutQF_imp_seqCutDepth`,
  `FirstOrder.Language.seqCutQF_realize_of_proj_eq`: $T$-provable definable cut refining
  `seqCutTerm ⊓ seqCutDepth` on which `qfSatF` satisfies the Tarskian compositional clauses
  (`falsum`, `equal`, `rel`, `imp`) and agrees with `BoundedFormula.Realize` on all standard
  quantifier-free formulas (`realize_qfSatF_encodeBoundedFormula_iff`).
- `FirstOrder.Language.hasTruthPredicateFor_qfTrueF`,
  `FirstOrder.Language.hasTruthPredicateFor_qfTrueF_isSigmaStar_zero`,
  `FirstOrder.Language.hasTruthPredicateFor_qfTrueF_isPiStar_zero`: partial truth predicate
  `T.HasTruthPredicateFor I Γ (qfTrueF L I β)` for quantifier-free ($\Sigma_0^* / \Pi_0^*$)
  sentences.
- `FirstOrder.Language.qfSatF_nat_witness`, `FirstOrder.Language.qfTrueF_nat_witness`,
  `FirstOrder.Language.hasTruthPredicateFor_qfTrueF_nat_witness`: `[Nontrivial]` positive and
  negative witnesses on `ℕ` over `peanoTheory`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

section QfSat

universe u v w w'

/-- Binary formula asserting that quantifier-free formula code `c` is satisfied under variable
environment `env` (`![c, env]`). -/
@[no_expose]
noncomputable def qfSatF (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    L.BoundedFormula Empty 2 :=
  domTerm I 0 ⊓
    exsN 2 (domTerm I 3 ⊓ subst3 (isQfTableF L I β) &0 &1 &2 ⊓
      subst3 (extSeqFormula I β) &3 &0 &2 ⊓ transArith1 I isOneF 3)

private lemma realize_qfSatF_iff {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (c env : M) :
    (qfSatF L I β).Realize Empty.elim ![c, env] ↔ c ∈ I.domSet M ∧ ∃ ws b : M,
      b ∈ I.domSet M ∧ IsQfTable L (I := I) (β := β) π c env ws ∧
        (extSeqFormula I β).Realize Empty.elim ![b, c, ws] ∧
        isOneF.Realize Empty.elim ![π b] := by
  rw [qfSatF]; simp only [BoundedFormula.realize_inf, realize_domTerm_iff, realize_exsN_iff,
    realize_subst3_iff, Function.comp_apply, Term.realize_var, Sum.elim_inr, and_assoc]
  refine and_congr_right fun _ ↦ ⟨fun ⟨ys, hb, htbl, hext, hone⟩ ↦ ?_,
    fun ⟨ws, b, hb, htbl, hext, hone⟩ ↦ ?_⟩
  · have hb3 : Fin.addCases (motive := fun _ ↦ M) ![c, env] ys 3 ∈ I.domSet M := hb
    rw [realize_transArith1_iff hI isOneF 3 hb3] at hone
    exact ⟨ys 0, ys 1, hb, (realize_isQfTableF_iff hI c env (ys 0)).mp htbl, hext, hone⟩
  · have hb3 : Fin.addCases (motive := fun _ ↦ M) ![c, env] ![ws, b] 3 ∈ I.domSet M := hb
    refine ⟨![ws, b], hb, (realize_isQfTableF_iff hI c env ws).mpr htbl, hext, ?_⟩
    rw [realize_transArith1_iff hI isOneF 3 hb3]; exact hone

/-- Unary formula asserting that quantifier-free sentence code `c` is true (`![c]`). -/
noncomputable def qfTrueF (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    L.BoundedFormula Empty 1 :=
  ∃' (subst1 (I.numeralFormula 0) &1 ⊓ subst2 (qfSatF L I β) &0 &1)

/-- Definitional unfolding of `qfTrueF`. -/
theorem qfTrueF_def (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    qfTrueF L I β = ∃' (subst1 (I.numeralFormula 0) &1 ⊓ subst2 (qfSatF L I β) &0 &1) := rfl

/-- `T`-provable definable cut of `I` refining `seqCutTerm ⊓ seqCutDepth` on which `qfSatF`
decides quantifier-free formula codes compositionally. -/
@[no_expose]
noncomputable def seqCutQF (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) : L.BoundedFormula Empty 1 :=
  let h := qfInductiveF_ind L hI hSeq
  Classical.choose (I.exists_isDefinableCut_of_inductive hI h.1 h.2.1 h.2.2)

/-- `seqCutQF L I β hI hSeq` is a definable cut of `I` in `T`. -/
@[simp]
theorem isDefinableCut_seqCutQF (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    I.IsDefinableCut T (seqCutQF L I β hI hSeq) :=
  let h := qfInductiveF_ind L hI hSeq
  (Classical.choose_spec (I.exists_isDefinableCut_of_inductive hI h.1 h.2.1 h.2.2)).1

private lemma qfInductive_of_seqCutQF {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c : M} (hc_cut : (seqCutQF L I β hI hSeq).Realize Empty.elim ![c]) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    QfInductiveProp L hI hSeq hV.proj c := by
  let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
  have h := qfInductiveF_ind L hI hSeq
  have himp := ((Classical.choose_spec
    (I.exists_isDefinableCut_of_inductive hI h.1 h.2.1 h.2.2)).2).realize_sentence M
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp] at himp
  have h1 : Fin.snoc (α := fun _ ↦ M) default c = ![c] := by ext i; fin_cases i; rfl
  rw [seqCutQF] at hc_cut
  have hΦ := himp c (by simpa [h1] using hc_cut)
  rw [h1] at hΦ; exact (realize_qfInductiveF_iff hI hSeq hV.interprets_quotient c).mp hΦ

private lemma seqCutQF_forall_imp {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {hI : T.InterpretsVia paMinusTheory I}
    {hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β} (ψ : L.BoundedFormula Empty 1)
    (h : ∀ (M : Type) [Nonempty M] [L.Structure M] [M ⊨ T] (c : M),
      (seqCutQF L I β hI hSeq).Realize Empty.elim ![c] → ψ.Realize Empty.elim ![c]) :
    T ⊨ᵇ ∀' (seqCutQF L I β hI hSeq ⟹ ψ) := by
  rw [Theory.models_sentence_iff]; intro M
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp]
  intro c hc; have h1 : Fin.snoc (α := fun _ ↦ M) default c = ![c] := by ext i; fin_cases i; rfl
  rw [h1] at hc ⊢; exact h (↑M) c hc

/-- `seqCutQF` refines `seqCutTerm` over `T`. -/
theorem seqCutQF_imp_seqCutTerm (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    T ⊨ᵇ ∀' (seqCutQF L I β hI hSeq ⟹ seqCutTerm L I β hI hSeq) :=
  seqCutQF_forall_imp _ fun _ _ _ _ _ hc ↦ (qfInductive_of_seqCutQF hI hSeq hc).1

/-- `seqCutQF` refines `seqCutDepth` over `T`. -/
theorem seqCutQF_imp_seqCutDepth (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    T ⊨ᵇ ∀' (seqCutQF L I β hI hSeq ⟹ seqCutDepth I β hI hSeq) :=
  seqCutQF_forall_imp _ fun _ _ _ _ _ hc ↦ (qfInductive_of_seqCutQF hI hSeq hc).2.1

/-- Any domain element `cm ∈ I.domSet M` projecting to a standard numeral belongs to
`seqCutQF L I β hI hSeq`. -/
theorem seqCutQF_realize_of_proj_eq {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] (c : ℕ) {cm : M} (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure c) :
    (seqCutQF L I β hI hSeq).Realize Empty.elim ![cm] := by
  let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
  have hCut := isDefinableCut_seqCutQF L I β hI hSeq
  obtain ⟨cm', hcm', hπcm', hcm'_cut⟩ := hCut.evalNumeral_mem hI M c
  have hextM := (I.realize_extensionalitySentence_iff M _).mp (hCut.1.realize_sentence M)
  exact (hextM cm' cm hcm' hcm ((hV.interprets_quotient.eqFormula_iff hcm' hcm).mpr
    (hπcm'.trans hπc.symm))).mp hcm'_cut

private lemma seqCutQF_downward_of_lt {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c a : M} (hc_cut : (seqCutQF L I β hI hSeq).Realize Empty.elim ![c])
    (ha : a ∈ I.domSet M)
    (hlt : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      hV.proj a < hV.proj c) :
    (seqCutQF L I β hI hSeq).Realize Empty.elim ![a] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := linearOrderOfPaMinus Q; let _ := commSemiringOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  exact (I.realize_cutDownwardClosedSentence_iff hV.interprets_quotient
    (seqCutQF L I β hI hSeq)).mp
    ((isDefinableCut_seqCutQF L I β hI hSeq).2.2.2.2.2.2.realize_sentence M)
    c a (qfInductive_of_seqCutQF hI hSeq hc_cut).2.2.1 ha hc_cut (by rw [relMap_le]; exact hlt.le)

/-- Congruence of `qfSatF` with respect to `I`-equivalence on the formula-code argument. -/
theorem qfSatF_congr {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N]
    {π : M → N} (hI : I.Interprets M N π) {c₁ c₂ : M} (hc₁ : c₁ ∈ I.domSet M)
    (hc₂ : c₂ ∈ I.domSet M) (hπc : π c₁ = π c₂) (env : M) :
    (qfSatF L I β).Realize Empty.elim ![c₁, env] ↔
      (qfSatF L I β).Realize Empty.elim ![c₂, env] := by
  rw [realize_qfSatF_iff hI, realize_qfSatF_iff hI]; simp only [hc₁, hc₂, true_and]
  refine exists₂_congr fun ws b ↦ and_congr_right fun _ ↦ and_congr
    (by rw [isQfTable_iff, isQfTable_iff]; simp only [hc₁, hc₂, hπc, true_and])
    (and_congr_left fun _ ↦ realize_extSeqFormula_congr hI hc₁ hc₂ hπc)

private lemma qfSatF_iff_isOneF_of_mem_seqCutQF {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c env ws b : M} (hc_cut : (seqCutQF L I β hI hSeq).Realize Empty.elim ![c])
    (hb : b ∈ I.domSet M)
    (htbl : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      IsQfTable L (I := I) (β := β) hV.proj c env ws)
    (heb : (extSeqFormula I β).Realize Empty.elim ![b, c, ws]) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    (qfSatF L I β).Realize Empty.elim ![c, env] ↔ isOneF.Realize Empty.elim ![hV.proj b] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  obtain ⟨_, _, hc, hΦ⟩ := qfInductive_of_seqCutQF hI hSeq hc_cut
  refine ⟨fun hsat ↦ ?_, fun hone ↦
    (realize_qfSatF_iff hIM c env).mpr ⟨hc, ws, b, hb, htbl, heb, hone⟩⟩
  obtain ⟨_, ws', b', hb', htbl', heb', hone'⟩ := (realize_qfSatF_iff hIM c env).mp hsat
  rwa [(hΦ env).2 ws ws' htbl htbl' c hc ((relMap_le _).mpr le_rfl) b b' hb hb' heb heb']

private lemma exists_satCell_of_mem_seqCutQF {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c : M} (hc_cut : (seqCutQF L I β hI hSeq).Realize Empty.elim ![c]) (env : M) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    ∃ ws b : M, b ∈ I.domSet M ∧ SatCellProp L (I := I) (β := β) hV.proj c env ws b ∧
      ((qfSatF L I β).Realize Empty.elim ![c, env] ↔
        isOneF.Realize Empty.elim ![hV.proj b]) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  obtain ⟨_, _, hc, hΦ⟩ := qfInductive_of_seqCutQF hI hSeq hc_cut
  obtain ⟨ws, htbl⟩ := (hΦ env).1
  obtain ⟨b, hb, heb, hcell⟩ := (htbl.2 c hc ((relMap_le _).mpr le_rfl)).1
  exact ⟨ws, b, hb, hcell, qfSatF_iff_isOneF_of_mem_seqCutQF hI hSeq hc_cut hb htbl heb⟩

/-- Falsum evaluation clause for `qfSatF` on `seqCutQF`. -/
theorem qfSatF_falsum_of_mem_seqCutQF {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c env : M} (hc_cut : (seqCutQF L I β hI hSeq).Realize Empty.elim ![c])
    (hfalsum : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      falsumCodeF.Realize Empty.elim ![hV.proj c]) :
    ¬ (qfSatF L I β).Realize Empty.elim ![c, env] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
  obtain ⟨_, b, _, hcell, hsat⟩ := exists_satCell_of_mem_seqCutQF hI hSeq hc_cut env; rw [hsat]
  rcases hcell.2.2.2 with ⟨_, hz⟩ | ⟨_, _, _, _, _, _, heq, _⟩ |
      ⟨_, _, _, _, _, htag, _⟩ | ⟨_, _, _, _, _, _, _, _, himp, _⟩ | ⟨hnf, _⟩
  · rw [realize_isZeroF_iff] at hz; rw [realize_isOneF_iff, hz]; exact zero_ne_one
  · exact absurd heq (falsumCode_ne_equalCode_of_paMinus hfalsum)
  · exact absurd hfalsum (taggedWithListF_ne_falsumCode_of_paMinus (by decide : 1 ≤ 2) htag)
  · exact absurd himp (falsumCode_ne_impCode_of_paMinus hfalsum)
  · exact False.elim (hnf hfalsum)

/-- Equality evaluation clause for `qfSatF` on `seqCutQF`. -/
theorem qfSatF_equal_of_mem_seqCutQF {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c t₁ t₂ env : M} (hc_cut : (seqCutQF L I β hI hSeq).Realize Empty.elim ![c])
    (ht₁ : t₁ ∈ I.domSet M) (ht₂ : t₂ ∈ I.domSet M)
    (heq : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      equalCodeF.Realize Empty.elim ![hV.proj t₁, hV.proj t₂, hV.proj c]) :
    (seqCutTerm L I β hI hSeq).Realize Empty.elim ![t₁] ∧
    (seqCutTerm L I β hI hSeq).Realize Empty.elim ![t₂] ∧
    ((qfSatF L I β).Realize Empty.elim ![c, env] ↔
      ∃ v₁ v₂ : M, (seqTermValF L I β).Realize Empty.elim ![t₁, env, v₁] ∧
        (seqTermValF L I β).Realize Empty.elim ![t₂, env, v₂] ∧ v₁ = v₂) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  obtain ⟨hc_term, _, hc, _⟩ := qfInductive_of_seqCutQF hI hSeq hc_cut
  have hlt := equalCodeF_lt_of_paMinus heq
  have ht₁_cut := seqCutTerm_downward hI hSeq hc hc_term ht₁ (by rw [relMap_le]; exact hlt.1.le)
  have ht₂_cut := seqCutTerm_downward hI hSeq hc hc_term ht₂ (by rw [relMap_le]; exact hlt.2.le)
  refine ⟨ht₁_cut, ht₂_cut, ?_⟩
  obtain ⟨_, b, _, hcell, hsat⟩ := exists_satCell_of_mem_seqCutQF hI hSeq hc_cut env; rw [hsat]
  rcases hcell.2.2.2 with ⟨hf, _⟩ |
      ⟨t₁', t₂', v₁', v₂', ht₁', ht₂', heq', hv₁', hv₂', hiff⟩ |
      ⟨_, _, _, _, _, htag, _⟩ | ⟨_, _, _, _, _, _, _, _, himp, _⟩ | ⟨_, hneq, _⟩
  · exact absurd heq (falsumCode_ne_equalCode_of_paMinus hf)
  · obtain ⟨_, hteq₁, hteq₂⟩ := pair2CodeF_inj_of_paMinus heq heq'
    have hv₁'' := (seqTermValF_congr hIM ht₁' ht₁ hteq₁.symm env v₁').mp hv₁'
    have hv₂'' := (seqTermValF_congr hIM ht₂' ht₂ hteq₂.symm env v₂').mp hv₂'
    obtain ⟨_, _, hu₁⟩ := seqTermValF_existsUnique_of_mem_seqCutTerm hI hSeq ht₁_cut env
    obtain ⟨_, _, hu₂⟩ := seqTermValF_existsUnique_of_mem_seqCutTerm hI hSeq ht₂_cut env
    refine hiff.trans
      ⟨fun h ↦ ⟨v₁', v₂', hv₁'', hv₂'', h⟩,
       fun ⟨v₁, v₂, hv₁, hv₂, h⟩ ↦ ?_⟩
    exact (hu₁ v₁' hv₁'').trans
      ((hu₁ v₁ hv₁).symm.trans (h ▸ (hu₂ v₂ hv₂).trans (hu₂ v₂' hv₂'').symm))
  · exact absurd heq (taggedWithListF_ne_pair2Code_of_paMinus (by decide : 2 ≠ 1) htag)
  · exact absurd himp (equalCode_ne_impCode_of_paMinus heq)
  · exact absurd ⟨_, _, heq⟩ hneq

/-- Relation-symbol evaluation clause for `qfSatF` on `seqCutQF`. -/
theorem qfSatF_rel_of_mem_seqCutQF {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {n : ℕ} (R : L.Relations n) {c argsm env : M} (ts : Fin n → M)
    (hc_cut : (seqCutQF L I β hI hSeq).Realize Empty.elim ![c])
    (hts : ∀ i : Fin n, ts i ∈ I.domSet M)
    (hrel : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      relCodeF.Realize Empty.elim
        ![evalNumeral _ n, evalNumeral _ (ComputableLanguage.encodeRel R), hV.proj argsm,
          hV.proj c])
    (hlist : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      (listCodeFormula n).Realize Empty.elim
        (Fin.cons (hV.proj argsm) (fun i ↦ hV.proj (ts i)))) :
    (∀ i : Fin n, (seqCutTerm L I β hI hSeq).Realize Empty.elim ![ts i]) ∧
    ((qfSatF L I β).Realize Empty.elim ![c, env] ↔ ∃ y : Fin n → M,
      (∀ i : Fin n, (seqTermValF L I β).Realize Empty.elim ![ts i, env, y i]) ∧
        Structure.RelMap R y) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  obtain ⟨hc_term, _, hc, _⟩ := qfInductive_of_seqCutQF hI hSeq hc_cut
  have hrel' : (taggedTripleCodeF 2).Realize Empty.elim
      ![(n : Q), (ComputableLanguage.encodeRel R : Q), hV.proj argsm, hV.proj c] := by
    change relCodeF.Realize Empty.elim _; simpa only [evalNumeral_eq_natCast] using hrel
  have htag := (realize_taggedWithListF_iff 2 n (ComputableLanguage.encodeRel R) _ _).mpr
    ⟨hV.proj argsm, hrel', hlist⟩
  have hlt := taggedWithListF_lt_of_paMinus (by decide : 1 ≤ 2) htag
  have hts_cut : ∀ i : Fin n, (seqCutTerm L I β hI hSeq).Realize Empty.elim ![ts i] := fun i ↦
    seqCutTerm_downward hI hSeq hc hc_term (hts i) (by rw [relMap_le]; exact (hlt i).le)
  refine ⟨hts_cut, ?_⟩
  obtain ⟨_, b, _, hcell, hsat⟩ := exists_satCell_of_mem_seqCutQF hI hSeq hc_cut env; rw [hsat]
  rcases hcell.2.2.2 with ⟨hf, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ |
      ⟨r', R', ts', ys', hts', htag', hseq', hiff⟩ |
      ⟨_, _, _, _, _, _, _, _, himp, _⟩ | ⟨_, _, hnrel, _⟩
  · exact absurd hf (taggedWithListF_ne_falsumCode_of_paMinus (by decide : 1 ≤ 2) htag)
  · exact absurd heq (taggedWithListF_ne_pair2Code_of_paMinus (by decide : 2 ≠ 1) htag)
  · obtain ⟨_, hr, hR, hts_heq⟩ := taggedWithListF_inj_of_paMinus htag htag'
    subst hr; obtain rfl := ComputableLanguage.encodeRel_injective hR
    have hts_eq := eq_of_heq hts_heq
    have hseq'' : ∀ i : Fin n, (seqTermValF L I β).Realize Empty.elim ![ts i, env, ys' i] :=
      fun i ↦ (seqTermValF_congr hIM (hts' i) (hts i) (congrFun hts_eq i).symm env (ys' i)).mp
        (hseq' i)
    refine hiff.trans ⟨fun h ↦ ⟨ys', hseq'', h⟩, fun ⟨y, hy, hrel_y⟩ ↦ ?_⟩
    have hy_eq : y = ys' := funext fun i ↦ by
      obtain ⟨_, _, hu⟩ := seqTermValF_existsUnique_of_mem_seqCutTerm hI hSeq (hts_cut i) env
      exact (hu (y i) (hy i)).trans (hu (ys' i) (hseq'' i)).symm
    exact hy_eq ▸ hrel_y
  · exact absurd himp (taggedWithListF_ne_pair2Code_of_paMinus (by decide : 2 ≠ 3) htag)
  · exact absurd ⟨n, R, ts, hts, htag⟩ hnrel

/-- Implication evaluation clause for `qfSatF` on `seqCutQF`. -/
theorem qfSatF_imp_of_mem_seqCutQF {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {a b c env : M} (hc_cut : (seqCutQF L I β hI hSeq).Realize Empty.elim ![c])
    (ha : a ∈ I.domSet M) (hb : b ∈ I.domSet M)
    (himp : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      impCodeF.Realize Empty.elim ![hV.proj a, hV.proj b, hV.proj c]) :
    (seqCutQF L I β hI hSeq).Realize Empty.elim ![a] ∧
    (seqCutQF L I β hI hSeq).Realize Empty.elim ![b] ∧
    ((qfSatF L I β).Realize Empty.elim ![c, env] ↔
      ((qfSatF L I β).Realize Empty.elim ![a, env] →
        (qfSatF L I β).Realize Empty.elim ![b, env])) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  have hlt := impCodeF_lt_of_paMinus himp
  have ha_cut := seqCutQF_downward_of_lt hI hSeq hc_cut ha hlt.2.2.1
  have hb_cut := seqCutQF_downward_of_lt hI hSeq hc_cut hb hlt.2.2.2
  refine ⟨ha_cut, hb_cut, ?_⟩
  obtain ⟨_, _, hc, hΦ⟩ := qfInductive_of_seqCutQF hI hSeq hc_cut
  obtain ⟨ws, htbl⟩ := (hΦ env).1
  have htbl_sub : ∀ {x : M}, x ∈ I.domSet M → hV.proj x ≤ hV.proj c →
      IsQfTable L (I := I) (β := β) hV.proj x env ws := fun {x} hx hle ↦
    ⟨hx, fun y hy hyx ↦ htbl.2 y hy ((relMap_le _).mpr <|
      ((relMap_le ![hV.proj y, hV.proj x]).mp hyx).trans hle)⟩
  obtain ⟨bc, hbc, hec, hcell_c⟩ := (htbl.2 c hc ((relMap_le _).mpr le_rfl)).1
  obtain ⟨ba, hba, hea, _⟩ := (htbl.2 a ha ((relMap_le _).mpr hlt.2.2.1.le)).1
  obtain ⟨bb, hbb, heb, _⟩ := (htbl.2 b hb ((relMap_le _).mpr hlt.2.2.2.le)).1
  have hsat_c : (qfSatF L I β).Realize Empty.elim ![c, env] ↔
      isOneF.Realize Empty.elim ![hV.proj bc] :=
    qfSatF_iff_isOneF_of_mem_seqCutQF hI hSeq hc_cut hbc htbl hec
  have hsat_a : (qfSatF L I β).Realize Empty.elim ![a, env] ↔
      isOneF.Realize Empty.elim ![hV.proj ba] :=
    qfSatF_iff_isOneF_of_mem_seqCutQF hI hSeq ha_cut hba (htbl_sub ha hlt.2.2.1.le) hea
  have hsat_b : (qfSatF L I β).Realize Empty.elim ![b, env] ↔
      isOneF.Realize Empty.elim ![hV.proj bb] :=
    qfSatF_iff_isOneF_of_mem_seqCutQF hI hSeq hb_cut hbb (htbl_sub hb hlt.2.2.2.le) heb
  rw [hsat_c, hsat_a, hsat_b]
  rcases hcell_c.2.2.2 with ⟨hf, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ |
      ⟨_, _, _, _, _, htag, _⟩ |
      ⟨c₁, c₂, b₁', b₂', hc₁, hc₂, _, _, himp', hlk₁, hlk₂, hiff⟩ |
      ⟨_, _, _, hnimp, _⟩
  · exact absurd himp (falsumCode_ne_impCode_of_paMinus hf)
  · exact absurd himp (equalCode_ne_impCode_of_paMinus heq)
  · exact absurd himp (taggedWithListF_ne_pair2Code_of_paMinus (by decide : 2 ≠ 3) htag)
  · obtain ⟨_, hceq₁, hceq₂⟩ := pair2CodeF_inj_of_paMinus himp himp'
    obtain ⟨_, _, d₁, hd₁, hπd₁, he₁⟩ := (realize_seqLookupF_iff hIM _ _ _).mp hlk₁
    obtain ⟨_, _, d₂, hd₂, hπd₂, he₂⟩ := (realize_seqLookupF_iff hIM _ _ _).mp hlk₂
    have hb₁_eq : hV.proj b₁' = hV.proj ba := hπd₁.symm.trans <|
      (htbl.2 a ha ((relMap_le _).mpr hlt.2.2.1.le)).2 d₁ ba hd₁ hba
        ((realize_extSeqFormula_congr hIM hc₁ ha hceq₁.symm).mp he₁) hea
    have hb₂_eq : hV.proj b₂' = hV.proj bb := hπd₂.symm.trans <|
      (htbl.2 b hb ((relMap_le _).mpr hlt.2.2.2.le)).2 d₂ bb hd₂ hbb
        ((realize_extSeqFormula_congr hIM hc₂ hb hceq₂.symm).mp he₂) heb
    simpa [hb₁_eq, hb₂_eq] using hiff
  · exact absurd ⟨_, _, himp⟩ hnimp

/-- On every standard quantifier-free formula `φ : L.BoundedFormula Empty k` and environment `env`
coding `xs : Fin k → M`, `qfSatF` decides satisfaction of `φ` at `xs`. -/
theorem realize_qfSatF_encodeBoundedFormula_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (M : Type w) [Nonempty M] [L.Structure M]
    [M ⊨ T] {k : ℕ} (env : M) (xs : Fin k → M)
    (henv : ∀ j : Fin k, ∀ jm ∈ I.domSet M,
      (hI.validIn_of_models M).proj jm =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure j.1 →
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env] ↔ y = xs j)
    {φ : L.BoundedFormula Empty k} (hφ : φ.IsQF) (cm : M) (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeBoundedFormula φ)) :
    (qfSatF L I β).Realize Empty.elim ![cm, env] ↔ φ.Realize Empty.elim xs := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  induction φ generalizing cm with
  | falsum =>
    have hπ0 : hV.proj cm = 0 := by
      simpa [encodeBoundedFormula_falsum, falsumCode_def, show Nat.pair 0 0 = 0 from rfl,
        evalNumeral_eq_natCast] using hπc
    exact iff_of_false (qfSatF_falsum_of_mem_seqCutQF hI hSeq
      (seqCutQF_realize_of_proj_eq hI hSeq _ hcm hπc) ((realize_falsumCodeF_iff _).mpr hπ0)) id
  | equal t₁ t₂ =>
    obtain ⟨tm₁, htm₁, hπ₁⟩ := hIM.surjOn_dom (evalNumeral Q (encodeTerm t₁))
    obtain ⟨tm₂, htm₂, hπ₂⟩ := hIM.surjOn_dom (evalNumeral Q (encodeTerm t₂))
    obtain ⟨_, _, hiff⟩ := qfSatF_equal_of_mem_seqCutQF hI hSeq
      (seqCutQF_realize_of_proj_eq hI hSeq _ hcm hπc) htm₁ htm₂ (by
        dsimp only; rw [hπ₁, hπ₂, hπc]; simp only [evalNumeral_eq_natCast,
          encodeBoundedFormula_equal]
        exact equalCodeF_natCast_paMinus (encodeTerm t₁) (encodeTerm t₂))
    have hv₁ := seqTermValF_encodeTerm_iff hI hSeq M env xs henv t₁ tm₁ htm₁ hπ₁
    have hv₂ := seqTermValF_encodeTerm_iff hI hSeq M env xs henv t₂ tm₂ htm₂ hπ₂
    rw [hiff]; change (∃ v₁ v₂, _) ↔ _
    exact ⟨fun ⟨v₁, v₂, h1, h2, h⟩ ↦
        ((hv₁ v₁).mp h1).symm.trans (h.trans ((hv₂ v₂).mp h2)),
      fun h ↦ ⟨_, _, (hv₁ _).mpr rfl, (hv₂ _).mpr rfl, h⟩⟩
  | @rel _ n R ts =>
    let argsNat : ℕ := Encodable.encode (List.ofFn fun i : Fin n ↦ encodeTerm (ts i))
    obtain ⟨argsm, _, hπargs⟩ := hIM.surjOn_dom (evalNumeral Q argsNat)
    choose am ham hπam using fun i : Fin n ↦ hIM.surjOn_dom (evalNumeral Q (encodeTerm (ts i)))
    obtain ⟨_, hiff⟩ := qfSatF_rel_of_mem_seqCutQF hI hSeq R (argsm := argsm) am
      (seqCutQF_realize_of_proj_eq hI hSeq _ hcm hπc) ham (by
        dsimp only; rw [hπargs, hπc]; simp only [evalNumeral_eq_natCast, encodeBoundedFormula_rel]
        exact relCodeF_natCast_paMinus n (ComputableLanguage.encodeRel R) argsNat) (by
        dsimp only; rw [hπargs]; simp only [hπam, evalNumeral_eq_natCast]
        exact listCodeFormula_natCast_paMinus (fun i ↦ encodeTerm (ts i)))
    have hv : ∀ i : Fin n, ∀ v : M, (seqTermValF L I β).Realize Empty.elim ![am i, env, v] ↔
        v = (ts i).realize (Sum.elim Empty.elim xs) := fun i ↦
      seqTermValF_encodeTerm_iff hI hSeq M env xs henv (ts i) (am i) (ham i) (hπam i)
    rw [hiff]; change (∃ y, _) ↔ Structure.RelMap R _
    refine ⟨fun ⟨y, hy, hR⟩ ↦ ?_, fun hR ↦
      ⟨fun i ↦ (ts i).realize (Sum.elim Empty.elim xs), fun i ↦ (hv i _).mpr rfl, hR⟩⟩
    rwa [show (fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) = y from
      funext fun i ↦ ((hv i (y i)).mp (hy i)).symm]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have hφ₁₂ : φ₁.IsQF ∧ φ₂.IsQF := by
      cases hφ with | of_isAtomic ha => cases ha | imp h1 h2 => exact ⟨h1, h2⟩
    obtain ⟨am, ham, hπa⟩ := hIM.surjOn_dom (evalNumeral Q (encodeBoundedFormula φ₁))
    obtain ⟨bm, hbm, hπb⟩ := hIM.surjOn_dom (evalNumeral Q (encodeBoundedFormula φ₂))
    obtain ⟨_, _, hiff⟩ := qfSatF_imp_of_mem_seqCutQF hI hSeq
      (seqCutQF_realize_of_proj_eq hI hSeq _ hcm hπc) ham hbm (by
        dsimp only; rw [hπa, hπb, hπc]
        simp only [evalNumeral_eq_natCast, encodeBoundedFormula_imp]
        exact impCodeF_natCast_paMinus (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂))
    exact hiff.trans
      (imp_congr (ih₁ xs henv hφ₁₂.1 am ham hπa) (ih₂ xs henv hφ₁₂.2 bm hbm hπb))
  | all θ _ => exact absurd hφ (not_all_isQF θ)

/-- Semantic characterization of `qfTrueF` in any interpreted arithmetic structure. -/
theorem realize_qfTrueF_iff {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (c : M) :
    (qfTrueF L I β).Realize Empty.elim ![c] ↔
      ∃ env ∈ I.domSet M, π env = evalNumeral N 0 ∧
        (qfSatF L I β).Realize Empty.elim ![c, env] := by
  rw [qfTrueF_def]; simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst1_iff, realize_subst2_iff, I.realize_numeralFormula_iff hI 0, Function.comp_apply,
    Term.realize_var, Sum.elim_inr]
  exact exists_congr fun env ↦ by
    have h0 : Fin.snoc (α := fun _ ↦ M) ![c] env 0 = c := rfl
    have h1 : Fin.snoc (α := fun _ ↦ M) ![c] env 1 = env := rfl
    rw [h0, h1, and_assoc]

/-- `qfTrueF L I β` is `I`-extensional over `T` whenever `T` proves `I.validityTheory`. -/
theorem isExtensional_qfTrueF (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hV : ∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) :
    I.IsExtensional T (qfTrueF L I β) := by
  rw [I.isExtensional_iff, Theory.models_sentence_iff]; intro M
  let hVM := (I.models_validityTheory_iff M).mp <|
    (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (hV σ hσ).realize_sentence M
  let _ := hVM.quotientStructure
  rw [SyntacticInterpretation.realize_extensionalitySentence_iff]; intro x y hx hy heq
  have hπ := (hVM.interprets_quotient.eqFormula_iff hx hy).mp heq
  simp only [realize_qfTrueF_iff hVM.interprets_quotient]
  exact exists_congr fun env ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    qfSatF_congr hVM.interprets_quotient hx hy hπ env

/-- Correctness of `qfTrueF` on standard quantifier-free sentences `σ` in every model `M ⊨ T`. -/
theorem realize_qfTrueF_encodeSentence_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (M : Type w) [Nonempty M] [L.Structure M]
    [M ⊨ T] {σ : L.Sentence} (hσ : σ.IsQF) (cm : M) (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeSentence σ)) :
    (qfTrueF L I β).Realize Empty.elim ![cm] ↔ M ⊨ σ := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have hIM := hV.interprets_quotient; rw [realize_qfTrueF_iff hIM cm]
  have hsat : ∀ env : M,
      (qfSatF L I β).Realize Empty.elim ![cm, env] ↔ M ⊨ σ := fun env ↦ by
    simpa [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using
      realize_qfSatF_encodeBoundedFormula_iff hI hSeq M env Fin.elim0
        (fun j ↦ j.elim0) hσ cm hcm hπc
  refine ⟨fun ⟨env, _, _, h⟩ ↦ (hsat env).mp h, fun hM ↦ ?_⟩
  obtain ⟨z0, hz0, hπz0⟩ := hIM.surjOn_dom (evalNumeral Q 0)
  exact ⟨z0, hz0, hπz0, (hsat z0).mpr hM⟩

/-- `qfTrueF L I β` is a truth predicate for quantifier-free sentences
`{σ : L.Sentence | σ.IsQF}` over `T` relative to `I`. -/
theorem hasTruthPredicateFor_qfTrueF (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsQF} (qfTrueF L I β) := by
  refine (Theory.hasTruthPredicateFor_iff_forall_model T I _ (qfTrueF L I β)).mpr
    fun M _ _ _ ↦ ⟨((I.isExtensional_iff T _).mp
      (isExtensional_qfTrueF L I β hI.1)).realize_sentence M, fun σ hσ ↦ ?_⟩
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have hIM := hV.interprets_quotient
  rw [I.realize_atNumeral_iff hIM]
  refine ⟨fun hM ↦ ?_, fun ⟨cm, hcm, hπc, hT⟩ ↦
    (realize_qfTrueF_encodeSentence_iff hI hSeq M hσ cm hcm hπc).mp hT⟩
  obtain ⟨cm, hcm, hπc⟩ := hIM.surjOn_dom (evalNumeral Q (encodeSentence σ))
  exact ⟨cm, hcm, hπc, (realize_qfTrueF_encodeSentence_iff hI hSeq M hσ cm hcm hπc).mpr hM⟩

/-- `qfTrueF L I β` is a truth predicate for $\Sigma_0^*$ sentences
`{σ : L.Sentence | σ.IsSigmaStar 0}` over `T` relative to `I`. -/
theorem hasTruthPredicateFor_qfTrueF_isSigmaStar_zero (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsSigmaStar 0} (qfTrueF L I β) :=
  (hasTruthPredicateFor_qfTrueF L hI hSeq).mono_set
    fun σ hσ ↦ (BoundedFormula.isSigmaStar_zero_iff σ).mp hσ

/-- `qfTrueF L I β` is a truth predicate for $\Pi_0^*$ sentences
`{σ : L.Sentence | σ.IsPiStar 0}` over `T` relative to `I`. -/
theorem hasTruthPredicateFor_qfTrueF_isPiStar_zero (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsPiStar 0} (qfTrueF L I β) :=
  (hasTruthPredicateFor_qfTrueF L hI hSeq).mono_set
    fun σ hσ ↦ (BoundedFormula.isPiStar_zero_iff σ).mp hσ

section NontrivialWitnesses

private lemma peano_nat_qf_witness_pair :
    ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (β : Language.arithmetic.BoundedFormula Empty 3)
      (hI : peanoTheory.InterpretsVia paMinusTheory I),
      peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β ∧
      let hV := hI.validIn_of_models ℕ; let _ := hV.quotientStructure
      ∃ c₁ c₂ : ℕ, c₁ ∈ I.domSet ℕ ∧ c₂ ∈ I.domSet ℕ ∧
        hV.proj c₁ = @evalNumeral _ hV.quotientStructure
          (encodeSentence ((0 : Language.arithmetic.Term (Empty ⊕ Fin 0)) =' 0)) ∧
        hV.proj c₂ = @evalNumeral _ hV.quotientStructure
          (encodeSentence ((0 : Language.arithmetic.Term (Empty ⊕ Fin 0)) =' 1)) := by
  obtain ⟨I₀, β, hSeq₀⟩ := FirstOrder.Arithmetic.peanoTheory_isSequential
  let I := I₀.restrictCut I₀.paCutFormula
  have hI : peanoTheory.InterpretsVia paMinusTheory I :=
    hSeq₀.interpretsVia_robinsonQ.restrictCut_paCut
  let hV := hI.validIn_of_models ℕ; let _ := hV.quotientStructure
  obtain ⟨c₁, hc₁, hπ₁⟩ := hV.interprets_quotient.surjOn_dom
    (evalNumeral _ (encodeSentence ((0 : Language.arithmetic.Term (Empty ⊕ Fin 0)) =' 0)))
  obtain ⟨c₂, hc₂, hπ₂⟩ := hV.interprets_quotient.surjOn_dom
    (evalNumeral _ (encodeSentence ((0 : Language.arithmetic.Term (Empty ⊕ Fin 0)) =' 1)))
  exact ⟨I, β, hI, hSeq₀.restrictCut_paCut.2, c₁, c₂, hc₁, hc₂, hπ₁, hπ₂⟩

/-- Positive and negative `[Nontrivial]` witnesses for `qfSatF` on `ℕ` over `peanoTheory`:
`qfSatF` accepts the code of `0 = 0` and rejects the code of `0 = 1`. -/
theorem qfSatF_nat_witness : Nontrivial ℕ ∧ ℕ ⊨ peanoTheory ∧
    ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (β : Language.arithmetic.BoundedFormula Empty 3),
      peanoTheory.InterpretsVia paMinusTheory I ∧
      peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β ∧
      ∃ c₁ c₂ : ℕ, c₁ ∈ I.domSet ℕ ∧
      c₂ ∈ I.domSet ℕ ∧ (qfSatF Language.arithmetic I β).Realize Empty.elim ![c₁, 0] ∧
      ¬ (qfSatF Language.arithmetic I β).Realize Empty.elim ![c₂, 0] := by
  obtain ⟨I, β, hI, hSeq, c₁, c₂, hc₁, hc₂, hπ₁, hπ₂⟩ :=
    peano_nat_qf_witness_pair
  exact ⟨inferInstance, inferInstance, I, β, hI, hSeq, c₁, c₂, hc₁, hc₂,
    (realize_qfSatF_encodeBoundedFormula_iff hI hSeq ℕ (0 : ℕ) Fin.elim0
      (fun j ↦ j.elim0) ((IsAtomic.equal _ _).isQF) c₁ hc₁ hπ₁).mpr rfl,
    by rw [realize_qfSatF_encodeBoundedFormula_iff hI hSeq ℕ (0 : ℕ) Fin.elim0
      (fun j ↦ j.elim0) ((IsAtomic.equal _ _).isQF) c₂ hc₂ hπ₂]; simp⟩

/-- Positive and negative `[Nontrivial]` witnesses for `qfTrueF` on `ℕ` over `peanoTheory`:
`qfTrueF` accepts the code of `0 = 0` and rejects the code of `0 = 1`. -/
theorem qfTrueF_nat_witness : Nontrivial ℕ ∧ ℕ ⊨ peanoTheory ∧
    ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (β : Language.arithmetic.BoundedFormula Empty 3),
      peanoTheory.InterpretsVia paMinusTheory I ∧
      peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β ∧
      ∃ c₁ c₂ : ℕ, c₁ ∈ I.domSet ℕ ∧
      c₂ ∈ I.domSet ℕ ∧ (qfTrueF Language.arithmetic I β).Realize Empty.elim ![c₁] ∧
      ¬ (qfTrueF Language.arithmetic I β).Realize Empty.elim ![c₂] := by
  obtain ⟨I, β, hI, hSeq, c₁, c₂, hc₁, hc₂, hπ₁, hπ₂⟩ :=
    peano_nat_qf_witness_pair
  exact ⟨inferInstance, inferInstance, I, β, hI, hSeq, c₁, c₂, hc₁, hc₂,
    (realize_qfTrueF_encodeSentence_iff hI hSeq ℕ
      ((IsAtomic.equal _ _).isQF) c₁ hc₁ hπ₁).mpr
      (by simp [Sentence.Realize, Formula.Realize]),
    by rw [realize_qfTrueF_encodeSentence_iff hI hSeq ℕ
        ((IsAtomic.equal _ _).isQF) c₂ hc₂ hπ₂]
       simp [Sentence.Realize, Formula.Realize]⟩

/-- Positive and negative `[Nontrivial]` witnesses for `hasTruthPredicateFor_qfTrueF` on `ℕ` over
`peanoTheory`: `qfTrueF` is a truth predicate for quantifier-free sentences `{σ | σ.IsQF}`, yet
not for all sentences `Set.univ` (by Tarski's Undefinability of Truth). -/
theorem hasTruthPredicateFor_qfTrueF_nat_witness : Nontrivial ℕ ∧ ℕ ⊨ peanoTheory ∧
    ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (β : Language.arithmetic.BoundedFormula Empty 3),
      peanoTheory.HasTruthPredicateFor I
        {σ : Language.arithmetic.Sentence | σ.IsQF} (qfTrueF Language.arithmetic I β) ∧
      ¬ peanoTheory.HasTruthPredicateFor I Set.univ (qfTrueF Language.arithmetic I β) := by
  obtain ⟨I₀, β, hSeq₀⟩ := FirstOrder.Arithmetic.peanoTheory_isSequential
  let I := I₀.restrictCut I₀.paCutFormula
  have hSeq' : peanoTheory.IsSequentialVia I β := hSeq₀.restrictCut_paCut
  exact ⟨inferInstance, inferInstance, I, β,
    hasTruthPredicateFor_qfTrueF Language.arithmetic
      hSeq₀.interpretsVia_robinsonQ.restrictCut_paCut hSeq'.2,
    Theory.not_hasTruthPredicateFor_univ_of_interpretsVia_theoryR (Theory.Model.isSatisfiable ℕ)
      hSeq'.interpretsVia_theoryR (qfTrueF Language.arithmetic I β)⟩

end NontrivialWitnesses

end QfSat

end FirstOrder.Language
