module

public import PaperLib.ModelTheory.SequentialTheory.FactFClauses

import TauCeti.ModelTheory.Semantics

/-!
# Partial Satisfaction and Truth Predicates for $\Sigma_n^* / \Pi_n^*$ in Sequential Theories

This module constructs partial truth predicates `seqTrueFormula L I β n` (for $\Sigma_n^*$) and
`seqTruePiFormula L I β n` (for $\Pi_n^*$) in any sequential theory `T` over a finite computable
language `L : Language.{0, 0}` (`[Finite L.Symbols] [ComputableLanguage L]`), establishing
partial satisfaction and partial truth predicates for $\Sigma_n^*$ and $\Pi_n^*$ formulas.

## Main declarations

- `FirstOrder.Language.seqTrueFormula`, `FirstOrder.Language.seqTrueFormula_def`,
  `FirstOrder.Language.realize_seqTrueFormula_zero_iff`,
  `FirstOrder.Language.realize_seqTrueFormula_iff`,
  `FirstOrder.Language.isExtensional_seqTrueFormula`: unary `L`-formula defining partial truth
  for $\Sigma_n^*$ sentences via `seqSatSigmaF L I β n`.
- `FirstOrder.Language.seqTruePiFormula`, `FirstOrder.Language.seqTruePiFormula_def`,
  `FirstOrder.Language.realize_seqTruePiFormula_zero_iff`,
  `FirstOrder.Language.realize_seqTruePiFormula_iff`,
  `FirstOrder.Language.isExtensional_seqTruePiFormula`: dual unary `L`-formula defining partial
  truth for $\Pi_n^*$ sentences via `seqSatPiF L I β n`.
- `FirstOrder.Language.realize_seqSatSigmaF_encodeBoundedFormula_iff`,
  `FirstOrder.Language.realize_seqSatPiF_encodeBoundedFormula_iff`,
  `FirstOrder.Language.realize_seqTrueFormula_encodeSentence_iff`,
  `FirstOrder.Language.realize_seqTruePiFormula_encodeSentence_iff`: semantic correctness on
  standard $\Sigma_n^*$ and $\Pi_n^*$ formulas and sentences in every model of `T`.
- `FirstOrder.Language.hasTruthPredicateFor_seqTrueFormula_isSigmaStar`,
  `FirstOrder.Language.hasTruthPredicateFor_seqTrueFormula_succ_isPiStar`,
  `FirstOrder.Language.hasTruthPredicateFor_seqTruePiFormula_isPiStar`: partial truth predicates
  over `T` relative to a `paMinusTheory`-interpretation `I` with `pudlakSeqExtensionSentence I β`.
- `FirstOrder.Language.hasTruthPredicateFor_isSigmaStar_of_isSequentialVia`,
  `FirstOrder.Language.hasTruthPredicateFor_isPiStar_of_isSequentialVia`,
  `FirstOrder.Language.hasTruthPredicateFor_isSigmaStar_of_isSequential`,
  `FirstOrder.Language.hasTruthPredicateFor_isPiStar_of_isSequential`,
  `FirstOrder.Language.hasTruthPredicateFor_isSigmaStar_of_entails_sequential`,
  `FirstOrder.Language.exists_computable_hasTruthPredicateFor_isSigmaStar_of_isSequential`,
  `FirstOrder.Language.exists_computable_hasTruthPredicateFor_isSigmaStar_of_entails_sequential`:
  every sequential theory `T` (and any theory entailing it) admits partial truth predicates for
  $\Sigma_n^*$ and $\Pi_n^*$ sentences relative to its arithmetic interpretation `I`.
- `FirstOrder.Language.seqSatSigmaF_nat_witness`, `FirstOrder.Language.seqTrueFormula_nat_witness`,
  `FirstOrder.Language.hasTruthPredicateFor_seqTrueFormula_nat_witness`: `[Nontrivial]` positive
  and negative witnesses on `ℕ` over `peanoTheory`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

section FactFTruth

universe u v w w'

/-- Unary formula asserting that sentence code `c` is true as a $\Sigma_n^*$ sentence
(`![c]`). -/
noncomputable def seqTrueFormula (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) : L.BoundedFormula Empty 1 :=
  ∃' (subst1 (I.numeralFormula 0) &1 ⊓ subst3 (seqSatSigmaF L I β n) &0 &1 &1)

/-- Definitional unfolding of `seqTrueFormula`. -/
theorem seqTrueFormula_def (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) :
    seqTrueFormula L I β n =
      ∃' (subst1 (I.numeralFormula 0) &1 ⊓ subst3 (seqSatSigmaF L I β n) &0 &1 &1) := rfl

/-- Unary formula asserting that sentence code `c` is true as a $\Pi_n^*$ sentence (`![c]`). -/
noncomputable def seqTruePiFormula (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) : L.BoundedFormula Empty 1 :=
  ∃' (subst1 (I.numeralFormula 0) &1 ⊓ subst3 (seqSatPiF L I β n) &0 &1 &1)

/-- Definitional unfolding of `seqTruePiFormula`. -/
theorem seqTruePiFormula_def (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) :
    seqTruePiFormula L I β n =
      ∃' (subst1 (I.numeralFormula 0) &1 ⊓ subst3 (seqSatPiF L I β n) &0 &1 &1) := rfl

private lemma realize_truthWrapper_iff {L : Language.{0, 0}}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (sat : L.BoundedFormula Empty 3) (c : M) :
    (∃' (subst1 (I.numeralFormula 0) &1 ⊓ subst3 sat &0 &1 &1)).Realize Empty.elim ![c] ↔
      ∃ z0 ∈ I.domSet M, π z0 = evalNumeral N 0 ∧ sat.Realize Empty.elim ![c, z0, z0] := by
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1_iff,
    realize_subst3_iff, I.realize_numeralFormula_iff hI 0, Function.comp_apply,
    Term.realize_var, Sum.elim_inr]
  exact exists_congr fun z0 ↦ by
    have h0 : Fin.snoc (α := fun _ ↦ M) ![c] z0 0 = c := rfl
    have h1 : Fin.snoc (α := fun _ ↦ M) ![c] z0 1 = z0 := rfl
    rw [h0, h1, and_assoc]

/-- Semantic characterization of `seqTrueFormula` in any interpreted arithmetic structure. -/
theorem realize_seqTrueFormula_iff {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (n : ℕ) (c : M) :
    (seqTrueFormula L I β n).Realize Empty.elim ![c] ↔
      ∃ z0 ∈ I.domSet M, π z0 = evalNumeral N 0 ∧
        (seqSatSigmaF L I β n).Realize Empty.elim ![c, z0, z0] :=
  realize_truthWrapper_iff hI (seqSatSigmaF L I β n) c

/-- Semantic characterization of `seqTruePiFormula` in any interpreted arithmetic structure. -/
theorem realize_seqTruePiFormula_iff {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (n : ℕ) (c : M) :
    (seqTruePiFormula L I β n).Realize Empty.elim ![c] ↔
      ∃ z0 ∈ I.domSet M, π z0 = evalNumeral N 0 ∧
        (seqSatPiF L I β n).Realize Empty.elim ![c, z0, z0] :=
  realize_truthWrapper_iff hI (seqSatPiF L I β n) c

/-- At level `0`, `seqTrueFormula L I β 0` agrees semantically with `qfTrueF L I β`. -/
theorem realize_seqTrueFormula_zero_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {N : Type w'} [L.Structure M]
    [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π) (c : M) :
    (seqTrueFormula L I β 0).Realize Empty.elim ![c] ↔
      (qfTrueF L I β).Realize Empty.elim ![c] := by
  rw [realize_seqTrueFormula_iff hI, realize_qfTrueF_iff hI]
  exact exists_congr fun z0 ↦ and_congr_right fun hz0 ↦ and_congr_right fun _ ↦
    by rw [realize_seqSatSigmaF_zero_iff]; exact and_iff_left hz0

/-- At level `0`, `seqTruePiFormula L I β 0` agrees semantically with `qfTrueF L I β`. -/
theorem realize_seqTruePiFormula_zero_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {N : Type w'} [L.Structure M]
    [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π) (c : M) :
    (seqTruePiFormula L I β 0).Realize Empty.elim ![c] ↔
      (qfTrueF L I β).Realize Empty.elim ![c] := by
  rw [realize_seqTruePiFormula_iff hI, realize_qfTrueF_iff hI]
  exact exists_congr fun z0 ↦ and_congr_right fun hz0 ↦ and_congr_right fun _ ↦
    by rw [realize_seqSatPiF_zero_iff]; exact and_iff_left hz0

private lemma isExtensional_truthWrapper {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) (sat : L.BoundedFormula Empty 3)
    (hsat : ∀ {M : Type} [L.Structure M] {N : Type} [CommSemiring N] [LinearOrder N]
      [CompatibleArithmetic N] {π : M → N}, I.Interprets M N π →
      ∀ x y z0 : M, x ∈ I.domSet M → y ∈ I.domSet M → z0 ∈ I.domSet M → π x = π y →
        (sat.Realize Empty.elim ![x, z0, z0] ↔ sat.Realize Empty.elim ![y, z0, z0])) :
    I.IsExtensional T (∃' (subst1 (I.numeralFormula 0) &1 ⊓ subst3 sat &0 &1 &1)) := by
  rw [I.isExtensional_iff, Theory.models_sentence_iff]; intro M
  let hVM := hI.validIn_of_models M
  let Q := I.InterpretedQuotient M hVM.equivalence
  let _ := hVM.quotientStructure
  have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  rw [SyntacticInterpretation.realize_extensionalitySentence_iff]; intro x y hx hy heq
  have hπ := (hVM.interprets_quotient.eqFormula_iff hx hy).mp heq
  simp only [realize_truthWrapper_iff hVM.interprets_quotient]
  exact exists_congr fun z0 ↦ and_congr_right fun hz0 ↦ and_congr_right fun _ ↦
    hsat hVM.interprets_quotient x y z0 hx hy hz0 hπ

/-- `seqTrueFormula L I β n` is `I`-extensional over `T` whenever `T` models `paMinusTheory` via
`I`. -/
theorem isExtensional_seqTrueFormula (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (β : L.BoundedFormula Empty 3) (n : ℕ) (hI : T.InterpretsVia paMinusTheory I) :
    I.IsExtensional T (seqTrueFormula L I β n) :=
  isExtensional_truthWrapper hI (seqSatSigmaF L I β n)
    fun hIM _ _ _ hx hy hz0 hπ ↦ (seqSatSigmaF_congr hIM n hx hy hz0 hz0 hπ rfl _).1

/-- `seqTruePiFormula L I β n` is `I`-extensional over `T` whenever `T` models `paMinusTheory` via
`I`. -/
theorem isExtensional_seqTruePiFormula (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (β : L.BoundedFormula Empty 3) (n : ℕ) (hI : T.InterpretsVia paMinusTheory I) :
    I.IsExtensional T (seqTruePiFormula L I β n) :=
  isExtensional_truthWrapper hI (seqSatPiF L I β n)
    fun hIM _ _ _ hx hy hz0 hπ ↦ seqSatPiF_congr hIM n hx hy hz0 hz0 hπ rfl _

private lemma interpretsVia_robinsonQ_of_paMinus {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) : T.InterpretsVia robinsonQ I := by
  refine ⟨hI.1, fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  let hV := hI.validIn_of_models M
  let _ := hV.quotientStructure
  have _ := hI.models_quotient M
  exact (I.realize_translateSentence_iff hV.interprets_quotient σ).mpr
    (@Theory.realize_sentence_of_mem _ _ _ robinsonQ
      (models_robinsonQ_of_models_paMinusTheory _) σ hσ)

private lemma env_proj_eq_of_isEnvExtendF {L : Language.{0, 0}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] [N ⊨ paMinusTheory] {π : M → N} (hI : I.Interprets M N π)
    {k : ℕ} {km env x env' : M} (hπk : π km = evalNumeral N k)
    (hext : (isEnvExtendF I β).Realize Empty.elim ![km, env, x, env']) {xs : Fin k → M}
    (henv : ∀ j : Fin k, ∀ jm ∈ I.domSet M, π jm = evalNumeral N j.1 →
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env] ↔ y = xs j) :
    ∀ j : Fin (k + 1), ∀ jm ∈ I.domSet M, π jm = evalNumeral N j.1 →
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env'] ↔
        y = Fin.snoc (α := fun _ ↦ M) xs x j := by
  have hre := ((realize_isEnvExtendF_iff hI km env x env').mp hext).2
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · intro jm hjm hπj y
    have hπjk : π jm = π km := by
      change π jm = evalNumeral N k at hπj
      exact hπj.trans hπk.symm
    have hle : Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π jm, π km] :=
      (relMap_le _).mpr hπjk.le
    have hnlt : ¬ (Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π jm, π km] ∧
        ¬ Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π km, π jm]) := by
      simp [hπjk]
    rw [hre jm y hjm hle]
    simp [hπjk, Fin.snoc_last]
  · intro jm hjm hπj y
    have hlt_nat : i.1 < k := i.isLt
    have hπj' : π jm = evalNumeral N i.1 := hπj
    have hlt_N : π jm < π km := by
      rw [hπj', hπk, evalNumeral_eq_natCast, evalNumeral_eq_natCast]
      exact (natCast_lt_natCast_iff_paMinus i.1 k).mpr hlt_nat
    have hle : Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π jm, π km] :=
      (relMap_le _).mpr hlt_N.le
    have hlt' : Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π jm, π km] ∧
        ¬ Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π km, π jm] := by
      simp [hlt_N.le, not_le_of_gt hlt_N]
    rw [hre jm y hjm hle]
    simp only [hlt'.1, hlt'.2, not_false_eq_true, and_self, true_and, ne_of_lt hlt_N, false_and,
      or_false, Fin.snoc_castSucc]
    exact henv i jm hjm hπj' y

private lemma env_proj_eq_of_isEnvExtendF' {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    {k : ℕ} {km env x env' : M}
    (hπk : (hI.validIn_of_models M).proj km =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure k)
    (hext : (isEnvExtendF I β).Realize Empty.elim ![km, env, x, env']) {xs : Fin k → M}
    (henv : ∀ j : Fin k, ∀ jm ∈ I.domSet M,
      (hI.validIn_of_models M).proj jm =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure j.1 →
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env] ↔ y = xs j) :
    ∀ j : Fin (k + 1), ∀ jm ∈ I.domSet M,
      (hI.validIn_of_models M).proj jm =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure j.1 →
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env'] ↔
        y = Fin.snoc (α := fun _ ↦ M) xs x j := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  exact env_proj_eq_of_isEnvExtendF hV.interprets_quotient hπk hext henv

private lemma realize_sigmaPiDepthLeF_encodeBoundedFormula
    {L : Language.{0, 0}} [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] {n k : ℕ}
    (φ : L.BoundedFormula Empty k) {cm : M} (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeBoundedFormula φ)) :
    (φ.IsSigmaStar n → (sigmaDepthLeF I β n).Realize Empty.elim ![cm]) ∧
    (φ.IsPiStar n → (piDepthLeF I β n).Realize Empty.elim ![cm]) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  refine ⟨fun hσ ↦ ?_, fun hπ ↦ ?_⟩
  · obtain ⟨d, hd, hπd⟩ := hIM.surjOn_dom (evalNumeral Q φ.sigmaStarDepth)
    refine (realize_sigmaDepthLeF_iff hIM n cm).mpr ⟨hcm, d, hd,
      (sigma_pi_depthAt_encodeBoundedFormula_iff hI hSeq M φ cm d hcm hd hπc).1.mpr hπd, ?_⟩
    rw [hπd, evalNumeral_eq_natCast, evalNumeral_eq_natCast]
    exact (natCast_le_natCast_iff_paMinus _ _).mpr hσ
  · obtain ⟨d, hd, hπd⟩ := hIM.surjOn_dom (evalNumeral Q φ.piStarDepth)
    refine (realize_piDepthLeF_iff hIM n cm).mpr ⟨hcm, d, hd,
      (sigma_pi_depthAt_encodeBoundedFormula_iff hI hSeq M φ cm d hcm hd hπc).2.mpr hπd, ?_⟩
    rw [hπd, evalNumeral_eq_natCast, evalNumeral_eq_natCast]
    exact (natCast_le_natCast_iff_paMinus _ _).mpr hπ

private lemma realize_seqSat_sigma_pi_encodeBoundedFormula_aux
    {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] (n : ℕ) :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (cm km env : M) (xs : Fin k → M),
      cm ∈ I.domSet M → km ∈ I.domSet M →
      (hI.validIn_of_models M).proj cm =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeBoundedFormula φ) →
      (hI.validIn_of_models M).proj km =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure k →
      (∀ j : Fin k, ∀ jm ∈ I.domSet M,
        (hI.validIn_of_models M).proj jm =
          @evalNumeral _ (hI.validIn_of_models M).quotientStructure j.1 →
        ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env] ↔ y = xs j) →
      (φ.IsSigmaStar n →
        ((seqSatSigmaF L I β n).Realize Empty.elim ![cm, km, env] ↔ φ.Realize Empty.elim xs)) ∧
      (φ.IsPiStar n →
        ((seqSatPiF L I β n).Realize Empty.elim ![cm, km, env] ↔ φ.Realize Empty.elim xs)) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  intro k φ
  induction φ with
  | falsum =>
    intro cm km env xs hcm hkm hπc _ _
    have hc_cut := seqCutSat_realize_of_proj_eq hI hSeq n _ hcm hπc
    have hπ0 : hV.proj cm = 0 := by
      simpa [encodeBoundedFormula_falsum, falsumCode_def, show Nat.pair 0 0 = 0 from rfl,
        evalNumeral_eq_natCast] using hπc
    have hbot := seqSat_falsum_of_mem_seqCutSat hI hSeq n (e := env) hc_cut hkm
      ((realize_falsumCodeF_iff _).mpr hπ0)
    exact ⟨fun _ ↦ iff_of_false hbot.1 id, fun _ ↦ iff_of_false hbot.2 id⟩
  | equal t₁ t₂ =>
    intro cm km env xs hcm hkm hπc _ henv
    have hc_cut := seqCutSat_realize_of_proj_eq hI hSeq n _ hcm hπc
    obtain ⟨tm₁, htm₁, hπ₁⟩ := hIM.surjOn_dom (evalNumeral Q (encodeTerm t₁))
    obtain ⟨tm₂, htm₂, hπ₂⟩ := hIM.surjOn_dom (evalNumeral Q (encodeTerm t₂))
    have heq := seqSat_equal_of_mem_seqCutSat hI hSeq n (e := env) hc_cut hkm htm₁ htm₂ (by
      dsimp only; rw [hπ₁, hπ₂, hπc]; simp only [evalNumeral_eq_natCast, encodeBoundedFormula_equal]
      exact equalCodeF_natCast_paMinus (encodeTerm t₁) (encodeTerm t₂))
    have hqf := realize_qfSatF_encodeBoundedFormula_iff hI hSeq M env xs henv
      ((IsAtomic.equal t₁ t₂).isQF) cm hcm hπc
    exact ⟨fun _ ↦ heq.1.trans hqf, fun _ ↦ heq.2.trans hqf⟩
  | @rel k r R ts =>
    intro cm km env xs hcm hkm hπc _ henv
    have hc_cut := seqCutSat_realize_of_proj_eq hI hSeq n _ hcm hπc
    let argsNat : ℕ := Encodable.encode (List.ofFn fun i : Fin r ↦ encodeTerm (ts i))
    obtain ⟨argsm, _, hπargs⟩ := hIM.surjOn_dom (evalNumeral Q argsNat)
    choose am ham hπam using fun i : Fin r ↦ hIM.surjOn_dom (evalNumeral Q (encodeTerm (ts i)))
    have hrel := seqSat_rel_of_mem_seqCutSat hI hSeq n (e := env) R am hc_cut hkm ham (by
      dsimp only; rw [hπargs, hπc]; simp only [evalNumeral_eq_natCast, encodeBoundedFormula_rel]
      exact relCodeF_natCast_paMinus r (ComputableLanguage.encodeRel R) argsNat) (by
      dsimp only; rw [hπargs]; simp only [hπam, evalNumeral_eq_natCast]
      exact listCodeFormula_natCast_paMinus (fun i ↦ encodeTerm (ts i)))
    have hqf := realize_qfSatF_encodeBoundedFormula_iff hI hSeq M env xs henv
      ((IsAtomic.rel R ts).isQF) cm hcm hπc
    exact ⟨fun _ ↦ hrel.1.trans hqf, fun _ ↦ hrel.2.trans hqf⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro cm km env xs hcm hkm hπc hπk henv
    have hc_cut := seqCutSat_realize_of_proj_eq hI hSeq n _ hcm hπc
    obtain ⟨am, ham, hπa⟩ := hIM.surjOn_dom (evalNumeral Q (encodeBoundedFormula φ₁))
    obtain ⟨bm, hbm, hπb⟩ := hIM.surjOn_dom (evalNumeral Q (encodeBoundedFormula φ₂))
    have himpQ : impCodeF.Realize Empty.elim ![hV.proj am, hV.proj bm, hV.proj cm] := by
      rw [hπa, hπb, hπc]
      simp only [evalNumeral_eq_natCast, encodeBoundedFormula_imp]
      exact impCodeF_natCast_paMinus (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have hdepth := realize_sigmaPiDepthLeF_encodeBoundedFormula hI hSeq M (n := n) (φ₁.imp φ₂)
      hcm hπc
    refine ⟨fun hσ ↦ ?_, fun hπ ↦ ?_⟩
    · have hcl := seqSatSigmaF_imp_of_mem_seqCutSat hI hSeq n (e := env) hc_cut hkm ham hbm
        himpQ (hdepth.1 hσ)
      simp only [BoundedFormula.isSigmaStar_iff, BoundedFormula.sigmaStarDepth_imp,
        Nat.max_le] at hσ
      exact hcl.2.2.2.2.trans (imp_congr
        ((ih₁ am km env xs ham hkm hπa hπk henv).2 hσ.1)
        ((ih₂ bm km env xs hbm hkm hπb hπk henv).1 hσ.2))
    · have hcl := seqSatPiF_imp_of_mem_seqCutSat hI hSeq n (e := env) hc_cut hkm ham hbm himpQ
        (hdepth.2 hπ)
      simp only [BoundedFormula.isPiStar_iff, BoundedFormula.piStarDepth_imp, Nat.max_le] at hπ
      exact hcl.2.2.2.2.trans (imp_congr
        ((ih₁ am km env xs ham hkm hπa hπk henv).1 hπ.1)
        ((ih₂ bm km env xs hbm hkm hπb hπk henv).2 hπ.2))
  | @all k θ ih =>
    intro cm km env xs hcm hkm hπc hπk henv
    have hc_cut := seqCutSat_realize_of_proj_eq hI hSeq n _ hcm hπc
    obtain ⟨am, ham, hπa⟩ := hIM.surjOn_dom (evalNumeral Q (encodeBoundedFormula θ))
    have hallQ : allCodeF.Realize Empty.elim ![hV.proj am, hV.proj cm] := by
      rw [hπa, hπc]
      simp only [evalNumeral_eq_natCast, encodeBoundedFormula_all]
      exact allCodeF_natCast_paMinus (encodeBoundedFormula θ)
    have hdepth := realize_sigmaPiDepthLeF_encodeBoundedFormula hI hSeq M (n := n) θ.all hcm hπc
    have hpi_case : θ.all.IsPiStar n →
        ((seqSatPiF L I β n).Realize Empty.elim ![cm, km, env] ↔ θ.all.Realize Empty.elim xs) := by
      intro hπ
      have hθπ : θ.IsPiStar n := by
        simp only [BoundedFormula.isPiStar_iff, BoundedFormula.piStarDepth_all] at hπ ⊢; omega
      have hcl := seqSatPiF_all_of_mem_seqCutSat hI hSeq n (e := env) hc_cut hkm ham hallQ
        (hdepth.2 hπ)
      rw [hcl.2.2, BoundedFormula.realize_all]
      refine ⟨fun h x ↦ ?_, fun h x e' hext s hs hs_eq ↦ ?_⟩
      · obtain ⟨e', hext⟩ :=
          exists_isEnvExtendF (interpretsVia_robinsonQ_of_paMinus hI) hSeq hkm env x
        obtain ⟨s, hs, hπs⟩ := hIM.surjOn_dom (evalNumeral Q (k + 1))
        have hs_eq : hV.proj s = hV.proj km + 1 := by
          rw [hπs, hπk, evalNumeral_eq_natCast, evalNumeral_eq_natCast, Nat.cast_add, Nat.cast_one]
        have henv' := env_proj_eq_of_isEnvExtendF' hI hπk hext henv
        exact ((ih am s e' (Fin.snoc (α := fun _ ↦ M) xs x) ham hs hπa hπs henv').2 hθπ).mp
          (h x e' hext s hs hs_eq)
      · have hπs : hV.proj s = evalNumeral Q (k + 1) := by
          dsimp only at hs_eq
          rw [hs_eq, hπk, evalNumeral_eq_natCast, evalNumeral_eq_natCast, Nat.cast_add,
            Nat.cast_one]
        have henv' := env_proj_eq_of_isEnvExtendF' hI hπk hext henv
        exact ((ih am s e' (Fin.snoc (α := fun _ ↦ M) xs x) ham hs hπa hπs henv').2 hθπ).mpr
          (h x)
    refine ⟨fun hσ ↦ ?_, hpi_case⟩
    have hπ : θ.all.IsPiStar n := by
      simp only [BoundedFormula.isSigmaStar_iff, BoundedFormula.sigmaStarDepth_all,
        BoundedFormula.isPiStar_iff, BoundedFormula.piStarDepth_all] at hσ ⊢; omega
    exact (seqSatSigmaF_all_of_mem_seqCutSat hI hSeq n (e := env) hc_cut hkm ham hallQ
      (hdepth.1 hσ)).2.trans (hpi_case hπ)

/-- On every standard $\Sigma_n^*$ formula `φ : L.BoundedFormula Empty k` and environment `env`
coding `xs : Fin k → M`, `seqSatSigmaF n` decides satisfaction of `φ` at `xs`. -/
theorem realize_seqSatSigmaF_encodeBoundedFormula_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) (M : Type w) [Nonempty M]
    [L.Structure M] [M ⊨ T] {k : ℕ} (env : M) (xs : Fin k → M)
    (henv : ∀ j : Fin k, ∀ jm ∈ I.domSet M,
      (hI.validIn_of_models M).proj jm =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure j.1 →
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env] ↔ y = xs j)
    {φ : L.BoundedFormula Empty k} (hφ : φ.IsSigmaStar n) (cm km : M)
    (hcm : cm ∈ I.domSet M) (hkm : km ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeBoundedFormula φ))
    (hπk : (hI.validIn_of_models M).proj km =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure k) :
    (seqSatSigmaF L I β n).Realize Empty.elim ![cm, km, env] ↔ φ.Realize Empty.elim xs :=
  (realize_seqSat_sigma_pi_encodeBoundedFormula_aux hI hSeq M n φ cm km env xs hcm hkm hπc hπk
    henv).1 hφ

/-- On every standard $\Pi_n^*$ formula `φ : L.BoundedFormula Empty k` and environment `env`
coding `xs : Fin k → M`, `seqSatPiF n` decides satisfaction of `φ` at `xs`. -/
theorem realize_seqSatPiF_encodeBoundedFormula_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) (M : Type w) [Nonempty M]
    [L.Structure M] [M ⊨ T] {k : ℕ} (env : M) (xs : Fin k → M)
    (henv : ∀ j : Fin k, ∀ jm ∈ I.domSet M,
      (hI.validIn_of_models M).proj jm =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure j.1 →
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env] ↔ y = xs j)
    {φ : L.BoundedFormula Empty k} (hφ : φ.IsPiStar n) (cm km : M)
    (hcm : cm ∈ I.domSet M) (hkm : km ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeBoundedFormula φ))
    (hπk : (hI.validIn_of_models M).proj km =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure k) :
    (seqSatPiF L I β n).Realize Empty.elim ![cm, km, env] ↔ φ.Realize Empty.elim xs :=
  (realize_seqSat_sigma_pi_encodeBoundedFormula_aux hI hSeq M n φ cm km env xs hcm hkm hπc hπk
    henv).2 hφ

private lemma realize_truthWrapper_encodeSentence_iff {L : Language.{0, 0}}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T]
    {σ : L.Sentence} (sat : L.BoundedFormula Empty 3) (cm : M)
    (hsat : ∀ z0 ∈ I.domSet M,
      (hI.validIn_of_models M).proj z0 =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure 0 →
      (sat.Realize Empty.elim ![cm, z0, z0] ↔ M ⊨ σ)) :
    (∃ z0 ∈ I.domSet M,
      (hI.validIn_of_models M).proj z0 =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure 0 ∧
      sat.Realize Empty.elim ![cm, z0, z0]) ↔ M ⊨ σ := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure
  refine ⟨fun ⟨z0, hz0, hπz0, h⟩ ↦ (hsat z0 hz0 hπz0).mp h, fun hM ↦ ?_⟩
  obtain ⟨z0, hz0, hπz0⟩ := hV.interprets_quotient.surjOn_dom (evalNumeral Q 0)
  exact ⟨z0, hz0, hπz0, (hsat z0 hz0 hπz0).mpr hM⟩

/-- Correctness of `seqTrueFormula L I β n` on standard $\Sigma_n^*$ sentences `σ` in every model
`M ⊨ T`. -/
theorem realize_seqTrueFormula_encodeSentence_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) (M : Type w) [Nonempty M]
    [L.Structure M] [M ⊨ T] {σ : L.Sentence} (hσ : σ.IsSigmaStar n) (cm : M)
    (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeSentence σ)) :
    (seqTrueFormula L I β n).Realize Empty.elim ![cm] ↔ M ⊨ σ := by
  let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
  rw [realize_seqTrueFormula_iff hV.interprets_quotient n cm]
  refine realize_truthWrapper_encodeSentence_iff hI M (seqSatSigmaF L I β n) cm
    fun z0 hz0 hπz0 ↦ ?_
  simpa [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using
    realize_seqSatSigmaF_encodeBoundedFormula_iff hI hSeq n M z0 Fin.elim0
      (fun j ↦ j.elim0) hσ cm z0 hcm hz0 hπc hπz0

/-- Correctness of `seqTruePiFormula L I β n` on standard $\Pi_n^*$ sentences `σ` in every model
`M ⊨ T`. -/
theorem realize_seqTruePiFormula_encodeSentence_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) (M : Type w) [Nonempty M]
    [L.Structure M] [M ⊨ T] {σ : L.Sentence} (hσ : σ.IsPiStar n) (cm : M)
    (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeSentence σ)) :
    (seqTruePiFormula L I β n).Realize Empty.elim ![cm] ↔ M ⊨ σ := by
  let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
  rw [realize_seqTruePiFormula_iff hV.interprets_quotient n cm]
  refine realize_truthWrapper_encodeSentence_iff hI M (seqSatPiF L I β n) cm
    fun z0 hz0 hπz0 ↦ ?_
  simpa [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using
    realize_seqSatPiF_encodeBoundedFormula_iff hI hSeq n M z0 Fin.elim0
      (fun j ↦ j.elim0) hσ cm z0 hcm hz0 hπc hπz0

private lemma hasTruthPredicateFor_of_model_sat {L : Language.{0, 0}} [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) {Γ : Set L.Sentence}
    {τ : L.BoundedFormula Empty 1} (hext : I.IsExtensional T τ)
    (htruth : ∀ (M : Type) [Nonempty M] [L.Structure M] [M ⊨ T] {σ : L.Sentence},
      σ ∈ Γ → ∀ cm ∈ I.domSet M,
        (hI.validIn_of_models M).proj cm =
          @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeSentence σ) →
        (τ.Realize Empty.elim ![cm] ↔ M ⊨ σ)) :
    T.HasTruthPredicateFor I Γ τ := by
  refine (Theory.hasTruthPredicateFor_iff_forall_model T I Γ τ).mpr
    fun M _ _ _ ↦ ⟨((I.isExtensional_iff T τ).mp hext).realize_sentence M, fun σ hσ ↦ ?_⟩
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have hIM := hV.interprets_quotient
  rw [I.realize_atNumeral_iff hIM]
  refine ⟨fun hM ↦ ?_, fun ⟨cm, hcm, hπc, hT⟩ ↦ (htruth M hσ cm hcm hπc).mp hT⟩
  obtain ⟨cm, hcm, hπc⟩ := hIM.surjOn_dom (evalNumeral Q (encodeSentence σ))
  exact ⟨cm, hcm, hπc, (htruth M hσ cm hcm hπc).mpr hM⟩

/-- `seqTrueFormula L I β n` is a truth predicate for $\Sigma_n^*$ sentences
`{σ : L.Sentence | σ.IsSigmaStar n}` over `T` relative to `I`. -/
theorem hasTruthPredicateFor_seqTrueFormula_isSigmaStar (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) :
    T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsSigmaStar n} (seqTrueFormula L I β n) :=
  hasTruthPredicateFor_of_model_sat hI (isExtensional_seqTrueFormula L β n hI)
    fun M _ _ _ _ hσ cm hcm hπc ↦
      realize_seqTrueFormula_encodeSentence_iff hI hSeq n M hσ cm hcm hπc

/-- `seqTrueFormula L I β (n + 1)` is also a truth predicate for $\Pi_n^*$ sentences
`{σ : L.Sentence | σ.IsPiStar n}` over `T` relative to `I`. -/
theorem hasTruthPredicateFor_seqTrueFormula_succ_isPiStar (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) :
    T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsPiStar n} (seqTrueFormula L I β (n + 1)) :=
  (hasTruthPredicateFor_seqTrueFormula_isSigmaStar L hI hSeq (n + 1)).mono_set
    fun _ h ↦ h.isSigmaStar_succ

/-- `seqTruePiFormula L I β n` is a truth predicate for $\Pi_n^*$ sentences
`{σ : L.Sentence | σ.IsPiStar n}` over `T` relative to `I`. -/
theorem hasTruthPredicateFor_seqTruePiFormula_isPiStar (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) :
    T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsPiStar n} (seqTruePiFormula L I β n) :=
  hasTruthPredicateFor_of_model_sat hI (isExtensional_seqTruePiFormula L β n hI)
    fun M _ _ _ _ hσ cm hcm hπc ↦
      realize_seqTruePiFormula_encodeSentence_iff hI hSeq n M hσ cm hcm hπc

/-- **$\Sigma_n^*$ partial truth (explicit witness)**: if `T.IsSequentialVia I β`, then `T` admits
a truth predicate for $\Sigma_n^*$ sentences relative to `I`, namely
`I.paCutFormula ⊓ seqTrueFormula L (I.restrictCut I.paCutFormula) β n`. -/
theorem hasTruthPredicateFor_isSigmaStar_of_isSequentialVia (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hSeq : T.IsSequentialVia I β) (n : ℕ) :
    T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsSigmaStar n}
      (I.paCutFormula ⊓ seqTrueFormula L (I.restrictCut I.paCutFormula) β n) := by
  have hI := hSeq.interpretsVia_robinsonQ
  have hI' := hI.restrictCut_paCut
  exact Theory.HasTruthPredicateFor.of_restrictCut hI (I.isDefinableCut_paCut hI) hI'.1
    (hasTruthPredicateFor_seqTrueFormula_isSigmaStar L hI' hSeq.restrictCut_paCut.2 n)

/-- **$\Pi_n^*$ partial truth (explicit witness)**: if `T.IsSequentialVia I β`, then `T` admits a
truth predicate for $\Pi_n^*$ sentences relative to `I`, namely
`I.paCutFormula ⊓ seqTruePiFormula L (I.restrictCut I.paCutFormula) β n`. -/
theorem hasTruthPredicateFor_isPiStar_of_isSequentialVia (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hSeq : T.IsSequentialVia I β) (n : ℕ) :
    T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsPiStar n}
      (I.paCutFormula ⊓ seqTruePiFormula L (I.restrictCut I.paCutFormula) β n) := by
  have hI := hSeq.interpretsVia_robinsonQ
  have hI' := hI.restrictCut_paCut
  exact Theory.HasTruthPredicateFor.of_restrictCut hI (I.isDefinableCut_paCut hI) hI'.1
    (hasTruthPredicateFor_seqTruePiFormula_isPiStar L hI' hSeq.restrictCut_paCut.2 n)

/-- **$\Sigma_n^*$ partial truth**: every sequential theory `T` in a finite computable language
admits an arithmetic interpretation `I` of `robinsonQ` and a truth predicate `τ` for
`{σ : L.Sentence | σ.IsSigmaStar n}`. -/
theorem hasTruthPredicateFor_isSigmaStar_of_isSequential (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} (hSeq : T.IsSequential) (n : ℕ) :
    ∃ I : L.SyntacticInterpretation Language.arithmetic,
      T.InterpretsVia robinsonQ I ∧
        ∃ τ : L.BoundedFormula Empty 1,
          T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsSigmaStar n} τ :=
  let ⟨I, β, h⟩ := hSeq
  ⟨I, h.interpretsVia_robinsonQ,
    I.paCutFormula ⊓ seqTrueFormula L (I.restrictCut I.paCutFormula) β n,
    hasTruthPredicateFor_isSigmaStar_of_isSequentialVia L h n⟩

/-- **$\Pi_n^*$ partial truth**: every sequential theory `T` in a finite computable language admits
an arithmetic interpretation `I` of `robinsonQ` and a truth predicate `τ` for
`{σ : L.Sentence | σ.IsPiStar n}`. -/
theorem hasTruthPredicateFor_isPiStar_of_isSequential (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} (hSeq : T.IsSequential) (n : ℕ) :
    ∃ I : L.SyntacticInterpretation Language.arithmetic,
      T.InterpretsVia robinsonQ I ∧
        ∃ τ : L.BoundedFormula Empty 1,
          T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsPiStar n} τ :=
  let ⟨I, β, h⟩ := hSeq
  ⟨I, h.interpretsVia_robinsonQ,
    I.paCutFormula ⊓ seqTruePiFormula L (I.restrictCut I.paCutFormula) β n,
    hasTruthPredicateFor_isPiStar_of_isSequentialVia L h n⟩

/-- Partial truth transferred along entailment: any theory `T₂` entailing a sequential theory `T₁`
admits a truth predicate for $\Sigma_n^*$ sentences relative to an interpretation of `robinsonQ`. -/
theorem hasTruthPredicateFor_isSigmaStar_of_entails_sequential (L : Language.{0, 0})
    [Finite L.Symbols] [ComputableLanguage L] {T₁ T₂ : L.Theory}
    (hSeq : T₁.IsSequential) (hent : ∀ φ ∈ T₁, T₂ ⊨ᵇ φ) (n : ℕ) :
    ∃ I : L.SyntacticInterpretation Language.arithmetic,
      T₂.InterpretsVia robinsonQ I ∧
        ∃ τ : L.BoundedFormula Empty 1,
          T₂.HasTruthPredicateFor I {σ : L.Sentence | σ.IsSigmaStar n} τ :=
  hasTruthPredicateFor_isSigmaStar_of_isSequential L (hSeq.of_entails hent) n

/-- **$\Sigma_n^*$ partial truth (finite language)**: every sequential theory `T` over a finite
language `[Finite L.Symbols]` admits a `ComputableLanguage L` structure, an interpretation `I` of
`robinsonQ`, and a truth predicate `τ` for `{σ : L.Sentence | σ.IsSigmaStar n}`. -/
theorem exists_computable_hasTruthPredicateFor_isSigmaStar_of_isSequential (L : Language.{0, 0})
    [Finite L.Symbols] {T : L.Theory} (hSeq : T.IsSequential) (n : ℕ) :
    ∃ (_ : ComputableLanguage L) (I : L.SyntacticInterpretation Language.arithmetic),
      T.InterpretsVia robinsonQ I ∧
        ∃ τ : L.BoundedFormula Empty 1,
          T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsSigmaStar n} τ := by
  obtain ⟨inst⟩ := nonempty_computableLanguage_of_finite L
  exact ⟨inst, hasTruthPredicateFor_isSigmaStar_of_isSequential L hSeq n⟩

/-- **$\Pi_n^*$ partial truth (finite language)**: every sequential theory `T` over a finite
language `[Finite L.Symbols]` admits a `ComputableLanguage L` structure, an interpretation `I` of
`robinsonQ`, and a truth predicate `τ` for `{σ : L.Sentence | σ.IsPiStar n}`. -/
theorem exists_computable_hasTruthPredicateFor_isPiStar_of_isSequential (L : Language.{0, 0})
    [Finite L.Symbols] {T : L.Theory} (hSeq : T.IsSequential) (n : ℕ) :
    ∃ (_ : ComputableLanguage L) (I : L.SyntacticInterpretation Language.arithmetic),
      T.InterpretsVia robinsonQ I ∧
        ∃ τ : L.BoundedFormula Empty 1,
          T.HasTruthPredicateFor I {σ : L.Sentence | σ.IsPiStar n} τ := by
  obtain ⟨inst⟩ := nonempty_computableLanguage_of_finite L
  exact ⟨inst, hasTruthPredicateFor_isPiStar_of_isSequential L hSeq n⟩

/-- **$\Sigma_n^*$ partial truth (finite language, entailed)**: any theory `T₂` over
`[Finite L.Symbols]` entailing a sequential theory `T₁` admits a `ComputableLanguage L` structure
and a truth predicate for $\Sigma_n^*$ sentences. -/
theorem exists_computable_hasTruthPredicateFor_isSigmaStar_of_entails_sequential
    (L : Language.{0, 0}) [Finite L.Symbols] {T₁ T₂ : L.Theory}
    (hSeq : T₁.IsSequential) (hent : ∀ φ ∈ T₁, T₂ ⊨ᵇ φ) (n : ℕ) :
    ∃ (_ : ComputableLanguage L) (I : L.SyntacticInterpretation Language.arithmetic),
      T₂.InterpretsVia robinsonQ I ∧
        ∃ τ : L.BoundedFormula Empty 1,
          T₂.HasTruthPredicateFor I {σ : L.Sentence | σ.IsSigmaStar n} τ :=
  exists_computable_hasTruthPredicateFor_isSigmaStar_of_isSequential L (hSeq.of_entails hent) n

section NontrivialWitnesses

private def sigma1PosWitness : Language.arithmetic.Sentence :=
  ∃' ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0)

private def sigma1NegWitness : Language.arithmetic.Sentence :=
  ∃' (((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' 0) ⊓ (&0 =' 1))

private lemma realize_sigma1PosWitness_nat : ℕ ⊨ sigma1PosWitness := by
  rw [Sentence.Realize, Formula.Realize, sigma1PosWitness, BoundedFormula.realize_ex]
  exact ⟨0, by simp⟩

private lemma not_realize_sigma1NegWitness_nat : ¬ ℕ ⊨ sigma1NegWitness := by
  rw [Sentence.Realize, Formula.Realize, sigma1NegWitness, BoundedFormula.realize_ex]
  rintro ⟨x, hx⟩
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual] at hx
  exact zero_ne_one (hx.1.symm.trans hx.2)

private lemma peano_nat_sigma1_witness_pair :
    ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (β : Language.arithmetic.BoundedFormula Empty 3)
      (hI : peanoTheory.InterpretsVia paMinusTheory I),
      peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β ∧
      let hV := hI.validIn_of_models ℕ; let _ := hV.quotientStructure
      ∃ c₁ c₂ k₀ : ℕ, c₁ ∈ I.domSet ℕ ∧ c₂ ∈ I.domSet ℕ ∧ k₀ ∈ I.domSet ℕ ∧
        hV.proj c₁ = @evalNumeral _ hV.quotientStructure (encodeSentence sigma1PosWitness) ∧
        hV.proj c₂ = @evalNumeral _ hV.quotientStructure (encodeSentence sigma1NegWitness) ∧
        hV.proj k₀ = @evalNumeral _ hV.quotientStructure 0 := by
  obtain ⟨I₀, β, hSeq₀⟩ := FirstOrder.Arithmetic.peanoTheory_isSequential
  let I := I₀.restrictCut I₀.paCutFormula
  have hI : peanoTheory.InterpretsVia paMinusTheory I :=
    hSeq₀.interpretsVia_robinsonQ.restrictCut_paCut
  let hV := hI.validIn_of_models ℕ; let _ := hV.quotientStructure
  obtain ⟨c₁, hc₁, hπ₁⟩ := hV.interprets_quotient.surjOn_dom
    (evalNumeral _ (encodeSentence sigma1PosWitness))
  obtain ⟨c₂, hc₂, hπ₂⟩ := hV.interprets_quotient.surjOn_dom
    (evalNumeral _ (encodeSentence sigma1NegWitness))
  obtain ⟨k₀, hk₀, hπk⟩ := hV.interprets_quotient.surjOn_dom (evalNumeral _ 0)
  exact ⟨I, β, hI, hSeq₀.restrictCut_paCut.2, c₁, c₂, k₀, hc₁, hc₂, hk₀, hπ₁, hπ₂, hπk⟩

/-- Positive and negative `[Nontrivial]` witnesses for `seqSatSigmaF` on `ℕ` over `peanoTheory`
at level `1`: `seqSatSigmaF ... 1` accepts `∃ x, x = x` and rejects `∃ x, x = 0 ∧ x = 1`. -/
theorem seqSatSigmaF_nat_witness : Nontrivial ℕ ∧ ℕ ⊨ peanoTheory ∧
    ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (β : Language.arithmetic.BoundedFormula Empty 3),
      peanoTheory.InterpretsVia paMinusTheory I ∧
      peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β ∧
      ∃ c₁ c₂ k₀ : ℕ, c₁ ∈ I.domSet ℕ ∧ c₂ ∈ I.domSet ℕ ∧
        (seqSatSigmaF Language.arithmetic I β 1).Realize Empty.elim ![c₁, k₀, 0] ∧
        ¬ (seqSatSigmaF Language.arithmetic I β 1).Realize Empty.elim ![c₂, k₀, 0] := by
  obtain ⟨I, β, hI, hSeq, c₁, c₂, k₀, hc₁, hc₂, hk₀, hπ₁, hπ₂, hπk⟩ :=
    peano_nat_sigma1_witness_pair
  have hσ₁ : sigma1PosWitness.IsSigmaStar 1 := by simp [sigma1PosWitness]
  have hσ₂ : sigma1NegWitness.IsSigmaStar 1 := by simp [sigma1NegWitness]
  have hπ₁' : (hI.validIn_of_models ℕ).proj c₁ =
      @evalNumeral _ (hI.validIn_of_models ℕ).quotientStructure
        (encodeBoundedFormula sigma1PosWitness) := by
    simpa [encodeSentence_def, encodeFormula_def] using hπ₁
  have hπ₂' : (hI.validIn_of_models ℕ).proj c₂ =
      @evalNumeral _ (hI.validIn_of_models ℕ).quotientStructure
        (encodeBoundedFormula sigma1NegWitness) := by
    simpa [encodeSentence_def, encodeFormula_def] using hπ₂
  have hr₁ : BoundedFormula.Realize (M := ℕ)
      (sigma1PosWitness : Language.arithmetic.BoundedFormula Empty 0) Empty.elim Fin.elim0 := by
    rw [Subsingleton.elim (Empty.elim : Empty → ℕ) default,
      Subsingleton.elim (Fin.elim0 : Fin 0 → ℕ) default]
    exact realize_sigma1PosWitness_nat
  have hr₂ : ¬ BoundedFormula.Realize (M := ℕ)
      (sigma1NegWitness : Language.arithmetic.BoundedFormula Empty 0) Empty.elim Fin.elim0 := by
    rw [Subsingleton.elim (Empty.elim : Empty → ℕ) default,
      Subsingleton.elim (Fin.elim0 : Fin 0 → ℕ) default]
    exact not_realize_sigma1NegWitness_nat
  have h1 := (realize_seqSatSigmaF_encodeBoundedFormula_iff hI hSeq 1 ℕ (0 : ℕ) Fin.elim0
    (fun j ↦ j.elim0) hσ₁ c₁ k₀ hc₁ hk₀ hπ₁' hπk).mpr hr₁
  have h2 := mt (realize_seqSatSigmaF_encodeBoundedFormula_iff hI hSeq 1 ℕ (0 : ℕ) Fin.elim0
    (fun j ↦ j.elim0) hσ₂ c₂ k₀ hc₂ hk₀ hπ₂' hπk).mp hr₂
  exact ⟨inferInstance, inferInstance, I, β, hI, hSeq, c₁, c₂, k₀, hc₁, hc₂, h1, h2⟩

/-- Positive and negative `[Nontrivial]` witnesses for `seqTrueFormula` on `ℕ` over `peanoTheory`
at level `1`: `seqTrueFormula ... 1` accepts `∃ x, x = x` and rejects `∃ x, x = 0 ∧ x = 1`. -/
theorem seqTrueFormula_nat_witness : Nontrivial ℕ ∧ ℕ ⊨ peanoTheory ∧
    ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (β : Language.arithmetic.BoundedFormula Empty 3),
      peanoTheory.InterpretsVia paMinusTheory I ∧
      peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β ∧
      ∃ c₁ c₂ : ℕ, c₁ ∈ I.domSet ℕ ∧ c₂ ∈ I.domSet ℕ ∧
        (seqTrueFormula Language.arithmetic I β 1).Realize Empty.elim ![c₁] ∧
        ¬ (seqTrueFormula Language.arithmetic I β 1).Realize Empty.elim ![c₂] := by
  obtain ⟨I, β, hI, hSeq, c₁, c₂, _, hc₁, hc₂, _, hπ₁, hπ₂, _⟩ :=
    peano_nat_sigma1_witness_pair
  have hσ₁ : sigma1PosWitness.IsSigmaStar 1 := by simp [sigma1PosWitness]
  have hσ₂ : sigma1NegWitness.IsSigmaStar 1 := by simp [sigma1NegWitness]
  have h1 := (realize_seqTrueFormula_encodeSentence_iff hI hSeq 1 ℕ hσ₁ c₁ hc₁ hπ₁).mpr
    realize_sigma1PosWitness_nat
  have h2 := mt (realize_seqTrueFormula_encodeSentence_iff hI hSeq 1 ℕ hσ₂ c₂ hc₂ hπ₂).mp
    not_realize_sigma1NegWitness_nat
  exact ⟨inferInstance, inferInstance, I, β, hI, hSeq, c₁, c₂, hc₁, hc₂, h1, h2⟩

/-- Positive and negative `[Nontrivial]` witnesses for
`hasTruthPredicateFor_seqTrueFormula_isSigmaStar` on `ℕ` over `peanoTheory`:
`seqTrueFormula ... 1` is a truth predicate for $\Sigma_1^*$ sentences `{σ | σ.IsSigmaStar 1}`,
yet not for all sentences `Set.univ` (by Tarski's Undefinability of Truth). -/
theorem hasTruthPredicateFor_seqTrueFormula_nat_witness : Nontrivial ℕ ∧ ℕ ⊨ peanoTheory ∧
    ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (β : Language.arithmetic.BoundedFormula Empty 3),
      peanoTheory.HasTruthPredicateFor I
        {σ : Language.arithmetic.Sentence | σ.IsSigmaStar 1}
        (seqTrueFormula Language.arithmetic I β 1) ∧
      ¬ peanoTheory.HasTruthPredicateFor I Set.univ (seqTrueFormula Language.arithmetic I β 1) := by
  obtain ⟨I₀, β, hSeq₀⟩ := FirstOrder.Arithmetic.peanoTheory_isSequential
  let I := I₀.restrictCut I₀.paCutFormula
  have hSeq' : peanoTheory.IsSequentialVia I β := hSeq₀.restrictCut_paCut
  exact ⟨inferInstance, inferInstance, I, β,
    hasTruthPredicateFor_seqTrueFormula_isSigmaStar Language.arithmetic
      hSeq₀.interpretsVia_robinsonQ.restrictCut_paCut hSeq'.2 1,
    Theory.not_hasTruthPredicateFor_univ_of_interpretsVia_theoryR (Theory.Model.isSatisfiable ℕ)
      hSeq'.interpretsVia_theoryR (seqTrueFormula Language.arithmetic I β 1)⟩

end NontrivialWitnesses

end FactFTruth

end FirstOrder.Language
