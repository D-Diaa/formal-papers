module

public import PaperLib.ModelTheory.SequentialTheory.FactFSat

import TauCeti.ModelTheory.Semantics

/-!
# Inductive Satisfaction Cut and Compositional Clauses

This module defines the $T$-provable definable cut `seqCutSat L I β hI hSeq n` on which the
signed witness-table formulas `seqSatSigmaF` and `seqSatPiF` agree on $\Sigma_n^* \cap \Pi_n^*$
and satisfy all Tarskian compositional clauses for formula codes in `seqCutSat`.

## Main declarations

- `FirstOrder.Language.seqCutSat`, `FirstOrder.Language.isDefinableCut_seqCutSat`:
  $T$-provable definable cut refining `seqCutQF` (`seqCutSat_imp_seqCutQF`,
  `seqCutSat_imp_seqCutDepth`, `seqCutSat_imp_seqCutTerm`).
- `FirstOrder.Language.seqCutSat_realize_of_proj_eq`,
  `FirstOrder.Language.seqCutSat_downward_of_lt`: quotient extensionality and downward closure.
- `FirstOrder.Language.seqSatSigmaF_iff_seqSatPiF_of_mem_seqCutSat`,
  `FirstOrder.Language.seqSat_falsum_of_mem_seqCutSat`,
  `FirstOrder.Language.seqSat_equal_of_mem_seqCutSat`,
  `FirstOrder.Language.seqSat_rel_of_mem_seqCutSat`,
  `FirstOrder.Language.seqSatSigmaF_imp_of_mem_seqCutSat`,
  `FirstOrder.Language.seqSatPiF_imp_of_mem_seqCutSat`,
  `FirstOrder.Language.seqSatPiF_all_of_mem_seqCutSat`,
  `FirstOrder.Language.seqSatSigmaF_all_of_mem_seqCutSat`: Tarskian compositional clauses for
  `seqSatSigmaF` and `seqSatPiF` on `seqCutSat`.
- `FirstOrder.Language.seqCutSat_nat_witness`: `[Nontrivial]` positive and negative witnesses on
  `ℕ` over `peanoTheory`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

section InductiveSatCut

universe u v w w'

private def leArith : Language.arithmetic.BoundedFormula Empty 2 := Term.le (&0) (&1)

private lemma realize_leArith_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a b : M) :
    leArith.Realize Empty.elim ![a, b] ↔ a ≤ b := by
  simp [leArith]

private lemma piDepthLeF_mono_succ {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] [IsStrictOrderedRing N] {π : M → N} (hI : I.Interprets M N π)
    (n : ℕ) {c : M} (h : (piDepthLeF I β n).Realize Empty.elim ![c]) :
    (piDepthLeF I β (n + 1)).Realize Empty.elim ![c] := by
  rw [realize_piDepthLeF_iff hI] at h ⊢
  rcases h with ⟨hc, d, hd, hπ, hle⟩
  refine ⟨hc, d, hd, hπ, hle.trans ?_⟩
  rw [evalNumeral_eq_natCast, evalNumeral_eq_natCast, Nat.cast_add, Nat.cast_one]
  exact le_add_of_nonneg_right zero_le_one

private lemma hasQuadPolF_mono {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) {pol : ℕ}
    {len₁ w₁ len₂ w₂ c k e : M}
    (hsub : ∀ q : M, (inSeqArrayF I β).Realize Empty.elim ![q, len₁, w₁] →
      (inSeqArrayF I β).Realize Empty.elim ![q, len₂, w₂])
    (hq : (hasQuadPolF I β pol).Realize Empty.elim ![len₁, w₁, c, k, e]) :
    (hasQuadPolF I β pol).Realize Empty.elim ![len₂, w₂, c, k, e] := by
  rw [realize_hasQuadPolF_iff hI] at hq ⊢
  rcases hq with ⟨hc, hk, q, c', k', p', hc', hk', hp', hπc, hπk, hπp, hqd, hqi⟩
  exact ⟨hc, hk, q, c', k', p', hc', hk', hp', hπc, hπk, hπp, hqd, hsub q hqi⟩

private noncomputable def satInductiveF (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (n : ℕ) (cutPrev : L.BoundedFormula Empty 1) :
    L.BoundedFormula Empty 1 :=
  cutPrev ⊓ ∀' ((domTerm I 1 ⊓ transArith2 I leArith 1 0) ⟹ ∀' (domTerm I 2 ⟹ ∀' (
    ((subst1 (sigmaDepthLeF I β n) &1 ⊓ subst3 (seqSatSigmaF L I β (n + 1)) &1 &2 &3) ⟹
      subst3 (seqSatSigmaF L I β n) &1 &2 &3) ⊓
    ((subst1 (piDepthLeF I β n) &1 ⊓ ∼(subst3 (seqSatPiF L I β (n + 1)) &1 &2 &3)) ⟹
      ∼(subst3 (seqSatPiF L I β n) &1 &2 &3)) ⊓
    (subst3 (seqSatSigmaF L I β (n + 1)) &1 &2 &3 ⟹
      subst3 (seqSatPiF L I β (n + 1)) &1 &2 &3) ⊓
    ((subst1 (sigmaDepthLeF I β (n + 1)) &1 ⊓ subst1 (piDepthLeF I β (n + 1)) &1) ⟹
      (subst3 (seqSatSigmaF L I β (n + 1)) &1 &2 &3 ⇔
        subst3 (seqSatPiF L I β (n + 1)) &1 &2 &3)))))

/-- $T$-provable definable cut of `I` on which `seqSatSigmaF L I β n` and `seqSatPiF L I β n`
satisfy the Tarskian compositional clauses for $\Sigma_n^* / \Pi_n^*$ formulas. -/
@[no_expose]
noncomputable def seqCutSat (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) : ℕ → L.BoundedFormula Empty 1
  | 0 => seqCutQF L I β hI hSeq
  | n + 1 => solovayCutF I (satInductiveF L I β n (seqCutSat L I β hI hSeq n))

/-- At level `0`, `seqCutSat` equals `seqCutQF`. -/
@[simp]
theorem seqCutSat_zero (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    seqCutSat L I β hI hSeq 0 = seqCutQF L I β hI hSeq := by
  rw [seqCutSat]

private def SatStepProp (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) (M : Type w) [L.Structure M] (y k e : M) : Prop :=
  ((sigmaDepthLeF I β n).Realize Empty.elim ![y] →
    (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![y, k, e] →
    (seqSatSigmaF L I β n).Realize Empty.elim ![y, k, e]) ∧
  ((piDepthLeF I β n).Realize Empty.elim ![y] →
    ¬ (seqSatPiF L I β (n + 1)).Realize Empty.elim ![y, k, e] →
    ¬ (seqSatPiF L I β n).Realize Empty.elim ![y, k, e]) ∧
  ((seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![y, k, e] →
    (seqSatPiF L I β (n + 1)).Realize Empty.elim ![y, k, e]) ∧
  ((sigmaDepthLeF I β (n + 1)).Realize Empty.elim ![y] →
    (piDepthLeF I β (n + 1)).Realize Empty.elim ![y] →
    ((seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![y, k, e] ↔
      (seqSatPiF L I β (n + 1)).Realize Empty.elim ![y, k, e]))

private def SatLevelProp (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) (M : Type w) [Nonempty M]
    [L.Structure M] [M ⊨ T] (c : M) : Prop :=
  let hV := hI.validIn_of_models M
  let _ := hV.quotientStructure
  have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
  let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
  (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c] ∧
  ∀ y ∈ I.domSet M, hV.proj y ≤ hV.proj c → ∀ k ∈ I.domSet M, ∀ e : M,
    SatStepProp L I β n M y k e

private lemma realize_satInductiveF_iff (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M]
    [L.Structure M] [M ⊨ T] {c : M} (hc : c ∈ I.domSet M) :
    (satInductiveF L I β n (seqCutSat L I β hI hSeq n)).Realize Empty.elim ![c] ↔
      SatLevelProp L I β hI hSeq n M c := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  rw [satInductiveF, SatLevelProp]
  simp only [SatStepProp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_iff,
    realize_domTerm_iff, realize_subst1_iff, realize_subst3_iff, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, and_imp]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_right fun hy ↦
    imp_congr ?_ (forall_congr' fun k ↦ imp_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_)
  · have hIM := hV.interprets_quotient
    rw [realize_transArith2_iff hIM leArith 1 0 (by simpa using hy) (by simpa using hc),
      realize_leArith_iff]; rfl
  · simp only [and_assoc]; rfl

private def SeqCutModelClauses (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) (M : Type w) [Nonempty M]
    [L.Structure M] [M ⊨ T] : Prop :=
  (∀ {c : M}, (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c] →
    (seqCutQF L I β hI hSeq).Realize Empty.elim ![c]) ∧
  (∀ {c k : M} (e : M),
    (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c] → k ∈ I.domSet M →
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    (((sigmaDepthLeF I β n).Realize Empty.elim ![c] ∧
        (piDepthLeF I β n).Realize Empty.elim ![c]) →
      ((seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ↔
        (seqSatPiF L I β n).Realize Empty.elim ![c, k, e])) ∧
    (falsumCodeF.Realize Empty.elim ![hV.proj c] →
      ¬ (seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ∧
      ¬ (seqSatPiF L I β n).Realize Empty.elim ![c, k, e]) ∧
    (∀ t₁ t₂ : M, t₁ ∈ I.domSet M → t₂ ∈ I.domSet M →
      equalCodeF.Realize Empty.elim ![hV.proj t₁, hV.proj t₂, hV.proj c] →
      (((seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ↔
          (qfSatF L I β).Realize Empty.elim ![c, e]) ∧
        ((seqSatPiF L I β n).Realize Empty.elim ![c, k, e] ↔
          (qfSatF L I β).Realize Empty.elim ![c, e]))) ∧
    (∀ {r : ℕ} (R : L.Relations r) {argsm : M} (ts : Fin r → M),
      (∀ i : Fin r, ts i ∈ I.domSet M) →
      relCodeF.Realize Empty.elim ![evalNumeral _ r,
        evalNumeral _ (ComputableLanguage.encodeRel R), hV.proj argsm, hV.proj c] →
      (listCodeFormula r).Realize Empty.elim
        (Fin.cons (hV.proj argsm) (fun i ↦ hV.proj (ts i))) →
      (((seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ↔
          (qfSatF L I β).Realize Empty.elim ![c, e]) ∧
        ((seqSatPiF L I β n).Realize Empty.elim ![c, k, e] ↔
          (qfSatF L I β).Realize Empty.elim ![c, e]))) ∧
    (∀ a b : M, a ∈ I.domSet M → b ∈ I.domSet M →
      impCodeF.Realize Empty.elim ![hV.proj a, hV.proj b, hV.proj c] →
      (seqCutSat L I β hI hSeq n).Realize Empty.elim ![a] ∧
      (seqCutSat L I β hI hSeq n).Realize Empty.elim ![b] ∧
      ((sigmaDepthLeF I β n).Realize Empty.elim ![c] →
        (piDepthLeF I β n).Realize Empty.elim ![a] ∧
        (sigmaDepthLeF I β n).Realize Empty.elim ![b] ∧
        ((seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ↔
          ((seqSatPiF L I β n).Realize Empty.elim ![a, k, e] →
            (seqSatSigmaF L I β n).Realize Empty.elim ![b, k, e]))) ∧
      ((piDepthLeF I β n).Realize Empty.elim ![c] →
        (sigmaDepthLeF I β n).Realize Empty.elim ![a] ∧
        (piDepthLeF I β n).Realize Empty.elim ![b] ∧
        ((seqSatPiF L I β n).Realize Empty.elim ![c, k, e] ↔
          ((seqSatSigmaF L I β n).Realize Empty.elim ![a, k, e] →
            (seqSatPiF L I β n).Realize Empty.elim ![b, k, e])))) ∧
    (∀ a : M, a ∈ I.domSet M → allCodeF.Realize Empty.elim ![hV.proj a, hV.proj c] →
      (seqCutSat L I β hI hSeq n).Realize Empty.elim ![a] ∧
      ((piDepthLeF I β n).Realize Empty.elim ![c] →
        (piDepthLeF I β n).Realize Empty.elim ![a] ∧
        ((seqSatPiF L I β n).Realize Empty.elim ![c, k, e] ↔
          ∀ x e' : M, (isEnvExtendF I β).Realize Empty.elim ![k, e, x, e'] →
            ∀ s ∈ I.domSet M, hV.proj s = hV.proj k + 1 →
              (seqSatPiF L I β n).Realize Empty.elim ![a, s, e'])) ∧
      ((sigmaDepthLeF I β n).Realize Empty.elim ![c] →
        ((seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ↔
          (seqSatPiF L I β n).Realize Empty.elim ![c, k, e]))))

private lemma cut_mem_dom {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {φ : L.BoundedFormula Empty 1}
    (hCut : I.IsDefinableCut T φ) {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c : M}
    (hc : φ.Realize Empty.elim ![c]) : c ∈ I.domSet M :=
  (I.realize_cutSubsetDomSentence_iff M _).mp (hCut.2.1.realize_sentence M) c hc

private lemma cut_downward {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) {φ : L.BoundedFormula Empty 1}
    (hCut : I.IsDefinableCut T φ) {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c a : M}
    (hc : φ.Realize Empty.elim ![c]) (ha : a ∈ I.domSet M)
    (hle : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      hV.proj a ≤ hV.proj c) :
    φ.Realize Empty.elim ![a] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  exact ((I.realize_cutDownwardClosedSentence_iff hV.interprets_quotient _).mp
    (hCut.2.2.2.2.2.2.realize_sentence M)) c a (cut_mem_dom hCut hc) ha hc ((relMap_le _).mpr hle)

private lemma mem_of_forall_imp {L : Language.{0, 0}} {T : L.Theory}
    {φ ψ : L.BoundedFormula Empty 1} (h : T ⊨ᵇ ∀' (φ ⟹ ψ))
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c : M}
    (hc : φ.Realize Empty.elim ![c]) : ψ.Realize Empty.elim ![c] := by
  have himp := h.realize_sentence M
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp] at himp
  have h1 : Fin.snoc (α := fun _ ↦ M) default c = ![c] := by ext i; fin_cases i; rfl
  rw [← h1]; exact himp c (by simpa [h1] using hc)

private lemma seqCutDepth_of_mem_seqCutQF {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c : M} (hc_cut : (seqCutQF L I β hI hSeq).Realize Empty.elim ![c]) :
    (seqCutDepth I β hI hSeq).Realize Empty.elim ![c] :=
  mem_of_forall_imp (seqCutQF_imp_seqCutDepth L I β hI hSeq) hc_cut

private lemma depth_imp_of_mem_seqCutDepth {L : Language.{0, 0}}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {a b c : M} (hc_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![c])
    (ha : a ∈ I.domSet M) (hb : b ∈ I.domSet M)
    (himp : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      impCodeF.Realize Empty.elim ![hV.proj a, hV.proj b, hV.proj c]) (n : ℕ) :
    ((sigmaDepthLeF I β n).Realize Empty.elim ![c] →
      (piDepthLeF I β n).Realize Empty.elim ![a] ∧
      (sigmaDepthLeF I β n).Realize Empty.elim ![b]) ∧
    ((piDepthLeF I β n).Realize Empty.elim ![c] →
      (sigmaDepthLeF I β n).Realize Empty.elim ![a] ∧
      (piDepthLeF I β n).Realize Empty.elim ![b]) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  have hCut := isDefinableCut_seqCutDepth I β hI hSeq
  have hlt := impCodeF_lt_of_paMinus himp
  have ha_cut := cut_downward hI hCut hc_cut ha hlt.2.2.1.le
  have hb_cut := cut_downward hI hCut hc_cut hb hlt.2.2.2.le
  have huc := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hc_cut
  have hua := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq ha_cut
  have hub := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hb_cut
  obtain ⟨dsc, hdsc, hσc, huc_s⟩ := huc.1; obtain ⟨dpc, hdpc, hπc, huc_p⟩ := huc.2
  obtain ⟨_, _, hσa, _⟩ := hua.1; obtain ⟨dpa, hdpa, hπa, _⟩ := hua.2
  obtain ⟨dsb, hdsb, hσb, _⟩ := hub.1; obtain ⟨dpb, hdpb, hπb, _⟩ := hub.2
  obtain ⟨_, _, hmax_s, hmax_p⟩ := sigma_pi_depthAt_imp_of_mem_seqCutDepth hI hSeq hc_cut
    ha hb ‹_› hdpa hdsb hdpb hdsc hdpc himp hσa hπa hσb hπb hσc hπc
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [realize_sigmaDepthLeF_iff hIM] at h
    rcases h with ⟨_, d, hd, hσd, hle⟩; rw [huc_s d hd hσd, hmax_s] at hle
    exact ⟨(realize_piDepthLeF_iff hIM n a).mpr
        ⟨ha, dpa, hdpa, hπa, (le_max_left _ _).trans hle⟩,
      (realize_sigmaDepthLeF_iff hIM n b).mpr
        ⟨hb, dsb, hdsb, hσb, (le_max_right _ _).trans hle⟩⟩
  · rw [realize_piDepthLeF_iff hIM] at h
    rcases h with ⟨_, d, hd, hπd, hle⟩; rw [huc_p d hd hπd, hmax_p] at hle
    exact ⟨(realize_sigmaDepthLeF_iff hIM n a).mpr
        ⟨ha, _, ‹_›, hσa, (le_max_left _ _).trans hle⟩,
      (realize_piDepthLeF_iff hIM n b).mpr
        ⟨hb, dpb, hdpb, hπb, (le_max_right _ _).trans hle⟩⟩

private lemma depth_all_of_mem_seqCutDepth {L : Language.{0, 0}}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {a c : M} (hc_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![c])
    (ha : a ∈ I.domSet M)
    (hall : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      allCodeF.Realize Empty.elim ![hV.proj a, hV.proj c]) (n : ℕ) :
    ((piDepthLeF I β n).Realize Empty.elim ![c] →
      (piDepthLeF I β n).Realize Empty.elim ![a] ∧ 1 ≤ n) ∧
    ((sigmaDepthLeF I β (n + 1)).Realize Empty.elim ![c] →
      (piDepthLeF I β n).Realize Empty.elim ![c]) ∧
    ((sigmaDepthLeF I β n).Realize Empty.elim ![c] →
      (piDepthLeF I β n).Realize Empty.elim ![c]) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
  have _ := canonicallyOrderedAddOfPaMinus Q
  have hCut := isDefinableCut_seqCutDepth I β hI hSeq; have hIM := hV.interprets_quotient
  have hc := cut_mem_dom hCut hc_cut
  have ha_cut := cut_downward hI hCut hc_cut ha (allCodeF_lt_of_paMinus hall).2.le
  have huc := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hc_cut
  have hua := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq ha_cut
  obtain ⟨dsc, hdsc, hσc, huc_s⟩ := huc.1; obtain ⟨dpc, hdpc, hπc, huc_p⟩ := huc.2
  obtain ⟨dpa, hdpa, hπa, _⟩ := hua.2
  obtain ⟨_, hds_eq, hdp_eq⟩ := sigma_pi_depthAt_all_of_mem_seqCutDepth hI hSeq hc_cut
    ha hdpa hdsc hdpc hall hπa hσc hπc
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [realize_piDepthLeF_iff hIM] at h
    rcases h with ⟨_, d, hd, hπd, hle⟩; rw [huc_p d hd hπd, hdp_eq] at hle
    have h1n : 1 ≤ n := (natCast_le_natCast_iff_paMinus 1 n).mp <| by
      simpa only [evalNumeral_eq_natCast, Nat.cast_one] using
        (le_max_left (1 : Q) (hV.proj dpa)).trans hle
    exact ⟨(realize_piDepthLeF_iff hIM n a).mpr
        ⟨ha, dpa, hdpa, hπa, (le_max_right _ _).trans hle⟩, h1n⟩
  · rw [realize_sigmaDepthLeF_iff hIM] at h
    rcases h with ⟨_, d, hd, hσd, hle⟩
    rw [huc_s d hd hσd, hds_eq, hdp_eq.symm, evalNumeral_eq_natCast, Nat.cast_add,
      Nat.cast_one, ← evalNumeral_eq_natCast] at hle
    exact (realize_piDepthLeF_iff hIM n c).mpr
      ⟨hc, dpc, hdpc, hπc, (add_le_add_iff_right (1 : Q)).mp hle⟩
  · rw [realize_sigmaDepthLeF_iff hIM] at h
    rcases h with ⟨_, d, hd, hσd, hle⟩; rw [huc_s d hd hσd, hds_eq, hdp_eq.symm] at hle
    exact (realize_piDepthLeF_iff hIM n c).mpr ⟨hc, dpc, hdpc, hπc, le_self_add.trans hle⟩

private lemma depth_other_zero_of_mem_seqCutDepth {L : Language.{0, 0}}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c : M} (hc_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![c])
    (hnimp : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      ¬ ∃ a b, impCodeF.Realize Empty.elim ![a, b, hV.proj c])
    (hnall : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      ¬ ∃ a, allCodeF.Realize Empty.elim ![a, hV.proj c]) (n : ℕ) :
    (sigmaDepthLeF I β n).Realize Empty.elim ![c] ∧
    (piDepthLeF I β n).Realize Empty.elim ![c] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have _ := canonicallyOrderedAddOfPaMinus Q
  have hc := cut_mem_dom (isDefinableCut_seqCutDepth I β hI hSeq) hc_cut
  have hu := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hc_cut
  obtain ⟨dsc, hdsc, hσc, _⟩ := hu.1; obtain ⟨dpc, hdpc, hπc, _⟩ := hu.2
  obtain ⟨hzs, hzp⟩ := sigma_pi_depthAt_other_of_mem_seqCutDepth hI hSeq hc_cut hdsc hdpc
    hnimp hnall hσc hπc
  have h0n : (0 : Q) ≤ evalNumeral Q n := by rw [evalNumeral_eq_natCast]; exact zero_le
  exact ⟨(realize_sigmaDepthLeF_iff hV.interprets_quotient n c).mpr
      ⟨hc, dsc, hdsc, hσc, hzs ▸ h0n⟩,
    (realize_piDepthLeF_iff hV.interprets_quotient n c).mpr
      ⟨hc, dpc, hdpc, hπc, hzp ▸ h0n⟩⟩

private lemma sigSucc_of_quad {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hIM : I.Interprets M N π) {n : ℕ}
    {len w c k e : M} (hc : c ∈ I.domSet M) (hk : k ∈ I.domSet M)
    (hlen : (seqCutConcatF I β).Realize Empty.elim ![len])
    (hW : IsSeqWitnessTable (L := L) (I := I) (β := β) π n (seqSatSigmaF L I β n)
      (seqSatPiF L I β n) len w)
    (hq : (hasQuadPolF I β 1).Realize Empty.elim ![len, w, c, k, e]) :
    (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![c, k, e] :=
  (realize_seqSatSigmaF_succ_iff hIM n c k e).mpr ⟨hc, hk, len, w, hlen, hW, hq⟩

private lemma not_piSucc_of_quad {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hIM : I.Interprets M N π) {n : ℕ}
    {len w c k e : M} (hlen : (seqCutConcatF I β).Realize Empty.elim ![len])
    (hW : IsSeqWitnessTable (L := L) (I := I) (β := β) π n (seqSatSigmaF L I β n)
      (seqSatPiF L I β n) len w)
    (hq : (hasQuadPolF I β 0).Realize Empty.elim ![len, w, c, k, e]) :
    ¬ (seqSatPiF L I β (n + 1)).Realize Empty.elim ![c, k, e] :=
  fun h ↦ ((realize_seqSatPiF_succ_iff hIM n c k e).mp h).2.2 ⟨len, w, hlen, hW, hq⟩

private lemma mk_seqSatSigmaF_succ {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hIM : I.Interprets M N π) {n : ℕ}
    {len w q c k e p1 : M} (hc : c ∈ I.domSet M) (hk : k ∈ I.domSet M) (hp1 : p1 ∈ I.domSet M)
    (hlen : (seqCutConcatF I β).Realize Empty.elim ![len])
    (hW : IsSeqWitnessTable (I := I) (β := β) π n (seqSatSigmaF L I β n)
      (seqSatPiF L I β n) len w) (hπ1 : π p1 = 1)
    (hquad : (isTuple4F I β).Realize Empty.elim ![c, k, e, p1, q])
    (hin : (inSeqArrayF I β).Realize Empty.elim ![q, len, w]) :
    (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![c, k, e] :=
  sigSucc_of_quad hIM hc hk hlen hW ((realize_hasQuadPolF_iff hIM 1 len w c k e).mpr
    ⟨hc, hk, q, c, k, p1, hc, hk, hp1, rfl, rfl, hπ1, hquad, hin⟩)

private lemma not_seqSatPiF_succ_of_neg {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N]
    [LinearOrder N] [CompatibleArithmetic N] {π : M → N} (hIM : I.Interprets M N π) {n : ℕ}
    {len w q c k e p0 : M} (hc : c ∈ I.domSet M) (hk : k ∈ I.domSet M) (hp0 : p0 ∈ I.domSet M)
    (hlen : (seqCutConcatF I β).Realize Empty.elim ![len])
    (hW : IsSeqWitnessTable (I := I) (β := β) π n (seqSatSigmaF L I β n)
      (seqSatPiF L I β n) len w) (hπ0 : π p0 = 0)
    (hquad : (isTuple4F I β).Realize Empty.elim ![c, k, e, p0, q])
    (hin : (inSeqArrayF I β).Realize Empty.elim ![q, len, w]) :
    ¬ (seqSatPiF L I β (n + 1)).Realize Empty.elim ![c, k, e] :=
  not_piSucc_of_quad hIM hlen hW ((realize_hasQuadPolF_iff hIM 0 len w c k e).mpr
    ⟨hc, hk, q, c, k, p0, hc, hk, hp0, rfl, rfl, hπ0, hquad, hin⟩)

private lemma leaf_witness_aux {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {n : ℕ} {c k e : M} (hc : c ∈ I.domSet M) (hk : k ∈ I.domSet M)
    (pol : ℕ) (hpol : pol = 0 ∨ pol = 1)
    (hcl : ∀ {Q : Type w} [CommSemiring Q] [LinearOrder Q] [CompatibleArithmetic Q]
      {π : M → Q}, I.Interprets M Q π → ∀ p len w : M, p ∈ I.domSet M →
        (if pol = 0 then π p = 0 else π p = 1) →
        (seqPosClauseF I β n (seqSatSigmaF L I β n) (seqSatPiF L I β n)).Realize Empty.elim
            ![len, w, c, k, e, p] ∨
          (seqNegClauseF I β n (seqSatSigmaF L I β n) (seqSatPiF L I β n)).Realize Empty.elim
            ![len, w, c, k, e, p]) :
    if pol = 0 then ¬ (seqSatPiF L I β (n + 1)).Realize Empty.elim ![c, k, e]
    else (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![c, k, e] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  rcases hpol with rfl | rfl
  · obtain ⟨p, hp, hπp⟩ := hIM.surjOn_dom (0 : Q)
    obtain ⟨len, w, q, hlen, hW, hquad, hin⟩ := isSeqWitnessTable_singleton hI hSeq hc hk hp
      (fun len w ↦ hcl hIM p len w hp (by simp [hπp]))
    simpa using not_seqSatPiF_succ_of_neg hIM hc hk hp hlen hW hπp hquad hin
  · obtain ⟨p, hp, hπp⟩ := hIM.surjOn_dom (1 : Q)
    obtain ⟨len, w, q, hlen, hW, hquad, hin⟩ := isSeqWitnessTable_singleton hI hSeq hc hk hp
      (fun len w ↦ hcl hIM p len w hp (by simp [hπp]))
    simpa using mk_seqSatSigmaF_succ hIM hc hk hp hlen hW hπp hquad hin

private lemma posLeaf_sigma {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {n : ℕ} {c k e : M} (hc : c ∈ I.domSet M) (hk : k ∈ I.domSet M)
    (hσ : (sigmaDepthLeF I β n).Realize Empty.elim ![c])
    (hsat : (seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e]) :
    (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![c, k, e] :=
  leaf_witness_aux hI hSeq hc hk 1 (Or.inr rfl) fun hIM _ _ _ hp hπ ↦ Or.inl
    ((realize_seqPosClauseF_iff hIM n _ _ hc hp).mpr ⟨hπ, Or.inl ⟨hσ, hsat⟩⟩)

private lemma posLeaf_pi {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {n : ℕ} {c k e : M} (hc : c ∈ I.domSet M) (hk : k ∈ I.domSet M)
    (hπ : (piDepthLeF I β n).Realize Empty.elim ![c])
    (hsat : (seqSatPiF L I β n).Realize Empty.elim ![c, k, e]) :
    (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![c, k, e] :=
  leaf_witness_aux hI hSeq hc hk 1 (Or.inr rfl) fun hIM _ _ _ hp hπ1 ↦ Or.inl
    ((realize_seqPosClauseF_iff hIM n _ _ hc hp).mpr ⟨hπ1, Or.inr (Or.inl ⟨hπ, hsat⟩)⟩)

private lemma negLeaf_pi {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {n : ℕ} {c k e : M} (hc : c ∈ I.domSet M) (hk : k ∈ I.domSet M)
    (hπ : (piDepthLeF I β n).Realize Empty.elim ![c])
    (hnsat : ¬ (seqSatPiF L I β n).Realize Empty.elim ![c, k, e]) :
    ¬ (seqSatPiF L I β (n + 1)).Realize Empty.elim ![c, k, e] :=
  leaf_witness_aux hI hSeq hc hk 0 (Or.inl rfl) fun hIM _ _ _ hp hπ0 ↦ Or.inr
    ((realize_seqNegClauseF_iff hIM n _ _ hc hk hp).mpr ⟨hπ0, Or.inl ⟨hπ, hnsat⟩⟩)

private lemma negLeaf_sigma {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {n : ℕ} {c k e : M} (hc : c ∈ I.domSet M) (hk : k ∈ I.domSet M)
    (hσ : (sigmaDepthLeF I β n).Realize Empty.elim ![c])
    (hnsat : ¬ (seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e]) :
    ¬ (seqSatPiF L I β (n + 1)).Realize Empty.elim ![c, k, e] :=
  leaf_witness_aux hI hSeq hc hk 0 (Or.inl rfl) fun hIM _ _ _ hp hπ0 ↦ Or.inr
    ((realize_seqNegClauseF_iff hIM n _ _ hc hk hp).mpr ⟨hπ0, Or.inr (Or.inl ⟨hσ, hnsat⟩)⟩)

private lemma unpackWitnessTuple {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I) (n pol : ℕ)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {len w c k e : M}
    (hW : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      IsSeqWitnessTable (I := I) (β := β) hV.proj n (seqSatSigmaF L I β n)
        (seqSatPiF L I β n) len w)
    (hq : (hasQuadPolF I β pol).Realize Empty.elim ![len, w, c, k, e]) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    ∃ c' k' p : M, c' ∈ I.domSet M ∧ k' ∈ I.domSet M ∧ p ∈ I.domSet M ∧
      hV.proj c' = hV.proj c ∧ hV.proj k' = hV.proj k ∧
      (if pol = 0 then hV.proj p = 0 else hV.proj p = 1) ∧
      ((seqPosClauseF I β n (seqSatSigmaF L I β n) (seqSatPiF L I β n)).Realize Empty.elim
          ![len, w, c', k', e, p] ∨
       (seqNegClauseF I β n (seqSatSigmaF L I β n) (seqSatPiF L I β n)).Realize Empty.elim
          ![len, w, c', k', e, p]) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  obtain ⟨_, _, _, c', k', p, hc', hk', hp, hπc, hπk, hπp, hquad, hin⟩ :=
    (realize_hasQuadPolF_iff hIM pol len w c k e).mp hq
  obtain ⟨_, j, hj, hjlt, hqj⟩ := (realize_inSeqArrayF_iff hIM _ len w).mp hin
  obtain ⟨q', _, _, _, _, hq'j, _, _, _, hquad', hcl⟩ := hW.2 j hj hjlt
  obtain ⟨y₀, hy₀⟩ := ((realize_isSeqArrayF_iff hIM len w).mp hW.1).2 j hj hjlt
  have hqq : _ = q' := ((hy₀ _).mp hqj).trans ((hy₀ q').mp hq'j).symm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := isTuple4F_inj hIM hquad (hqq ▸ hquad')
  exact ⟨c', k', p, hc', hk', hp, hπc, hπk, hπp, hcl⟩

private lemma unpackPosWitness {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I) (n : ℕ)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c k e : M}
    (hsat : (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![c, k, e]) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    ∃ len w c' k' p : M, (seqCutConcatF I β).Realize Empty.elim ![len] ∧
      IsSeqWitnessTable (I := I) (β := β) hV.proj n (seqSatSigmaF L I β n)
        (seqSatPiF L I β n) len w ∧
      c' ∈ I.domSet M ∧ k' ∈ I.domSet M ∧ p ∈ I.domSet M ∧
      hV.proj c' = hV.proj c ∧ hV.proj k' = hV.proj k ∧
      (seqPosClauseF I β n (seqSatSigmaF L I β n) (seqSatPiF L I β n)).Realize Empty.elim
        ![len, w, c', k', e, p] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  obtain ⟨_, _, len, w, hlen_cut, hW, hq⟩ := (realize_seqSatSigmaF_succ_iff hIM n c k e).mp hsat
  obtain ⟨c', k', p, hc', hk', hp, hπc, hπk, hπp, hpos | hneg⟩ :=
    unpackWitnessTuple hI n 1 hW hq
  · exact ⟨len, w, c', k', p, hlen_cut, hW, hc', hk', hp, hπc, hπk, hpos⟩
  · have _ := isStrictOrderedRingOfPaMinus Q
    rw [realize_seqNegClauseF_iff hIM n _ _ hc' hk' hp] at hneg
    have h1 : hV.proj p = 1 := by simpa using hπp
    exact absurd (h1.symm.trans hneg.1) one_ne_zero

private lemma exists_negWitness_table {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I) (n : ℕ)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c k e : M}
    (hc : c ∈ I.domSet M) (hk : k ∈ I.domSet M)
    (hnsat : ¬ (seqSatPiF L I β (n + 1)).Realize Empty.elim ![c, k, e]) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    ∃ len w : M, (seqCutConcatF I β).Realize Empty.elim ![len] ∧
      IsSeqWitnessTable (I := I) (β := β) hV.proj n (seqSatSigmaF L I β n)
        (seqSatPiF L I β n) len w ∧
      (hasQuadPolF I β 0).Realize Empty.elim ![len, w, c, k, e] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; by_contra hnone
  exact hnsat ((realize_seqSatPiF_succ_iff hV.interprets_quotient n c k e).mpr ⟨hc, hk, hnone⟩)

private lemma unpackNegWitness {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I) (n : ℕ)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c k e : M}
    (hc : c ∈ I.domSet M) (hk : k ∈ I.domSet M)
    (hnsat : ¬ (seqSatPiF L I β (n + 1)).Realize Empty.elim ![c, k, e]) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    ∃ len w c' k' p : M, (seqCutConcatF I β).Realize Empty.elim ![len] ∧
      IsSeqWitnessTable (I := I) (β := β) hV.proj n (seqSatSigmaF L I β n)
        (seqSatPiF L I β n) len w ∧
      c' ∈ I.domSet M ∧ k' ∈ I.domSet M ∧ p ∈ I.domSet M ∧
      hV.proj c' = hV.proj c ∧ hV.proj k' = hV.proj k ∧
      (seqNegClauseF I β n (seqSatSigmaF L I β n) (seqSatPiF L I β n)).Realize Empty.elim
        ![len, w, c', k', e, p] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  obtain ⟨len, w, hlen_cut, hW, hq⟩ := exists_negWitness_table hI n hc hk hnsat
  obtain ⟨c', k', p, hc', hk', hp, hπc, hπk, hπp, hpos | hneg⟩ := unpackWitnessTuple hI n 0 hW hq
  · have _ := isStrictOrderedRingOfPaMinus Q
    rw [realize_seqPosClauseF_iff hIM n _ _ hc' hp] at hpos
    exact absurd ((by simpa using hπp : hV.proj p = 0).symm.trans hpos.1) zero_ne_one
  · exact ⟨len, w, c', k', p, hlen_cut, hW, hc', hk', hp, hπc, hπk, hneg⟩

private lemma satLevelProp_step (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {n : ℕ}
    (hCut_n : I.IsDefinableCut T (seqCutSat L I β hI hSeq n))
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    (hCl_n : SeqCutModelClauses L I β hI hSeq n M) {y : M}
    (hy_cut : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![y])
    (hlt_ind : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      ∀ z ∈ I.domSet M, hV.proj z < hV.proj y → ∀ k ∈ I.domSet M, ∀ e : M,
        SatStepProp L I β n M z k e) :
    ∀ k ∈ I.domSet M, ∀ e : M, SatStepProp L I β n M y k e := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  have _ := isStrictOrderedRingOfPaMinus Q
  obtain ⟨hSub_n, hCl_fn⟩ := hCl_n
  have hy_dom := cut_mem_dom hCut_n hy_cut
  have hy_depth := seqCutDepth_of_mem_seqCutQF hI hSeq (hSub_n hy_cut)
  have hA : ∀ k ∈ I.domSet M, ∀ e : M,
      (sigmaDepthLeF I β n).Realize Empty.elim ![y] →
      (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![y, k, e] →
      (seqSatSigmaF L I β n).Realize Empty.elim ![y, k, e] := by
    intro k hk e hσy hsat
    obtain ⟨len, w, c', k', p, hlen_cut, hW, hc', hk', hp, hπc, hπk, hpos⟩ :=
      unpackPosWitness hI n hsat
    rw [realize_seqPosClauseF_iff hIM n _ _ hc' hp] at hpos
    have hc'_cut := cut_downward hI hCut_n hy_cut hc' hπc.le
    rcases hpos.2 with ⟨_, hsat_n⟩ | ⟨hπc', hpi_n⟩ | ⟨c₁, c₂, hc₁, hc₂, himp, hor⟩
    · exact (seqSatSigmaF_congr hIM n hc' hy_dom hk' hk hπc hπk e).1.mp hsat_n
    · have hσc' := (sigmaDepthLeF_congr hIM n hy_dom hc' hπc.symm).mp hσy
      have hsat_n := ((hCl_fn e hc'_cut hk').1 ⟨hσc', hπc'⟩).mpr hpi_n
      exact (seqSatSigmaF_congr hIM n hc' hy_dom hk' hk hπc hπk e).1.mp hsat_n
    · have hlt₁₂ := impCodeF_lt_of_paMinus himp
      have hσc' := (sigmaDepthLeF_congr hIM n hy_dom hc' hπc.symm).mp hσy
      obtain ⟨_, _, hdimp, _⟩ := (hCl_fn e hc'_cut hk').2.2.2.2.1 c₁ c₂ hc₁ hc₂ himp
      obtain ⟨hπc₁, hσc₂, himp_iff⟩ := hdimp hσc'
      refine (seqSatSigmaF_congr hIM n hc' hy_dom hk' hk hπc hπk e).1.mp
        (himp_iff.mpr fun hpi₁ ↦ ?_)
      rcases hor with hq₁ | hq₂
      · exact False.elim ((hlt_ind c₁ hc₁ (hπc ▸ hlt₁₂.2.2.1) k' hk' e).2.1 hπc₁
          (not_piSucc_of_quad hIM hlen_cut hW hq₁) hpi₁)
      · exact (hlt_ind c₂ hc₂ (hπc ▸ hlt₁₂.2.2.2) k' hk' e).1 hσc₂
          (sigSucc_of_quad hIM hc₂ hk' hlen_cut hW hq₂)
  have hB : ∀ k ∈ I.domSet M, ∀ e : M,
      (piDepthLeF I β n).Realize Empty.elim ![y] →
      ¬ (seqSatPiF L I β (n + 1)).Realize Empty.elim ![y, k, e] →
      ¬ (seqSatPiF L I β n).Realize Empty.elim ![y, k, e] := by
    intro k hk e hπy hnsat hpi
    obtain ⟨len, w, c', k', p, hlen_cut, hW, hc', hk', hp, hπc, hπk, hneg⟩ :=
      unpackNegWitness hI n hy_dom hk hnsat
    rw [realize_seqNegClauseF_iff hIM n _ _ hc' hk' hp] at hneg
    have hc'_cut := cut_downward hI hCut_n hy_cut hc' hπc.le
    have hpi' := (seqSatPiF_congr hIM n hy_dom hc' hk hk' hπc.symm hπk.symm e).mp hpi
    rcases hneg.2 with ⟨_, hnpi⟩ | ⟨hσc', hnsig⟩ | ⟨c₁, c₂, hc₁, hc₂, himp, hq₁, hq₂⟩ |
        ⟨c₀, s, x, e'', hc₀, hs, hsucc, hall, hext, hq⟩
    · exact hnpi hpi'
    · have hπc' := (piDepthLeF_congr hIM n hy_dom hc' hπc.symm).mp hπy
      exact hnsig (((hCl_fn e hc'_cut hk').1 ⟨hσc', hπc'⟩).mpr hpi')
    · have hlt₁₂ := impCodeF_lt_of_paMinus himp
      have hπc' := (piDepthLeF_congr hIM n hy_dom hc' hπc.symm).mp hπy
      obtain ⟨_, _, _, hdimp⟩ := (hCl_fn e hc'_cut hk').2.2.2.2.1 c₁ c₂ hc₁ hc₂ himp
      obtain ⟨hσc₁, hπc₂, himp_iff⟩ := hdimp hπc'
      have hsig₁ := (hlt_ind c₁ hc₁ (hπc ▸ hlt₁₂.2.2.1) k' hk' e).1 hσc₁
        (sigSucc_of_quad hIM hc₁ hk' hlen_cut hW hq₁)
      exact (hlt_ind c₂ hc₂ (hπc ▸ hlt₁₂.2.2.2) k' hk' e).2.1 hπc₂
        (not_piSucc_of_quad hIM hlen_cut hW hq₂) (himp_iff.mp hpi' hsig₁)
    · have hlt₀ := (allCodeF_lt_of_paMinus hall).2
      have hπc' := (piDepthLeF_congr hIM n hy_dom hc' hπc.symm).mp hπy
      obtain ⟨_, hdall, _⟩ := (hCl_fn e hc'_cut hk').2.2.2.2.2 c₀ hc₀ hall
      obtain ⟨hπc₀, hall_iff⟩ := hdall hπc'
      have hs_eq : hV.proj s = hV.proj k' + 1 := by simpa [realize_succF_iff] using hsucc
      exact (hlt_ind c₀ hc₀ (hπc ▸ hlt₀) s hs e'').2.1 hπc₀
        (not_piSucc_of_quad hIM hlen_cut hW hq) (hall_iff.mp hpi' x e'' hext s hs hs_eq)
  have hC : ∀ k ∈ I.domSet M, ∀ e : M,
      (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![y, k, e] →
      (seqSatPiF L I β (n + 1)).Realize Empty.elim ![y, k, e] := by
    intro k hk e hsat
    by_contra hnsat
    obtain ⟨len₁, w₁, c₁, k₁, p₁, hlen₁, hW₁, hc₁, hk₁, hp₁, hπc₁, hπk₁, hpos⟩ :=
      unpackPosWitness hI n hsat
    obtain ⟨len₂, w₂, c₂, k₂, p₂, hlen₂, hW₂, hc₂, hk₂, hp₂, hπc₂, hπk₂, hneg⟩ :=
      unpackNegWitness hI n hy_dom hk hnsat
    rw [realize_seqPosClauseF_iff hIM n _ _ hc₁ hp₁] at hpos
    rw [realize_seqNegClauseF_iff hIM n _ _ hc₂ hk₂ hp₂] at hneg
    have hπ12 : hV.proj c₁ = hV.proj c₂ := hπc₁.trans hπc₂.symm
    have hπk12 : hV.proj k₁ = hV.proj k₂ := hπk₁.trans hπk₂.symm
    have hc₁_cut := cut_downward hI hCut_n hy_cut hc₁ hπc₁.le
    have hc₂_cut := cut_downward hI hCut_n hy_cut hc₂ hπc₂.le
    have h_all_contra : ∀ {c₀ s x e''}, c₀ ∈ I.domSet M → s ∈ I.domSet M →
        succF.Realize Empty.elim ![hV.proj k₂, hV.proj s] →
        allCodeF.Realize Empty.elim ![hV.proj c₀, hV.proj c₂] →
        (isEnvExtendF I β).Realize Empty.elim ![k₂, e, x, e''] →
        (hasQuadPolF I β 0).Realize Empty.elim ![len₂, w₂, c₀, s, e''] →
        (piDepthLeF I β n).Realize Empty.elim ![c₂] →
        (seqSatPiF L I β n).Realize Empty.elim ![c₂, k₂, e] → False := by
      intro c₀ s x e'' hc₀ hs hsucc hall hext hq₀ hπ₂ hpi₂
      have hlt₀ := (allCodeF_lt_of_paMinus hall).2
      obtain ⟨_, hdall, _⟩ := (hCl_fn e hc₂_cut hk₂).2.2.2.2.2 c₀ hc₀ hall
      have hs_eq : hV.proj s = hV.proj k₂ + 1 := by simpa [realize_succF_iff] using hsucc
      have hsat₀ := posLeaf_pi hI hSeq hc₀ hs (hdall hπ₂).1
        ((hdall hπ₂).2.mp hpi₂ x e'' hext s hs hs_eq)
      exact not_piSucc_of_quad hIM hlen₂ hW₂ hq₀
        ((hlt_ind c₀ hc₀ (hπc₂ ▸ hlt₀) s hs e'').2.2.1 hsat₀)
    rcases hpos.2 with ⟨hσ₁, hsat₁⟩ | ⟨hπ₁, hpi₁⟩ | ⟨a₁, b₁, ha₁, hb₁, himp₁, hor₁⟩
    · have hσy := (sigmaDepthLeF_congr hIM n hc₁ hy_dom hπc₁).mp hσ₁
      have hsat_y := (seqSatSigmaF_congr hIM n hc₁ hy_dom hk₁ hk hπc₁ hπk₁ e).1.mp hsat₁
      rcases hneg.2 with ⟨hπ₂, hnpi₂⟩ | ⟨hσ₂, hnsig₂⟩ | ⟨a₂, b₂, ha₂, hb₂, himp₂, hq₁, hq₂⟩ |
          ⟨c₀, s, x, e'', hc₀, hs, hsucc, hall, hext, hq₀⟩
      · have hπy := (piDepthLeF_congr hIM n hc₂ hy_dom hπc₂).mp hπ₂
        have hpi_y := ((hCl_fn e hy_cut hk).1 ⟨hσy, hπy⟩).mp hsat_y
        exact hnpi₂ ((seqSatPiF_congr hIM n hy_dom hc₂ hk hk₂ hπc₂.symm hπk₂.symm e).mp hpi_y)
      · exact hnsig₂ ((seqSatSigmaF_congr hIM n hy_dom hc₂ hk hk₂ hπc₂.symm hπk₂.symm e).1.mp
          hsat_y)
      · have hlt := impCodeF_lt_of_paMinus himp₂
        obtain ⟨_, _, hdimp, _⟩ := (hCl_fn e hc₂_cut hk₂).2.2.2.2.1 a₂ b₂ ha₂ hb₂ himp₂
        obtain ⟨hπa, hσb, himp_iff⟩ := hdimp ((sigmaDepthLeF_congr hIM n hc₁ hc₂ hπ12).mp hσ₁)
        have hsat₂ := (seqSatSigmaF_congr hIM n hc₁ hc₂ hk₁ hk₂ hπ12 hπk12 e).1.mp hsat₁
        have hsat_a := sigSucc_of_quad hIM ha₂ hk₂ hlen₂ hW₂ hq₁
        have hpi_a : (seqSatPiF L I β n).Realize Empty.elim ![a₂, k₂, e] := by
          by_contra hnpi
          exact negLeaf_pi hI hSeq ha₂ hk₂ hπa hnpi
            ((hlt_ind a₂ ha₂ (hπc₂ ▸ hlt.2.2.1) k₂ hk₂ e).2.2.1 hsat_a)
        exact not_piSucc_of_quad hIM hlen₂ hW₂ hq₂
          ((hlt_ind b₂ hb₂ (hπc₂ ▸ hlt.2.2.2) k₂ hk₂ e).2.2.1
            (posLeaf_sigma hI hSeq hb₂ hk₂ hσb (himp_iff.mp hsat₂ hpi_a)))
      · have hσ₂ := (sigmaDepthLeF_congr hIM n hc₁ hc₂ hπ12).mp hσ₁
        have hπ₂ := (depth_all_of_mem_seqCutDepth hI hSeq
          (seqCutDepth_of_mem_seqCutQF hI hSeq (hSub_n hc₂_cut)) hc₀ hall n).2.2 hσ₂
        have hsat₂ := (seqSatSigmaF_congr hIM n hc₁ hc₂ hk₁ hk₂ hπ12 hπk12 e).1.mp hsat₁
        exact h_all_contra hc₀ hs hsucc hall hext hq₀ hπ₂
          (((hCl_fn e hc₂_cut hk₂).1 ⟨hσ₂, hπ₂⟩).mp hsat₂)
    · have hπy := (piDepthLeF_congr hIM n hc₁ hy_dom hπc₁).mp hπ₁
      have hpi_y := (seqSatPiF_congr hIM n hc₁ hy_dom hk₁ hk hπc₁ hπk₁ e).mp hpi₁
      rcases hneg.2 with ⟨hπ₂, hnpi₂⟩ | ⟨hσ₂, hnsig₂⟩ | ⟨a₂, b₂, ha₂, hb₂, himp₂, hq₁, hq₂⟩ |
          ⟨c₀, s, x, e'', hc₀, hs, hsucc, hall, hext, hq₀⟩
      · exact hnpi₂ ((seqSatPiF_congr hIM n hy_dom hc₂ hk hk₂ hπc₂.symm hπk₂.symm e).mp hpi_y)
      · have hσy := (sigmaDepthLeF_congr hIM n hc₂ hy_dom hπc₂).mp hσ₂
        have hsig_y := ((hCl_fn e hy_cut hk).1 ⟨hσy, hπy⟩).mpr hpi_y
        exact hnsig₂ ((seqSatSigmaF_congr hIM n hy_dom hc₂ hk hk₂ hπc₂.symm hπk₂.symm e).1.mp
          hsig_y)
      · have hlt := impCodeF_lt_of_paMinus himp₂
        obtain ⟨_, _, _, hdimp⟩ := (hCl_fn e hc₂_cut hk₂).2.2.2.2.1 a₂ b₂ ha₂ hb₂ himp₂
        obtain ⟨hσa, hπb, himp_iff⟩ := hdimp ((piDepthLeF_congr hIM n hc₁ hc₂ hπ12).mp hπ₁)
        have hpi₂ := (seqSatPiF_congr hIM n hc₁ hc₂ hk₁ hk₂ hπ12 hπk12 e).mp hpi₁
        have hsig_a := (hlt_ind a₂ ha₂ (hπc₂ ▸ hlt.2.2.1) k₂ hk₂ e).1 hσa
          (sigSucc_of_quad hIM ha₂ hk₂ hlen₂ hW₂ hq₁)
        exact not_piSucc_of_quad hIM hlen₂ hW₂ hq₂
          ((hlt_ind b₂ hb₂ (hπc₂ ▸ hlt.2.2.2) k₂ hk₂ e).2.2.1
            (posLeaf_pi hI hSeq hb₂ hk₂ hπb (himp_iff.mp hpi₂ hsig_a)))
      · exact h_all_contra hc₀ hs hsucc hall hext hq₀
          ((piDepthLeF_congr hIM n hc₁ hc₂ hπ12).mp hπ₁)
          ((seqSatPiF_congr hIM n hc₁ hc₂ hk₁ hk₂ hπ12 hπk12 e).mp hpi₁)
    · have hlt₁ := impCodeF_lt_of_paMinus himp₁
      rcases hneg.2 with ⟨hπ₂, hnpi₂⟩ | ⟨hσ₂, hnsig₂⟩ | ⟨a₂, b₂, ha₂, hb₂, himp₂, hq₁, hq₂⟩ |
          ⟨c₀, _, _, _, _, _, _, hall, _, _⟩
      · have hπ₁ := (piDepthLeF_congr hIM n hc₂ hc₁ hπ12.symm).mp hπ₂
        have hnpi₁ := mt (seqSatPiF_congr hIM n hc₁ hc₂ hk₁ hk₂ hπ12 hπk12 (L := L) (I := I)
          (β := β) e).mp hnpi₂
        obtain ⟨_, _, _, hdimp⟩ := (hCl_fn e hc₁_cut hk₁).2.2.2.2.1 a₁ b₁ ha₁ hb₁ himp₁
        obtain ⟨hσa, hπb, himp_iff⟩ := hdimp hπ₁
        rcases hor₁ with hq₀ | hq₁
        · have hsig_a : (seqSatSigmaF L I β n).Realize Empty.elim ![a₁, k₁, e] := by
            by_contra hnsig; exact hnpi₁ (himp_iff.mpr fun hs ↦ absurd hs hnsig)
          exact not_piSucc_of_quad hIM hlen₁ hW₁ hq₀
            ((hlt_ind a₁ ha₁ (hπc₁ ▸ hlt₁.2.2.1) k₁ hk₁ e).2.2.1
              (posLeaf_sigma hI hSeq ha₁ hk₁ hσa hsig_a))
        · have hpi_b : ¬ (seqSatPiF L I β n).Realize Empty.elim ![b₁, k₁, e] := fun hpi ↦
            hnpi₁ (himp_iff.mpr fun _ ↦ hpi)
          exact negLeaf_pi hI hSeq hb₁ hk₁ hπb hpi_b
            ((hlt_ind b₁ hb₁ (hπc₁ ▸ hlt₁.2.2.2) k₁ hk₁ e).2.2.1
              (sigSucc_of_quad hIM hb₁ hk₁ hlen₁ hW₁ hq₁))
      · have hσ₁ := (sigmaDepthLeF_congr hIM n hc₂ hc₁ hπ12.symm).mp hσ₂
        have hnsig₁ := mt (seqSatSigmaF_congr hIM n hc₁ hc₂ hk₁ hk₂ hπ12 hπk12 (L := L) (I := I)
          (β := β) e).1.mp hnsig₂
        obtain ⟨_, _, hdimp, _⟩ := (hCl_fn e hc₁_cut hk₁).2.2.2.2.1 a₁ b₁ ha₁ hb₁ himp₁
        obtain ⟨hπa, hσb, himp_iff⟩ := hdimp hσ₁
        rcases hor₁ with hq₀ | hq₁
        · have hpi_a : (seqSatPiF L I β n).Realize Empty.elim ![a₁, k₁, e] := by
            by_contra hnpi; exact hnsig₁ (himp_iff.mpr fun h ↦ absurd h hnpi)
          exact (hlt_ind a₁ ha₁ (hπc₁ ▸ hlt₁.2.2.1) k₁ hk₁ e).2.1 hπa
            (not_piSucc_of_quad hIM hlen₁ hW₁ hq₀) hpi_a
        · have hnsig_b : ¬ (seqSatSigmaF L I β n).Realize Empty.elim ![b₁, k₁, e] := fun hs ↦
            hnsig₁ (himp_iff.mpr fun _ ↦ hs)
          exact hnsig_b ((hlt_ind b₁ hb₁ (hπc₁ ▸ hlt₁.2.2.2) k₁ hk₁ e).1 hσb
            (sigSucc_of_quad hIM hb₁ hk₁ hlen₁ hW₁ hq₁))
      · have himp₂' : impCodeF.Realize Empty.elim ![hV.proj a₂, hV.proj b₂, hV.proj c₁] := by
          rwa [hπ12]
        obtain ⟨_, hπa, hπb⟩ := pair2CodeF_inj_of_paMinus himp₁ himp₂'
        rcases hor₁ with hq₀ | hq₁'
        · have hsat_a := (seqSatSigmaF_congr hIM (n + 1) ha₂ ha₁ hk₂ hk₁ hπa.symm
            hπk12.symm e).1.mp (sigSucc_of_quad hIM ha₂ hk₂ hlen₂ hW₂ hq₁)
          exact not_piSucc_of_quad hIM hlen₁ hW₁ hq₀
            ((hlt_ind a₁ ha₁ (hπc₁ ▸ hlt₁.2.2.1) k₁ hk₁ e).2.2.1 hsat_a)
        · have hnsat_b : ¬ (seqSatPiF L I β (n + 1)).Realize Empty.elim ![b₁, k₁, e] :=
            mt (seqSatPiF_congr hIM (n + 1) hb₁ hb₂ hk₁ hk₂ hπb hπk12 e).mp
              (not_piSucc_of_quad hIM hlen₂ hW₂ hq₂)
          exact hnsat_b ((hlt_ind b₁ hb₁ (hπc₁ ▸ hlt₁.2.2.2) k₁ hk₁ e).2.2.1
            (sigSucc_of_quad hIM hb₁ hk₁ hlen₁ hW₁ hq₁'))
      · have himp₁' : impCodeF.Realize Empty.elim ![hV.proj a₁, hV.proj b₁, hV.proj c₂] := by
          rwa [← hπ12]
        exact impCode_ne_allCode_of_paMinus himp₁' hall
  have hD : ∀ k ∈ I.domSet M, ∀ e : M,
      (sigmaDepthLeF I β (n + 1)).Realize Empty.elim ![y] →
      (piDepthLeF I β (n + 1)).Realize Empty.elim ![y] →
      ((seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![y, k, e] ↔
        (seqSatPiF L I β (n + 1)).Realize Empty.elim ![y, k, e]) := by
    intro k hk e hσy hπy
    refine ⟨hC k hk e, fun hpi ↦ ?_⟩
    by_cases himp : ∃ a b : M, a ∈ I.domSet M ∧ b ∈ I.domSet M ∧
        impCodeF.Realize Empty.elim ![hV.proj a, hV.proj b, hV.proj y]
    · obtain ⟨a, b, ha, hb, himp_ab⟩ := himp
      have hlt := impCodeF_lt_of_paMinus himp_ab
      have hds := (depth_imp_of_mem_seqCutDepth hI hSeq hy_depth ha hb himp_ab (n + 1)).1 hσy
      have hdp := (depth_imp_of_mem_seqCutDepth hI hSeq hy_depth ha hb himp_ab (n + 1)).2 hπy
      have hD_a := (hlt_ind a ha hlt.2.2.1 k hk e).2.2.2 hdp.1 hds.1
      have hD_b := (hlt_ind b hb hlt.2.2.2 k hk e).2.2.2 hds.2 hdp.2
      obtain ⟨p1, hp1, hπ1⟩ := hIM.surjOn_dom (1 : Q)
      obtain ⟨p0, hp0, hπ0⟩ := hIM.surjOn_dom (0 : Q)
      by_cases hsa : (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![a, k, e]
      · by_cases hsb : (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![b, k, e]
        · obtain ⟨_, _, len₁, w₁, hlen₁, hW₁, hqb⟩ :=
            (realize_seqSatSigmaF_succ_iff hIM n b k e).mp hsb
          obtain ⟨len, w, q, hlen_cut, hW, hquad, hin⟩ := isSeqWitnessTable_extend hI hSeq
            hlen₁ hW₁ hy_dom hk hp1 fun len w hsub ↦ Or.inl
              ((realize_seqPosClauseF_iff hIM n _ _ hy_dom hp1).mpr ⟨hπ1, Or.inr (Or.inr
                ⟨a, b, ha, hb, himp_ab, Or.inr (hasQuadPolF_mono hIM hsub hqb)⟩)⟩)
          exact mk_seqSatSigmaF_succ hIM hy_dom hk hp1 hlen_cut hW hπ1 hquad hin
        · exfalso
          obtain ⟨_, _, len₁, w₁, hlen₁, hW₁, hqa⟩ :=
            (realize_seqSatSigmaF_succ_iff hIM n a k e).mp hsa
          obtain ⟨len₂, w₂, hlen₂, hW₂, hqb⟩ :=
            exists_negWitness_table hI n hb hk (fun h ↦ hsb (hD_b.mpr h))
          obtain ⟨len, w, q, hlen_cut, hW, hquad, hin⟩ := isSeqWitnessTable_concat_extend hI hSeq
            hlen₁ hlen₂ hW₁ hW₂ hy_dom hk hp0 fun len w hsub₁ hsub₂ ↦ Or.inr
              ((realize_seqNegClauseF_iff hIM n _ _ hy_dom hk hp0).mpr ⟨hπ0, Or.inr (Or.inr (Or.inl
                ⟨a, b, ha, hb, himp_ab, hasQuadPolF_mono hIM hsub₁ hqa,
                  hasQuadPolF_mono hIM hsub₂ hqb⟩))⟩)
          exact not_seqSatPiF_succ_of_neg hIM hy_dom hk hp0 hlen_cut hW hπ0 hquad hin hpi
      · obtain ⟨len₁, w₁, hlen₁, hW₁, hqa⟩ :=
          exists_negWitness_table hI n ha hk (fun h ↦ hsa (hD_a.mpr h))
        obtain ⟨len, w, q, hlen_cut, hW, hquad, hin⟩ := isSeqWitnessTable_extend hI hSeq
          hlen₁ hW₁ hy_dom hk hp1 fun len w hsub ↦ Or.inl
            ((realize_seqPosClauseF_iff hIM n _ _ hy_dom hp1).mpr ⟨hπ1, Or.inr (Or.inr
              ⟨a, b, ha, hb, himp_ab, Or.inl (hasQuadPolF_mono hIM hsub hqa)⟩)⟩)
        exact mk_seqSatSigmaF_succ hIM hy_dom hk hp1 hlen_cut hW hπ1 hquad hin
    · have hπn : (piDepthLeF I β n).Realize Empty.elim ![y] := by
        by_cases hall : ∃ a : M, a ∈ I.domSet M ∧
            allCodeF.Realize Empty.elim ![hV.proj a, hV.proj y]
        · obtain ⟨a, ha, hall_a⟩ := hall
          exact (depth_all_of_mem_seqCutDepth hI hSeq hy_depth ha hall_a n).2.1 hσy
        · have hnimp' : ¬ ∃ a b : Q, impCodeF.Realize Empty.elim ![a, b, hV.proj y] := by
            rintro ⟨a, b, hab⟩
            obtain ⟨am, ham, rfl⟩ := hIM.surjOn_dom a
            obtain ⟨bm, hbm, rfl⟩ := hIM.surjOn_dom b
            exact himp ⟨am, bm, ham, hbm, hab⟩
          have hnall' : ¬ ∃ a : Q, allCodeF.Realize Empty.elim ![a, hV.proj y] := by
            rintro ⟨a, ha⟩; obtain ⟨am, ham, rfl⟩ := hIM.surjOn_dom a
            exact hall ⟨am, ham, ha⟩
          exact (depth_other_zero_of_mem_seqCutDepth hI hSeq hy_depth hnimp' hnall' n).2
      have hpin : (seqSatPiF L I β n).Realize Empty.elim ![y, k, e] := by
        by_contra hnpi; exact negLeaf_pi hI hSeq hy_dom hk hπn hnpi hpi
      exact posLeaf_pi hI hSeq hy_dom hk hπn hpin
  exact fun k hk e ↦ ⟨hA k hk e, hB k hk e, hC k hk e, hD k hk e⟩

private lemma satLevelProp_models_props (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {n : ℕ}
    (hCut_n : I.IsDefinableCut T (seqCutSat L I β hI hSeq n)) (M : Type w) [Nonempty M]
    [L.Structure M] [M ⊨ T] (hCl_n : SeqCutModelClauses L I β hI hSeq n M) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → hV.proj x = hV.proj y →
      ((satInductiveF L I β n (seqCutSat L I β hI hSeq n)).Realize Empty.elim ![x] ↔
       (satInductiveF L I β n (seqCutSat L I β hI hSeq n)).Realize Empty.elim ![y])) ∧
    (∃ x ∈ I.domSet M, hV.proj x = (0 : I.InterpretedQuotient M hV.equivalence) ∧
      (satInductiveF L I β n (seqCutSat L I β hI hSeq n)).Realize Empty.elim ![x]) ∧
    (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M →
      (satInductiveF L I β n (seqCutSat L I β hI hSeq n)).Realize Empty.elim ![x] →
      hV.proj y = hV.proj x + 1 →
      (satInductiveF L I β n (seqCutSat L I β hI hSeq n)).Realize Empty.elim ![y]) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
  have _ := canonicallyOrderedAddOfPaMinus Q; have _ := succAddOrderOfPaMinus Q
  have hIM := hV.interprets_quotient
  have hext_prev := (I.realize_extensionalitySentence_iff M _).mp (hCut_n.1.realize_sentence M)
  refine ⟨fun x y hx hy hπ ↦ ?_, ?_, fun x y hx hy hcx hπy ↦ ?_⟩
  · rw [realize_satInductiveF_iff L hI hSeq n hx, realize_satInductiveF_iff L hI hSeq n hy]
    simp only [SatLevelProp, hext_prev x y hx hy ((hIM.eqFormula_iff hx hy).mpr hπ), hπ]
  · obtain ⟨z0, hz0, hπz0, hz0_cut⟩ := hCut_n.evalNumeral_mem hI M 0
    have hπz0' : hV.proj z0 = (0 : Q) := by simpa [evalNumeral_zero] using hπz0
    refine ⟨z0, hz0, hπz0', (realize_satInductiveF_iff L hI hSeq n hz0).mpr ⟨hz0_cut, ?_⟩⟩
    intro z hz hle k hk e
    have hzeq : hV.proj z = 0 := le_antisymm (hπz0' ▸ hle) zero_le
    have hz_cut := cut_downward hI hCut_n hz0_cut hz hle
    exact satLevelProp_step L hI hSeq hCut_n hCl_n hz_cut
      (fun u _ hlt ↦ absurd (hzeq ▸ hlt) not_lt_zero) k hk e
  · rw [realize_satInductiveF_iff L hI hSeq n hx] at hcx
    rw [realize_satInductiveF_iff L hI hSeq n hy]
    have hy_cut : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![y] :=
      ((I.realize_cutClosedSuccSentence_iff hIM _).mp (hCut_n.2.2.2.1.realize_sentence M))
        x y hx hy hcx.1 (by simpa [funMap_add, funMap_one] using hπy)
    refine ⟨hy_cut, fun z hz hle k hk e ↦ ?_⟩
    rcases le_or_gt (hV.proj z) (hV.proj x) with hzx | hzx
    · exact hcx.2 z hz hzx k hk e
    · have hzx' : hV.proj x + 1 ≤ hV.proj z := Order.add_one_le_iff.mpr hzx
      have hzy : hV.proj z = hV.proj y := hπy.symm ▸ le_antisymm (hπy ▸ hle) hzx'
      have hz_cut := cut_downward hI hCut_n hy_cut hz hzy.le
      exact satLevelProp_step L hI hSeq hCut_n hCl_n hz_cut (fun u hu hlt ↦
        hcx.2 u hu (Order.lt_add_one_iff.mp (hπy ▸ hzy ▸ hlt))) k hk e

private lemma seqCutSat_clauses_succ_model (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {n : ℕ}
    (hCut_n : I.IsDefinableCut T (seqCutSat L I β hI hSeq n))
    (hCut : I.IsDefinableCut T (seqCutSat L I β hI hSeq (n + 1))) {M : Type w} [Nonempty M]
    [L.Structure M] [M ⊨ T] (hCl_n : SeqCutModelClauses L I β hI hSeq n M) :
    SeqCutModelClauses L I β hI hSeq (n + 1) M := by
  have hLvl : ∀ {c : M}, (seqCutSat L I β hI hSeq (n + 1)).Realize Empty.elim ![c] →
      SatLevelProp L I β hI hSeq n M c := by
    intro c hc_cut
    have hc : c ∈ I.domSet M :=
      (I.realize_cutSubsetDomSentence_iff M _).mp (hCut.2.1.realize_sentence M) c hc_cut
    have hm := satLevelProp_models_props L hI hSeq hCut_n M hCl_n
    exact (realize_satInductiveF_iff L hI hSeq n hc).mp
      (realize_of_solovayCutF hI hm.1 hm.2.1 hm.2.2 hc_cut)
  have hSub : ∀ {c : M}, (seqCutSat L I β hI hSeq (n + 1)).Realize Empty.elim ![c] →
      (seqCutQF L I β hI hSeq).Realize Empty.elim ![c] := fun hc ↦ hCl_n.1 (hLvl hc).1
  refine ⟨hSub, fun {c k} e hc_cut hk ↦ ?_⟩
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  have hc : c ∈ I.domSet M := cut_mem_dom hCut hc_cut
  have hc_lvl := hLvl hc_cut
  have hc_depth := seqCutDepth_of_mem_seqCutQF hI hSeq (hSub hc_cut)
  have _ := isStrictOrderedRingOfPaMinus Q
  have hStep_c := hc_lvl.2 c hc le_rfl k hk e
  have hCl_c := hCl_n.2 e hc_lvl.1 hk
  have hother : ¬ (∃ a b, impCodeF.Realize Empty.elim ![a, b, hV.proj c]) →
      ¬ (∃ a, allCodeF.Realize Empty.elim ![a, hV.proj c]) →
      ((seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![c, k, e] ↔
        (seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e]) ∧
      ((seqSatPiF L I β (n + 1)).Realize Empty.elim ![c, k, e] ↔
        (seqSatPiF L I β n).Realize Empty.elim ![c, k, e]) := by
    intro hnimp hnall
    have hd0 := depth_other_zero_of_mem_seqCutDepth hI hSeq hc_depth hnimp hnall n
    have hd1 := depth_other_zero_of_mem_seqCutDepth hI hSeq hc_depth hnimp hnall (n + 1)
    have hD := hStep_c.2.2.2 hd1.1 hd1.2
    have hsig : (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![c, k, e] ↔
        (seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] :=
      ⟨hStep_c.1 hd0.1, fun hs ↦ posLeaf_sigma hI hSeq hc hk hd0.1 hs⟩
    have hpi : (seqSatPiF L I β (n + 1)).Realize Empty.elim ![c, k, e] ↔
        (seqSatPiF L I β n).Realize Empty.elim ![c, k, e] :=
      ⟨fun hp ↦ by by_contra hnp; exact negLeaf_pi hI hSeq hc hk hd0.2 hnp hp,
        fun hp ↦ hD.mp (hsig.mpr ((hCl_c.1 hd0).mpr hp))⟩
    exact ⟨hsig, hpi⟩
  refine ⟨fun ⟨hσ, hπ⟩ ↦ hStep_c.2.2.2 hσ hπ, fun hf ↦ ?_, fun t₁ t₂ _ _ heq ↦ ?_,
      fun R argsm ts _ hrel hlist ↦ ?_, fun a b ha hb himp ↦ ?_, fun a ha hall ↦ ?_⟩
  · have ⟨hs, hp⟩ := hother
      (fun ⟨a, b, hab⟩ ↦ falsumCode_ne_impCode_of_paMinus hf hab)
      (fun ⟨a, ha⟩ ↦ falsumCode_ne_allCode_of_paMinus hf ha)
    exact ⟨mt hs.mp (hCl_c.2.1 hf).1, mt hp.mp (hCl_c.2.1 hf).2⟩
  · have ⟨hs, hp⟩ := hother
      (fun ⟨a, b, hab⟩ ↦ equalCode_ne_impCode_of_paMinus heq hab)
      (fun ⟨a, ha⟩ ↦ equalCode_ne_allCode_of_paMinus heq ha)
    have hce := hCl_c.2.2.1 t₁ t₂ ‹_› ‹_› heq
    exact ⟨hs.trans hce.1, hp.trans hce.2⟩
  · have ⟨hs, hp⟩ := hother
      (fun ⟨a, b, hab⟩ ↦ relCode_ne_impCode_of_paMinus hrel hab)
      (fun ⟨a, ha⟩ ↦ relCode_ne_allCode_of_paMinus hrel ha)
    have hce := hCl_c.2.2.2.1 R ts ‹_› hrel hlist
    exact ⟨hs.trans hce.1, hp.trans hce.2⟩
  · have hlt := impCodeF_lt_of_paMinus himp
    have ha_cut := cut_downward hI hCut hc_cut ha hlt.2.2.1.le
    have hb_cut := cut_downward hI hCut hc_cut hb hlt.2.2.2.le
    have hdimp := depth_imp_of_mem_seqCutDepth hI hSeq hc_depth ha hb himp (n + 1)
    obtain ⟨p1, hp1, hπ1⟩ := hIM.surjOn_dom (1 : Q)
    obtain ⟨p0, hp0, hπ0⟩ := hIM.surjOn_dom (0 : Q)
    refine ⟨ha_cut, hb_cut, fun hσ ↦ ⟨(hdimp.1 hσ).1, (hdimp.1 hσ).2, ⟨?_, ?_⟩⟩,
        fun hπ ↦ ⟨(hdimp.2 hπ).1, (hdimp.2 hπ).2, ⟨?_, ?_⟩⟩⟩
    · intro hsat hpa
      obtain ⟨len, w, c', k', p, hlen_cut, hW, hc', hk', hp, hπc, hπk, hpos⟩ :=
        unpackPosWitness hI n hsat
      rw [realize_seqPosClauseF_iff hIM n _ _ hc' hp] at hpos
      have hc'_cut := cut_downward hI hCut_n hc_lvl.1 hc' hπc.le
      have hCl_c' := hCl_n.2 e hc'_cut hk'
      rcases hpos.2 with ⟨hσ', hsat'⟩ | ⟨hπ', hpi'⟩ | ⟨a', b', ha', hb', himp', hor'⟩
      · obtain ⟨hπa, hσb, himp_iff⟩ := (hCl_c'.2.2.2.2.1 a b ha hb (hπc ▸ himp)).2.2.1 hσ'
        have hpa' := (seqSatPiF_congr hIM (n + 1) ha ha hk hk' rfl hπk.symm e).mp hpa
        have hpa_n : (seqSatPiF L I β n).Realize Empty.elim ![a, k', e] := by
          by_contra hnp; exact negLeaf_pi hI hSeq ha hk' hπa hnp hpa'
        have hsb_n := (seqSatSigmaF_congr hIM n hb hb hk' hk rfl hπk e).1.mp
          (himp_iff.mp hsat' hpa_n)
        exact posLeaf_sigma hI hSeq hb hk hσb hsb_n
      · obtain ⟨hσa, hπb, himp_iff⟩ := (hCl_c'.2.2.2.2.1 a b ha hb (hπc ▸ himp)).2.2.2 hπ'
        have hpa' := (seqSatPiF_congr hIM (n + 1) ha ha hk hk' rfl hπk.symm e).mp hpa
        have hsa_n : (seqSatSigmaF L I β n).Realize Empty.elim ![a, k', e] := by
          by_contra hns; exact negLeaf_sigma hI hSeq ha hk' hσa hns hpa'
        have hpb_n := (seqSatPiF_congr hIM n hb hb hk' hk rfl hπk e).mp
          (himp_iff.mp hpi' hsa_n)
        exact posLeaf_pi hI hSeq hb hk hπb hpb_n
      · obtain ⟨_, hπa, hπb⟩ := pair2CodeF_inj_of_paMinus himp' (hπc ▸ himp)
        rcases hor' with hq₀ | hq₁
        · exact absurd ((seqSatPiF_congr hIM (n + 1) ha ha' hk hk' hπa.symm hπk.symm e).mp hpa)
            (not_piSucc_of_quad hIM hlen_cut hW hq₀)
        · exact (seqSatSigmaF_congr hIM (n + 1) hb' hb hk' hk hπb hπk e).1.mp
            (sigSucc_of_quad hIM hb' hk' hlen_cut hW hq₁)
    · intro himp_sat
      by_cases hpa : (seqSatPiF L I β (n + 1)).Realize Empty.elim ![a, k, e]
      · obtain ⟨_, _, len₁, w₁, hlen₁, hW₁, hqb⟩ :=
          (realize_seqSatSigmaF_succ_iff hIM n b k e).mp (himp_sat hpa)
        obtain ⟨len, w, q, hlen_cut, hW, hquad, hin⟩ := isSeqWitnessTable_extend hI hSeq
          hlen₁ hW₁ hc hk hp1 fun len w hsub ↦ Or.inl
            ((realize_seqPosClauseF_iff hIM n _ _ hc hp1).mpr ⟨hπ1, Or.inr (Or.inr
              ⟨a, b, ha, hb, himp, Or.inr (hasQuadPolF_mono hIM hsub hqb)⟩)⟩)
        exact mk_seqSatSigmaF_succ hIM hc hk hp1 hlen_cut hW hπ1 hquad hin
      · obtain ⟨len₁, w₁, hlen₁, hW₁, hqa⟩ := exists_negWitness_table hI n ha hk hpa
        obtain ⟨len, w, q, hlen_cut, hW, hquad, hin⟩ := isSeqWitnessTable_extend hI hSeq
          hlen₁ hW₁ hc hk hp1 fun len w hsub ↦ Or.inl
            ((realize_seqPosClauseF_iff hIM n _ _ hc hp1).mpr ⟨hπ1, Or.inr (Or.inr
              ⟨a, b, ha, hb, himp, Or.inl (hasQuadPolF_mono hIM hsub hqa)⟩)⟩)
        exact mk_seqSatSigmaF_succ hIM hc hk hp1 hlen_cut hW hπ1 hquad hin
    · intro hpi hsa
      by_contra hnpb
      obtain ⟨_, _, len₁, w₁, hlen₁, hW₁, hqa⟩ :=
        (realize_seqSatSigmaF_succ_iff hIM n a k e).mp hsa
      obtain ⟨len₂, w₂, hlen₂, hW₂, hqb⟩ := exists_negWitness_table hI n hb hk hnpb
      obtain ⟨len, w, q, hlen_cut, hW, hquad, hin⟩ := isSeqWitnessTable_concat_extend hI hSeq
        hlen₁ hlen₂ hW₁ hW₂ hc hk hp0 fun len w hsub₁ hsub₂ ↦ Or.inr
          ((realize_seqNegClauseF_iff hIM n _ _ hc hk hp0).mpr ⟨hπ0, Or.inr (Or.inr (Or.inl
            ⟨a, b, ha, hb, himp, hasQuadPolF_mono hIM hsub₁ hqa,
              hasQuadPolF_mono hIM hsub₂ hqb⟩))⟩)
      exact not_seqSatPiF_succ_of_neg hIM hc hk hp0 hlen_cut hW hπ0 hquad hin hpi
    · intro himp_sat
      by_contra hnc
      obtain ⟨len, w, c', k', p, hlen_cut, hW, hc', hk', hp, hπc, hπk, hneg⟩ :=
        unpackNegWitness hI n hc hk hnc
      rw [realize_seqNegClauseF_iff hIM n _ _ hc' hk' hp] at hneg
      have hc'_cut := cut_downward hI hCut_n hc_lvl.1 hc' hπc.le
      have hCl_c' := hCl_n.2 e hc'_cut hk'
      rcases hneg.2 with ⟨hπ', hnpi'⟩ | ⟨hσ', hnsig'⟩ |
          ⟨a', b', ha', hb', himp', hq₁, hq₂⟩ | ⟨c₀, _, _, _, _, _, _, hall, _, _⟩
      · obtain ⟨hσa, hπb, himp_iff⟩ := (hCl_c'.2.2.2.2.1 a b ha hb (hπc ▸ himp)).2.2.2 hπ'
        refine hnpi' (himp_iff.mpr fun hsa_n ↦ ?_)
        have hsa := (seqSatSigmaF_congr hIM (n + 1) ha ha hk' hk rfl hπk e).1.mp
          (posLeaf_sigma hI hSeq ha hk' hσa hsa_n)
        have hpb := (seqSatPiF_congr hIM (n + 1) hb hb hk hk' rfl hπk.symm e).mp (himp_sat hsa)
        by_contra hnpb; exact negLeaf_pi hI hSeq hb hk' hπb hnpb hpb
      · obtain ⟨hπa, hσb, himp_iff⟩ := (hCl_c'.2.2.2.2.1 a b ha hb (hπc ▸ himp)).2.2.1 hσ'
        refine hnsig' (himp_iff.mpr fun hpa_n ↦ ?_)
        have hsa := (seqSatSigmaF_congr hIM (n + 1) ha ha hk' hk rfl hπk e).1.mp
          (posLeaf_pi hI hSeq ha hk' hπa hpa_n)
        have hpb := (seqSatPiF_congr hIM (n + 1) hb hb hk hk' rfl hπk.symm e).mp (himp_sat hsa)
        by_contra hnsb; exact negLeaf_sigma hI hSeq hb hk' hσb hnsb hpb
      · obtain ⟨_, hπa, hπb⟩ := pair2CodeF_inj_of_paMinus himp' (hπc ▸ himp)
        have hsa := (seqSatSigmaF_congr hIM (n + 1) ha' ha hk' hk hπa hπk e).1.mp
          (sigSucc_of_quad hIM ha' hk' hlen_cut hW hq₁)
        exact not_piSucc_of_quad hIM hlen_cut hW hq₂
          ((seqSatPiF_congr hIM (n + 1) hb hb' hk hk' hπb.symm hπk.symm e).mp (himp_sat hsa))
      · exact impCode_ne_allCode_of_paMinus (hπc ▸ himp) hall
  · have hlt := (allCodeF_lt_of_paMinus hall).2
    have ha_cut := cut_downward hI hCut hc_cut ha hlt.le
    have hdall := depth_all_of_mem_seqCutDepth hI hSeq hc_depth ha hall (n + 1)
    have hdall_n := depth_all_of_mem_seqCutDepth hI hSeq hc_depth ha hall n
    obtain ⟨p0, hp0, hπ0⟩ := hIM.surjOn_dom (0 : Q)
    refine ⟨ha_cut, fun hπ ↦ ⟨(hdall.1 hπ).1, ⟨?_, ?_⟩⟩, fun hσ ↦ hStep_c.2.2.2 hσ <| by
        have _ := isStrictOrderedRingOfPaMinus Q
        exact piDepthLeF_mono_succ hIM n (hdall_n.2.1 hσ)⟩
    · intro hpi x e' hext s hs hs_eq
      by_contra hna
      obtain ⟨len₁, w₁, hlen₁, hW₁, hqa⟩ := exists_negWitness_table hI n ha hs hna
      have hsucc : succF.Realize Empty.elim ![hV.proj k, hV.proj s] := by
        simpa [realize_succF_iff] using hs_eq
      obtain ⟨len, w, q, hlen_cut, hW, hquad, hin⟩ := isSeqWitnessTable_extend hI hSeq
        hlen₁ hW₁ hc hk hp0 fun len w hsub ↦ Or.inr
          ((realize_seqNegClauseF_iff hIM n _ _ hc hk hp0).mpr ⟨hπ0, Or.inr (Or.inr (Or.inr
            ⟨a, s, x, e', ha, hs, hsucc, hall, hext, hasQuadPolF_mono hIM hsub hqa⟩))⟩)
      exact not_seqSatPiF_succ_of_neg hIM hc hk hp0 hlen_cut hW hπ0 hquad hin hpi
    · intro hall_sat
      by_contra hnc
      obtain ⟨len, w, c', k', p, hlen_cut, hW, hc', hk', hp, hπc, hπk, hneg⟩ :=
        unpackNegWitness hI n hc hk hnc
      rw [realize_seqNegClauseF_iff hIM n _ _ hc' hk' hp] at hneg
      have hc'_cut := cut_downward hI hCut_n hc_lvl.1 hc' hπc.le
      have hCl_c' := hCl_n.2 e hc'_cut hk'
      have hall_body : ∀ {hπ' : (piDepthLeF I β n).Realize Empty.elim ![c']},
          (seqSatPiF L I β n).Realize Empty.elim ![c', k', e] := by
        intro hπ'
        obtain ⟨hπa, hall_iff⟩ := (hCl_c'.2.2.2.2.2 a ha (hπc ▸ hall)).2.1 hπ'
        refine hall_iff.mpr fun x e' hext' s hs hs_eq ↦ ?_
        have hext := (isEnvExtendF_congr hIM hk' hk hπk e x e').mp hext'
        have hs_eq' : hV.proj s = hV.proj k + 1 := hs_eq.trans (congrArg (· + 1) hπk)
        have hpa := hall_sat x e' hext s hs hs_eq'
        by_contra hnp_a; exact negLeaf_pi hI hSeq ha hs hπa hnp_a hpa
      rcases hneg.2 with ⟨hπ', hnpi'⟩ | ⟨hσ', hnsig'⟩ |
          ⟨a', b', ha', hb', himp', _, _⟩ | ⟨c₀, s, x, e'', hc₀, hs, hsucc, hall₀, hext, hq₀⟩
      · exact hnpi' (hall_body (hπ' := hπ'))
      · have hσc_n := (sigmaDepthLeF_congr hIM n hc' hc hπc).mp hσ'
        have hπc_n := hdall_n.2.2 hσc_n
        have hπ' := (piDepthLeF_congr hIM n hc hc' hπc.symm).mp hπc_n
        exact hnsig' (((hCl_c'.1 ⟨hσ', hπ'⟩).mpr (hall_body (hπ' := hπ'))))
      · exact impCode_ne_allCode_of_paMinus himp' (hπc ▸ hall)
      · have hπc₀ := allCodeF_inj_of_paMinus hall₀ (hπc ▸ hall)
        have hext' := (isEnvExtendF_congr hIM hk' hk hπk e x e'').mp hext
        have hs_eq : hV.proj s = hV.proj k + 1 := by
          rw [realize_succF_iff] at hsucc; exact hsucc.trans (congrArg (· + 1) hπk)
        have hpa := hall_sat x e'' hext' s hs hs_eq
        exact not_piSucc_of_quad hIM hlen_cut hW hq₀
          ((seqSatPiF_congr hIM (n + 1) ha hc₀ hs hs hπc₀.symm rfl e'').mp hpa)

private lemma seqCutSat_clauses_zero (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (M : Type w) [Nonempty M] [L.Structure M]
    [M ⊨ T] : SeqCutModelClauses L I β hI hSeq 0 M := by
  refine ⟨fun hc ↦ hc, fun {c k} e hc_cut hk ↦ ?_⟩
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have h0s := realize_seqSatSigmaF_zero_iff (L := L) (I := I) (β := β) c k e
  have h0p := realize_seqSatPiF_zero_iff (L := L) (I := I) (β := β) c k e
  have hc_depth := seqCutDepth_of_mem_seqCutQF hI hSeq hc_cut
  have hce : (seqSatSigmaF L I β 0).Realize Empty.elim ![c, k, e] ↔
      (qfSatF L I β).Realize Empty.elim ![c, e] := by rw [h0s]; exact and_iff_left hk
  refine ⟨fun _ ↦ h0s.trans h0p.symm, fun hf ↦ ?_, fun t₁ t₂ ht₁ ht₂ heq ↦ ?_,
      fun R _ ts hts hrel hlist ↦ ?_, fun a b ha hb himp ↦ ?_, fun a ha hall ↦ ?_⟩
  · have hnf := qfSatF_falsum_of_mem_seqCutQF hI hSeq (env := e) hc_cut hf
    exact ⟨mt h0s.mp (fun h ↦ hnf h.1), mt h0p.mp (fun h ↦ hnf h.1)⟩
  · have _ := qfSatF_equal_of_mem_seqCutQF hI hSeq (env := e) hc_cut ht₁ ht₂ heq
    exact ⟨hce, (h0p.trans h0s.symm).trans hce⟩
  · exact ⟨hce, (h0p.trans h0s.symm).trans hce⟩
  · have hqi := qfSatF_imp_of_mem_seqCutQF hI hSeq (env := e) hc_cut ha hb himp
    have hdimp := depth_imp_of_mem_seqCutDepth hI hSeq hc_depth ha hb himp 0
    refine ⟨hqi.1, hqi.2.1, fun hσ ↦ ⟨(hdimp.1 hσ).1, (hdimp.1 hσ).2, ?_⟩,
        fun hπ ↦ ⟨(hdimp.2 hπ).1, (hdimp.2 hπ).2, ?_⟩⟩
    · rw [h0s, realize_seqSatPiF_zero_iff, realize_seqSatSigmaF_zero_iff]
      exact ⟨fun ⟨hc_qf, _⟩ ⟨ha_qf, _⟩ ↦ ⟨hqi.2.2.mp hc_qf ha_qf, hk⟩,
        fun himp_qf ↦ ⟨hqi.2.2.mpr fun ha_qf ↦ (himp_qf ⟨ha_qf, hk⟩).1, hk⟩⟩
    · rw [h0p, realize_seqSatSigmaF_zero_iff, realize_seqSatPiF_zero_iff]
      exact ⟨fun ⟨hc_qf, _⟩ ⟨ha_qf, _⟩ ↦ ⟨hqi.2.2.mp hc_qf ha_qf, hk⟩,
        fun himp_qf ↦ ⟨hqi.2.2.mpr fun ha_qf ↦ (himp_qf ⟨ha_qf, hk⟩).1, hk⟩⟩
  · have hlt := (allCodeF_lt_of_paMinus hall).2
    have ha_cut := cut_downward hI (isDefinableCut_seqCutQF L I β hI hSeq) hc_cut ha hlt.le
    exact ⟨ha_cut, fun hπ ↦ absurd ((depth_all_of_mem_seqCutDepth hI hSeq hc_depth ha hall 0).1
      hπ).2 (by decide), fun _ ↦ h0s.trans h0p.symm⟩

private lemma seqCutSat_cut_spec (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    ∀ n : ℕ, I.IsDefinableCut T (seqCutSat L I β hI hSeq n) ∧
      ∀ (M : Type) [Nonempty M] [L.Structure M] [M ⊨ T], SeqCutModelClauses L I β hI hSeq n M
  | 0 => ⟨isDefinableCut_seqCutQF L I β hI hSeq,
      fun M _ _ _ ↦ seqCutSat_clauses_zero L I β hI hSeq M⟩
  | n + 1 => by
    have ih := seqCutSat_cut_spec L I β hI hSeq n
    have hCut : I.IsDefinableCut T (seqCutSat L I β hI hSeq (n + 1)) :=
      isDefinableCut_solovayCutF hI
        (fun M _ _ _ ↦ satLevelProp_models_props L hI hSeq ih.1 M (ih.2 M))
    exact ⟨hCut, fun M _ _ _ ↦ seqCutSat_clauses_succ_model L I β hI hSeq ih.1 hCut (ih.2 M)⟩

private lemma seqCutSat_model_clauses_spec (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) (M : Type w) [Nonempty M]
    [L.Structure M] [M ⊨ T] : SeqCutModelClauses L I β hI hSeq n M := by
  induction n with
  | zero => exact seqCutSat_clauses_zero L I β hI hSeq M
  | succ n ih =>
    exact seqCutSat_clauses_succ_model L I β hI hSeq
      (seqCutSat_cut_spec L I β hI hSeq n).1
      (seqCutSat_cut_spec L I β hI hSeq (n + 1)).1 ih

/-- `seqCutSat L I β hI hSeq n` is a $T$-provable definable cut of `I` for every `n : ℕ`. -/
@[simp]
theorem isDefinableCut_seqCutSat (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) :
    I.IsDefinableCut T (seqCutSat L I β hI hSeq n) :=
  (seqCutSat_cut_spec L I β hI hSeq n).1

private lemma seqCutSat_forall_imp {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {hI : T.InterpretsVia paMinusTheory I}
    {hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β} (n : ℕ) (ψ : L.BoundedFormula Empty 1)
    (h : ∀ (M : Type) [Nonempty M] [L.Structure M] [M ⊨ T] (c : M),
      (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c] → ψ.Realize Empty.elim ![c]) :
    T ⊨ᵇ ∀' (seqCutSat L I β hI hSeq n ⟹ ψ) := by
  rw [Theory.models_sentence_iff]; intro M
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp]
  intro c hc; have h1 : Fin.snoc (α := fun _ ↦ M) default c = ![c] := by ext i; fin_cases i; rfl
  rw [h1] at hc ⊢; exact h (↑M) c hc

/-- `seqCutSat L I β hI hSeq n` refines `seqCutQF` over `T`. -/
theorem seqCutSat_imp_seqCutQF (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) :
    T ⊨ᵇ ∀' (seqCutSat L I β hI hSeq n ⟹ seqCutQF L I β hI hSeq) :=
  seqCutSat_forall_imp n _ fun M _ _ _ _ hc ↦ ((seqCutSat_cut_spec L I β hI hSeq n).2 M).1 hc

/-- `seqCutSat L I β hI hSeq n` refines `seqCutDepth` over `T`. -/
theorem seqCutSat_imp_seqCutDepth (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) :
    T ⊨ᵇ ∀' (seqCutSat L I β hI hSeq n ⟹ seqCutDepth I β hI hSeq) :=
  seqCutSat_forall_imp n _ fun M _ _ _ _ hc ↦
    seqCutDepth_of_mem_seqCutQF hI hSeq (((seqCutSat_cut_spec L I β hI hSeq n).2 M).1 hc)

/-- `seqCutSat L I β hI hSeq n` refines `seqCutTerm` over `T`. -/
theorem seqCutSat_imp_seqCutTerm (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) :
    T ⊨ᵇ ∀' (seqCutSat L I β hI hSeq n ⟹ seqCutTerm L I β hI hSeq) :=
  seqCutSat_forall_imp n _ fun M _ _ _ _ hc ↦
    mem_of_forall_imp (seqCutQF_imp_seqCutTerm L I β hI hSeq)
      (((seqCutSat_cut_spec L I β hI hSeq n).2 M).1 hc)

/-- Any domain element `cm ∈ I.domSet M` projecting to a standard numeral belongs to
`seqCutSat L I β hI hSeq n`. -/
theorem seqCutSat_realize_of_proj_eq {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] (c : ℕ) {cm : M} (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure c) :
    (seqCutSat L I β hI hSeq n).Realize Empty.elim ![cm] := by
  let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
  have hCut := isDefinableCut_seqCutSat L I β hI hSeq n
  obtain ⟨cm', hcm', hπcm', hcm'_cut⟩ := hCut.evalNumeral_mem hI M c
  have hextM := (I.realize_extensionalitySentence_iff M _).mp (hCut.1.realize_sentence M)
  exact (hextM cm' cm hcm' hcm ((hV.interprets_quotient.eqFormula_iff hcm' hcm).mpr
    (hπcm'.trans hπc.symm))).mp hcm'_cut

/-- Downward closure of `seqCutSat L I β hI hSeq n` under `<`. -/
theorem seqCutSat_downward_of_lt {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c a : M} (hc_cut : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c])
    (ha : a ∈ I.domSet M)
    (hlt : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      hV.proj a < hV.proj c) :
    (seqCutSat L I β hI hSeq n).Realize Empty.elim ![a] := by
  let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
  have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
  let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
  exact cut_downward hI (isDefinableCut_seqCutSat L I β hI hSeq n) hc_cut ha hlt.le

/-- **Partial satisfaction agreement**: on $\Sigma_n^* \cap \Pi_n^*$ codes in `seqCutSat`,
`seqSatSigmaF n` and `seqSatPiF n` are equivalent. -/
theorem seqSatSigmaF_iff_seqSatPiF_of_mem_seqCutSat {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c k e : M} (hc : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c])
    (hk : k ∈ I.domSet M) (hσ : (sigmaDepthLeF I β n).Realize Empty.elim ![c])
    (hπ : (piDepthLeF I β n).Realize Empty.elim ![c]) :
    (seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ↔
      (seqSatPiF L I β n).Realize Empty.elim ![c, k, e] :=
  ((seqCutSat_model_clauses_spec L I β hI hSeq n M).2 e hc hk).1 ⟨hσ, hπ⟩

/-- **Falsum clause**: `seqSatSigmaF n` and `seqSatPiF n` reject `falsumCodeF` in `seqCutSat`. -/
theorem seqSat_falsum_of_mem_seqCutSat {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c k e : M} (hc : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c])
    (hk : k ∈ I.domSet M)
    (hf : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      falsumCodeF.Realize Empty.elim ![hV.proj c]) :
    ¬ (seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ∧
    ¬ (seqSatPiF L I β n).Realize Empty.elim ![c, k, e] :=
  ((seqCutSat_model_clauses_spec L I β hI hSeq n M).2 e hc hk).2.1 hf

/-- **Equality clause**: `seqSatSigmaF n` and `seqSatPiF n` agree with `qfSatF` on `equalCodeF`
in `seqCutSat`. -/
theorem seqSat_equal_of_mem_seqCutSat {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c k e t₁ t₂ : M} (hc : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c])
    (hk : k ∈ I.domSet M) (ht₁ : t₁ ∈ I.domSet M) (ht₂ : t₂ ∈ I.domSet M)
    (heq : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      equalCodeF.Realize Empty.elim ![hV.proj t₁, hV.proj t₂, hV.proj c]) :
    ((seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ↔
      (qfSatF L I β).Realize Empty.elim ![c, e]) ∧
    ((seqSatPiF L I β n).Realize Empty.elim ![c, k, e] ↔
      (qfSatF L I β).Realize Empty.elim ![c, e]) :=
  ((seqCutSat_model_clauses_spec L I β hI hSeq n M).2 e hc hk).2.2.1 t₁ t₂ ht₁ ht₂ heq

/-- **Relation clause**: `seqSatSigmaF n` and `seqSatPiF n` agree with `qfSatF` on `relCodeF`
in `seqCutSat`. -/
theorem seqSat_rel_of_mem_seqCutSat {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c k e : M} {r : ℕ} (R : L.Relations r) {argsm : M} (ts : Fin r → M)
    (hc : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c]) (hk : k ∈ I.domSet M)
    (hts : ∀ i : Fin r, ts i ∈ I.domSet M)
    (hrel : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      relCodeF.Realize Empty.elim
        ![evalNumeral _ r, evalNumeral _ (ComputableLanguage.encodeRel R), hV.proj argsm,
          hV.proj c])
    (hlist : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      (listCodeFormula r).Realize Empty.elim (Fin.cons (hV.proj argsm) (fun i ↦ hV.proj (ts i)))) :
    ((seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ↔
      (qfSatF L I β).Realize Empty.elim ![c, e]) ∧
    ((seqSatPiF L I β n).Realize Empty.elim ![c, k, e] ↔
      (qfSatF L I β).Realize Empty.elim ![c, e]) :=
  ((seqCutSat_model_clauses_spec L I β hI hSeq n M).2 e hc hk).2.2.2.1 R ts hts hrel hlist

/-- **Implication clause ($\Sigma_n^*$)**: subformula closure and implication clause for
`seqSatSigmaF n` on `seqCutSat`. -/
theorem seqSatSigmaF_imp_of_mem_seqCutSat {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c k e a b : M} (hc : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c])
    (hk : k ∈ I.domSet M) (ha : a ∈ I.domSet M) (hb : b ∈ I.domSet M)
    (himp : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      impCodeF.Realize Empty.elim ![hV.proj a, hV.proj b, hV.proj c])
    (hσ : (sigmaDepthLeF I β n).Realize Empty.elim ![c]) :
    (seqCutSat L I β hI hSeq n).Realize Empty.elim ![a] ∧
    (seqCutSat L I β hI hSeq n).Realize Empty.elim ![b] ∧
    (piDepthLeF I β n).Realize Empty.elim ![a] ∧
    (sigmaDepthLeF I β n).Realize Empty.elim ![b] ∧
    ((seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ↔
      ((seqSatPiF L I β n).Realize Empty.elim ![a, k, e] →
        (seqSatSigmaF L I β n).Realize Empty.elim ![b, k, e])) :=
  let h := ((seqCutSat_model_clauses_spec L I β hI hSeq n M).2 e hc hk).2.2.2.2.1 a b ha hb himp
  ⟨h.1, h.2.1, h.2.2.1 hσ⟩

/-- **Implication clause ($\Pi_n^*$)**: subformula closure and implication clause for
`seqSatPiF n` on `seqCutSat`. -/
theorem seqSatPiF_imp_of_mem_seqCutSat {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c k e a b : M} (hc : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c])
    (hk : k ∈ I.domSet M) (ha : a ∈ I.domSet M) (hb : b ∈ I.domSet M)
    (himp : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      impCodeF.Realize Empty.elim ![hV.proj a, hV.proj b, hV.proj c])
    (hπ : (piDepthLeF I β n).Realize Empty.elim ![c]) :
    (seqCutSat L I β hI hSeq n).Realize Empty.elim ![a] ∧
    (seqCutSat L I β hI hSeq n).Realize Empty.elim ![b] ∧
    (sigmaDepthLeF I β n).Realize Empty.elim ![a] ∧
    (piDepthLeF I β n).Realize Empty.elim ![b] ∧
    ((seqSatPiF L I β n).Realize Empty.elim ![c, k, e] ↔
      ((seqSatSigmaF L I β n).Realize Empty.elim ![a, k, e] →
        (seqSatPiF L I β n).Realize Empty.elim ![b, k, e])) :=
  let h := ((seqCutSat_model_clauses_spec L I β hI hSeq n M).2 e hc hk).2.2.2.2.1 a b ha hb himp
  ⟨h.1, h.2.1, h.2.2.2 hπ⟩

/-- **Universal quantifier clause ($\Pi_n^*$)**: subformula closure and universal quantifier
clause for `seqSatPiF n` on `seqCutSat`. -/
theorem seqSatPiF_all_of_mem_seqCutSat {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c k e a : M} (hc : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c])
    (hk : k ∈ I.domSet M) (ha : a ∈ I.domSet M)
    (hall : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      allCodeF.Realize Empty.elim ![hV.proj a, hV.proj c])
    (hπ : (piDepthLeF I β n).Realize Empty.elim ![c]) :
    (seqCutSat L I β hI hSeq n).Realize Empty.elim ![a] ∧
    (piDepthLeF I β n).Realize Empty.elim ![a] ∧
    ((seqSatPiF L I β n).Realize Empty.elim ![c, k, e] ↔
      ∀ x e' : M, (isEnvExtendF I β).Realize Empty.elim ![k, e, x, e'] →
        ∀ s ∈ I.domSet M,
          (let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
           have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
           let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
           hV.proj s = hV.proj k + 1) →
          (seqSatPiF L I β n).Realize Empty.elim ![a, s, e']) :=
  let h := ((seqCutSat_model_clauses_spec L I β hI hSeq n M).2 e hc hk).2.2.2.2.2 a ha hall
  ⟨h.1, h.2.1 hπ⟩

/-- **Universal quantifier clause ($\Sigma_n^*$)**: when a universal code has $\Sigma_n^*$-depth
`≤ n`, `seqSatSigmaF n` agrees with `seqSatPiF n` on `seqCutSat`. -/
theorem seqSatSigmaF_all_of_mem_seqCutSat {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (n : ℕ) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c k e a : M} (hc : (seqCutSat L I β hI hSeq n).Realize Empty.elim ![c])
    (hk : k ∈ I.domSet M) (ha : a ∈ I.domSet M)
    (hall : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      allCodeF.Realize Empty.elim ![hV.proj a, hV.proj c])
    (hσ : (sigmaDepthLeF I β n).Realize Empty.elim ![c]) :
    (seqCutSat L I β hI hSeq n).Realize Empty.elim ![a] ∧
    ((seqSatSigmaF L I β n).Realize Empty.elim ![c, k, e] ↔
      (seqSatPiF L I β n).Realize Empty.elim ![c, k, e]) :=
  let h := ((seqCutSat_model_clauses_spec L I β hI hSeq n M).2 e hc hk).2.2.2.2.2 a ha hall
  ⟨h.1, h.2.2 hσ⟩

section NontrivialWitnesses

/-- Positive and negative `[Nontrivial]` witnesses for `seqCutSat` and `seqSatSigmaF` /
`seqSatPiF` on `ℕ` over `peanoTheory`: for `n = 1`, `seqCutSat` contains the codes of `0 = 0` and
`0 = 1`, with `seqSatSigmaF` accepting `0 = 0` and `seqSatPiF` rejecting `0 = 1`. -/
theorem seqCutSat_nat_witness : Nontrivial ℕ ∧ ℕ ⊨ peanoTheory ∧
    ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (β : Language.arithmetic.BoundedFormula Empty 3)
      (hI : peanoTheory.InterpretsVia paMinusTheory I)
      (hSeq : peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β),
      I.IsDefinableCut peanoTheory (seqCutSat Language.arithmetic I β hI hSeq 1) ∧
      ∃ c₁ c₂ k₀ : ℕ, (seqCutSat Language.arithmetic I β hI hSeq 1).Realize Empty.elim ![c₁] ∧
      (seqCutSat Language.arithmetic I β hI hSeq 1).Realize Empty.elim ![c₂] ∧
      (seqSatSigmaF Language.arithmetic I β 1).Realize Empty.elim ![c₁, k₀, 0] ∧
      ¬ (seqSatPiF Language.arithmetic I β 1).Realize Empty.elim ![c₂, k₀, 0] := by
  obtain ⟨I₀, β, hSeq₀⟩ := FirstOrder.Arithmetic.peanoTheory_isSequential
  let I := I₀.restrictCut I₀.paCutFormula
  have hSeq' : peanoTheory.IsSequentialVia I β := hSeq₀.restrictCut_paCut
  have hI : peanoTheory.InterpretsVia paMinusTheory I :=
    hSeq₀.interpretsVia_robinsonQ.restrictCut_paCut
  let hV := hI.validIn_of_models ℕ; let Q := I.InterpretedQuotient ℕ hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient ℕ
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  let t0 : Language.arithmetic.Term (Empty ⊕ Fin 0) := 0
  let t1 : Language.arithmetic.Term (Empty ⊕ Fin 0) := 1
  obtain ⟨c₁, hc₁, hπ₁⟩ := hIM.surjOn_dom (evalNumeral Q (encodeSentence (t0 =' t0)))
  obtain ⟨c₂, hc₂, hπ₂⟩ := hIM.surjOn_dom (evalNumeral Q (encodeSentence (t0 =' t1)))
  obtain ⟨z0, hz0, hπz0⟩ := hIM.surjOn_dom (evalNumeral Q (encodeTerm t0))
  obtain ⟨z1, hz1, hπz1⟩ := hIM.surjOn_dom (evalNumeral Q (encodeTerm t1))
  obtain ⟨k0, hk0, _⟩ := hIM.surjOn_dom (0 : Q)
  have hc₁_cut := seqCutSat_realize_of_proj_eq hI hSeq'.2 1 _ hc₁ hπ₁
  have hc₂_cut := seqCutSat_realize_of_proj_eq hI hSeq'.2 1 _ hc₂ hπ₂
  have h1c : equalCodeF.Realize Empty.elim ![hV.proj z0, hV.proj z0, hV.proj c₁] := by
    rw [hπz0, hπ₁]; simp only [evalNumeral_eq_natCast, encodeSentence_def, encodeFormula_def,
      Term.bdEqual, encodeBoundedFormula_equal]
    exact equalCodeF_natCast_paMinus (encodeTerm t0) (encodeTerm t0)
  have h2c : equalCodeF.Realize Empty.elim ![hV.proj z0, hV.proj z1, hV.proj c₂] := by
    rw [hπz0, hπz1, hπ₂]; simp only [evalNumeral_eq_natCast, encodeSentence_def, encodeFormula_def,
      Term.bdEqual, encodeBoundedFormula_equal]
    exact equalCodeF_natCast_paMinus (encodeTerm t0) (encodeTerm t1)
  have hq1 := (realize_qfSatF_encodeBoundedFormula_iff hI hSeq'.2 ℕ (0 : ℕ) Fin.elim0
    (fun j ↦ j.elim0) ((IsAtomic.equal _ _).isQF) c₁ hc₁ hπ₁).mpr rfl
  have hq2 := mt (realize_qfSatF_encodeBoundedFormula_iff hI hSeq'.2 ℕ (0 : ℕ) Fin.elim0
    (fun j ↦ j.elim0) ((IsAtomic.equal _ _).isQF) c₂ hc₂ hπ₂).mp (by simp [t0, t1])
  exact ⟨inferInstance, inferInstance, I, β, hI, hSeq'.2,
    isDefinableCut_seqCutSat _ I β hI hSeq'.2 1, c₁, c₂, k0, hc₁_cut, hc₂_cut,
    (seqSat_equal_of_mem_seqCutSat hI hSeq'.2 1 hc₁_cut hk0 hz0 hz0 h1c).1.mpr hq1,
    mt (seqSat_equal_of_mem_seqCutSat hI hSeq'.2 1 hc₂_cut hk0 hz0 hz1 h2c).2.mp hq2⟩

end NontrivialWitnesses
end InductiveSatCut
end FirstOrder.Language
