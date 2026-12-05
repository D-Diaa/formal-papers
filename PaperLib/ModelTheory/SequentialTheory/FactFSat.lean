module

public import PaperLib.ModelTheory.SequentialTheory.FactFArray

import TauCeti.ModelTheory.Semantics

/-!
# Witness Tables and Signed Partial Satisfaction

This module defines the level-`n` $\Sigma_n^*$ and $\Pi_n^*$ partial satisfaction formulas
`seqSatSigmaF` and `seqSatPiF` for any sequential theory `T` in a finite computable language
`L : Language.{0, 0}` interpreting `paMinusTheory`:

1. **Bounded-depth predicates (`sigmaDepthLeF`, `piDepthLeF`)**: unary `L`-formulas bounding the
   $\Sigma^*$- and $\Pi^*$-alternation depth of a formula code inside `I.domFormula`.
2. **Signed witness tables (`hasQuadPolF`, `seqPosClauseF`, `seqNegClauseF`, `IsSeqWitnessTable`)**:
   `seqCutConcatF`-bounded finite arrays encoding 4-tuples `(c', k', e', pol')` witnessing
   positive/negative partial satisfaction steps.
3. **Partial satisfaction (`seqSatSigmaF`, `seqSatPiF`)**: mutually recursive $\Sigma_n^*$ and
   $\Pi_n^*$ partial satisfaction formulas (`![c, k, e]`), `I`-extensionality, and witness-table
   extension lemmas used to build `seqCutSat` in `FactFClauses`.

## Main declarations

- `FirstOrder.Language.sigmaDepthLeF`, `FirstOrder.Language.piDepthLeF`,
  `FirstOrder.Language.sigmaDepthLeF_congr`, `FirstOrder.Language.piDepthLeF_congr`: depth-bound
  predicates and `I`-extensionality.
- `FirstOrder.Language.hasQuadPolF`, `FirstOrder.Language.seqPosClauseF`,
  `FirstOrder.Language.seqNegClauseF`, `FirstOrder.Language.IsSeqWitnessTable`: signed witness
  table predicates and extension lemmas (`isSeqWitnessTable_singleton`, `isSeqWitnessTable_extend`,
  `isSeqWitnessTable_concat_extend`).
- `FirstOrder.Language.seqSatSigmaF`, `FirstOrder.Language.seqSatPiF`,
  `FirstOrder.Language.seqSatSigmaF_congr`, `FirstOrder.Language.seqSatPiF_congr`: level-`n`
  $\Sigma_n^*$ and $\Pi_n^*$ partial satisfaction formulas (`![c, k, e]`).
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

section SignedWitnessSat

universe u v w w'

private def ltArith : Language.arithmetic.BoundedFormula Empty 2 := Term.lt (&0) (&1)

private def leArith : Language.arithmetic.BoundedFormula Empty 2 := Term.le (&0) (&1)

private def leNumArith (n : ℕ) : Language.arithmetic.BoundedFormula Empty 1 :=
  Term.le (L := Language.arithmetic) (&0) (n : Language.arithmetic.Term (Empty ⊕ Fin 1))

private lemma realize_ltArith_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a b : M) :
    ltArith.Realize Empty.elim ![a, b] ↔ a < b := by
  simp only [ltArith, Term.lt, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.realize_le, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact lt_iff_le_not_ge.symm

private lemma realize_leArith_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a b : M) :
    leArith.Realize Empty.elim ![a, b] ↔ a ≤ b := by
  simp [leArith]

private lemma realize_leNumArith_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (n : ℕ) (a : M) :
    (leNumArith n).Realize Empty.elim ![a] ↔ a ≤ evalNumeral M n := by
  simp [leNumArith]

/-- Unary `L`-formula asserting `sigmaDepthAt I β c d` holds for some `d ≤ n` (`![c]`). -/
@[no_expose]
def sigmaDepthLeF {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (n : ℕ) : L.BoundedFormula Empty 1 :=
  domTerm I 0 ⊓ ∃' (domTerm I 1 ⊓ subst2 (sigmaDepthAt I β) &0 &1 ⊓
    transArith1 I (leNumArith n) 1)

/-- Unary `L`-formula asserting `piDepthAt I β c d` holds for some `d ≤ n` (`![c]`). -/
@[no_expose]
def piDepthLeF {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (n : ℕ) : L.BoundedFormula Empty 1 :=
  domTerm I 0 ⊓ ∃' (domTerm I 1 ⊓ subst2 (piDepthAt I β) &0 &1 ⊓
    transArith1 I (leNumArith n) 1)

/-- Semantic characterization of `sigmaDepthLeF`. -/
theorem realize_sigmaDepthLeF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (n : ℕ) (c : M) :
    (sigmaDepthLeF I β n).Realize Empty.elim ![c] ↔
      c ∈ I.domSet M ∧ ∃ d ∈ I.domSet M,
        (sigmaDepthAt I β).Realize Empty.elim ![c, d] ∧ π d ≤ evalNumeral N n := by
  rw [sigmaDepthLeF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_domTerm_iff,
    realize_subst2_iff, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine and_congr_right fun _ ↦ exists_congr fun d ↦ ?_
  have e0 : Fin.snoc (α := fun _ ↦ M) ![c] d 0 = c := rfl
  have e1 : Fin.snoc (α := fun _ ↦ M) ![c] d 1 = d := rfl
  rw [e0, e1, and_assoc]
  refine and_congr_right fun hd ↦ and_congr_right fun _ ↦ ?_
  rw [realize_transArith1_iff hI (leNumArith n) 1 (e1.symm ▸ hd), e1, realize_leNumArith_iff]

/-- Semantic characterization of `piDepthLeF`. -/
theorem realize_piDepthLeF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (n : ℕ) (c : M) :
    (piDepthLeF I β n).Realize Empty.elim ![c] ↔
      c ∈ I.domSet M ∧ ∃ d ∈ I.domSet M,
        (piDepthAt I β).Realize Empty.elim ![c, d] ∧ π d ≤ evalNumeral N n := by
  rw [piDepthLeF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_domTerm_iff,
    realize_subst2_iff, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine and_congr_right fun _ ↦ exists_congr fun d ↦ ?_
  have e0 : Fin.snoc (α := fun _ ↦ M) ![c] d 0 = c := rfl
  have e1 : Fin.snoc (α := fun _ ↦ M) ![c] d 1 = d := rfl
  rw [e0, e1, and_assoc]
  refine and_congr_right fun hd ↦ and_congr_right fun _ ↦ ?_
  rw [realize_transArith1_iff hI (leNumArith n) 1 (e1.symm ▸ hd), e1, realize_leNumArith_iff]

/-- `I`-extensionality of `sigmaDepthLeF`. -/
theorem sigmaDepthLeF_congr {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (n : ℕ) {c₁ c₂ : M}
    (hc₁ : c₁ ∈ I.domSet M) (hc₂ : c₂ ∈ I.domSet M) (hπ : π c₁ = π c₂) :
    (sigmaDepthLeF I β n).Realize Empty.elim ![c₁] ↔
      (sigmaDepthLeF I β n).Realize Empty.elim ![c₂] := by
  simp only [realize_sigmaDepthLeF_iff hI, hc₁, hc₂, true_and]
  exact exists_congr fun d ↦ and_congr_right fun hd ↦ and_congr_left fun _ ↦
    sigmaDepthAt_congr hI hc₁ hc₂ hd hd hπ rfl

/-- `I`-extensionality of `piDepthLeF`. -/
theorem piDepthLeF_congr {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (n : ℕ) {c₁ c₂ : M}
    (hc₁ : c₁ ∈ I.domSet M) (hc₂ : c₂ ∈ I.domSet M) (hπ : π c₁ = π c₂) :
    (piDepthLeF I β n).Realize Empty.elim ![c₁] ↔
      (piDepthLeF I β n).Realize Empty.elim ![c₂] := by
  simp only [realize_piDepthLeF_iff hI, hc₁, hc₂, true_and]
  exact exists_congr fun d ↦ and_congr_right fun hd ↦ and_congr_left fun _ ↦
    piDepthAt_congr hI hc₁ hc₂ hd hd hπ rfl

private lemma subst2_realize {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 2) (t₀ t₁ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim
        ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma subst4_realize {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 4) (t₀ t₁ t₂ t₃ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim
        ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
          t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma subst5_realize {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 5) (t₀ t₁ t₂ t₃ t₄ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim
        ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
          t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs),
          t₄.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma subst6_realize {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 6)
    (t₀ t₁ t₂ t₃ t₄ t₅ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄, t₅]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim
        ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
          t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs),
          t₄.realize (Sum.elim Empty.elim xs), t₅.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private def polBitF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (pol : ℕ) {k : ℕ} (i : Fin k) :
    L.BoundedFormula Empty k :=
  transArith1 I (if pol = 0 then isZeroF else isOneF) i

/-- 5-ary formula asserting tuple `(c', k', e, p)` with `c' =_I c`, `k' =_I k`, `p =_I pol`
occurs in array `(len, w)` (`![len, w, c, k, e]`). -/
@[no_expose]
def hasQuadPolF {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (pol : ℕ) : L.BoundedFormula Empty 5 :=
  domTerm I 2 ⊓ domTerm I 3 ⊓ exsN 4 (domTerm I 6 ⊓ domTerm I 7 ⊓ domTerm I 8 ⊓
    eqTerms I 2 6 ⊓ eqTerms I 3 7 ⊓ polBitF I pol 8 ⊓
    (isTuple4F I β).substBound ![&6, &7, &4, &8, &5] ⊓
    subst3 (inSeqArrayF I β) &5 &0 &1)

/-- Semantic characterization of `hasQuadPolF`. -/
theorem realize_hasQuadPolF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (pol : ℕ)
    (len w c k e : M) :
    (hasQuadPolF I β pol).Realize Empty.elim ![len, w, c, k, e] ↔
      c ∈ I.domSet M ∧ k ∈ I.domSet M ∧
      ∃ q c' k' p : M, c' ∈ I.domSet M ∧ k' ∈ I.domSet M ∧ p ∈ I.domSet M ∧
        π c' = π c ∧ π k' = π k ∧ (if pol = 0 then π p = 0 else π p = 1) ∧
        (isTuple4F I β).Realize Empty.elim ![c', k', e, p, q] ∧
        (inSeqArrayF I β).Realize Empty.elim ![q, len, w] := by
  rw [hasQuadPolF]
  simp only [BoundedFormula.realize_inf, realize_domTerm_iff, realize_exsN_iff,
    subst5_realize, realize_subst3_iff, polBitF, Function.comp_apply, Term.realize_var,
    Sum.elim_inr]
  have h2' : ![len, w, c, k, e] 2 = c := rfl
  have h3' : ![len, w, c, k, e] 3 = k := rfl
  rw [h2', h3', and_assoc]
  refine and_congr_right fun hc ↦ and_congr_right fun hk ↦ ⟨?_, ?_⟩
  · rintro ⟨ys, ⟨⟨⟨⟨⟨⟨⟨hc', hk'⟩, hp⟩, heqc⟩, heqk⟩, hpol⟩, hquad⟩, hin⟩⟩
    change ys 1 ∈ I.domSet M at hc'
    change ys 2 ∈ I.domSet M at hk'
    change ys 3 ∈ I.domSet M at hp
    have h2 : Fin.addCases (motive := fun _ ↦ M) ![len, w, c, k, e] ys 2 = c := rfl
    have h3 : Fin.addCases (motive := fun _ ↦ M) ![len, w, c, k, e] ys 3 = k := rfl
    rw [realize_eqTerms_iff hI 2 6 (h2.symm ▸ hc) hc', h2] at heqc
    rw [realize_eqTerms_iff hI 3 7 (h3.symm ▸ hk) hk', h3] at heqk
    rw [realize_transArith1_iff hI _ 8 hp] at hpol
    have hpol' : if pol = 0 then π (ys 3) = 0 else π (ys 3) = 1 := by
      split_ifs at hpol ⊢ with h0
      · exact (realize_isZeroF_iff _).mp hpol
      · exact (realize_isOneF_iff _).mp hpol
    exact ⟨ys 0, ys 1, ys 2, ys 3, hc', hk', hp, heqc.symm, heqk.symm, hpol', hquad, hin⟩
  · rintro ⟨q, c', k', p, hc', hk', hp, heqc, heqk, hpol, hquad, hin⟩
    refine ⟨![q, c', k', p], ⟨⟨⟨⟨⟨⟨⟨hc', hk'⟩, hp⟩, ?_⟩, ?_⟩, ?_⟩, hquad⟩, hin⟩⟩
    · rw [realize_eqTerms_iff hI 2 6 hc hc']
      exact heqc.symm
    · rw [realize_eqTerms_iff hI 3 7 hk hk']
      exact heqk.symm
    · rw [realize_transArith1_iff hI _ 8 hp]
      split_ifs at hpol ⊢ with h0
      · exact (realize_isZeroF_iff _).mpr hpol
      · exact (realize_isOneF_iff _).mpr hpol

private lemma hasQuadPolF_congr {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (pol : ℕ)
    (len w : M) {c₁ c₂ k₁ k₂ : M} (hc₁ : c₁ ∈ I.domSet M) (hc₂ : c₂ ∈ I.domSet M)
    (hk₁ : k₁ ∈ I.domSet M) (hk₂ : k₂ ∈ I.domSet M)
    (hπc : π c₁ = π c₂) (hπk : π k₁ = π k₂) (e : M) :
    (hasQuadPolF I β pol).Realize Empty.elim ![len, w, c₁, k₁, e] ↔
      (hasQuadPolF I β pol).Realize Empty.elim ![len, w, c₂, k₂, e] := by
  simp only [realize_hasQuadPolF_iff hI, hc₁, hc₂, hk₁, hk₂, hπc, hπk, true_and]

/-- Positive polarity witness-table clause for signed level-`n` partial satisfaction. -/
@[no_expose]
def seqPosClauseF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) (satSigma satPi : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 6 :=
  polBitF I 1 5 ⊓ (
    (subst1 (sigmaDepthLeF I β n) &2 ⊓ subst3 satSigma &2 &3 &4) ⊔
    (subst1 (piDepthLeF I β n) &2 ⊓ subst3 satPi &2 &3 &4) ⊔
    exsN 2 (domTerm I 6 ⊓ domTerm I 7 ⊓ transArith3 I impCodeF 6 7 2 ⊓
      ((hasQuadPolF I β 0).substBound ![&0, &1, &6, &3, &4] ⊔
       (hasQuadPolF I β 1).substBound ![&0, &1, &7, &3, &4])))

/-- Negative polarity witness-table clause for signed level-`n` partial satisfaction. -/
@[no_expose]
def seqNegClauseF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) (satSigma satPi : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 6 :=
  polBitF I 0 5 ⊓ (
    (subst1 (piDepthLeF I β n) &2 ⊓ ∼(subst3 satPi &2 &3 &4)) ⊔
    (subst1 (sigmaDepthLeF I β n) &2 ⊓ ∼(subst3 satSigma &2 &3 &4)) ⊔
    exsN 2 (domTerm I 6 ⊓ domTerm I 7 ⊓ transArith3 I impCodeF 6 7 2 ⊓
      (hasQuadPolF I β 1).substBound ![&0, &1, &6, &3, &4] ⊓
      (hasQuadPolF I β 0).substBound ![&0, &1, &7, &3, &4]) ⊔
    exsN 4 (domTerm I 6 ⊓ domTerm I 7 ⊓ transArith2 I succF 3 7 ⊓
      transArith2 I allCodeF 6 2 ⊓ (isEnvExtendF I β).substBound ![&3, &4, &8, &9] ⊓
      (hasQuadPolF I β 0).substBound ![&0, &1, &6, &7, &9]))

private def isSeqWitnessTableF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) (satSigma satPi : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 2 :=
  isSeqArrayF I β ⊓ ∀' ((domTerm I 2 ⊓ transArith2 I ltArith 2 0) ⟹
    ∃' (subst3 (extSeqFormula I β) &3 &2 &1 ⊓
      exsN 4 (domTerm I 4 ⊓ domTerm I 5 ⊓ domTerm I 7 ⊓
        (isTuple4F I β).substBound ![&4, &5, &6, &7, &3] ⊓
        (seqPosClauseF I β n satSigma satPi ⊔
          seqNegClauseF I β n satSigma satPi).substBound ![&0, &1, &4, &5, &6, &7])))

private noncomputable def seqSatPairF (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) :
    ℕ → L.BoundedFormula Empty 3 × L.BoundedFormula Empty 3
  | 0 =>
    let base := (qfSatF L I β).substBound ![&0, &2] ⊓ domTerm I 1
    (base, base)
  | n + 1 =>
    let p := seqSatPairF L I β n
    let wt := isSeqWitnessTableF I β n p.1 p.2
    let core (pol : ℕ) : L.BoundedFormula Empty 3 :=
      exsN 2 (subst1 (seqCutConcatF I β) &3 ⊓ subst2 wt &3 &4 ⊓
        (hasQuadPolF I β pol).substBound ![&3, &4, &0, &1, &2])
    (domTerm I 0 ⊓ domTerm I 1 ⊓ core 1,
     domTerm I 0 ⊓ domTerm I 1 ⊓ ∼(core 0))

/-- Ternary `L`-formula asserting $\Sigma_n^*$ formula code `c` in variable depth `k` is
satisfied under environment `e` (`![c, k, e]`). -/
@[no_expose]
noncomputable def seqSatSigmaF (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) : L.BoundedFormula Empty 3 :=
  (seqSatPairF L I β n).1

/-- Ternary `L`-formula asserting $\Pi_n^*$ formula code `c` in variable depth `k` is satisfied
under environment `e` (`![c, k, e]`). -/
@[no_expose]
noncomputable def seqSatPiF (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) : L.BoundedFormula Empty 3 :=
  (seqSatPairF L I β n).2

/-- Semantic characterization of `seqPosClauseF`. -/
theorem realize_seqPosClauseF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (n : ℕ)
    (satSigma satPi : L.BoundedFormula Empty 3)
    {len w c' k' e' p : M} (hc' : c' ∈ I.domSet M) (hp : p ∈ I.domSet M) :
    (seqPosClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c', k', e', p] ↔
      π p = 1 ∧
        (((sigmaDepthLeF I β n).Realize Empty.elim ![c'] ∧
            satSigma.Realize Empty.elim ![c', k', e']) ∨
         ((piDepthLeF I β n).Realize Empty.elim ![c'] ∧
            satPi.Realize Empty.elim ![c', k', e']) ∨
         (∃ c₁ c₂ : M, c₁ ∈ I.domSet M ∧ c₂ ∈ I.domSet M ∧
            impCodeF.Realize Empty.elim ![π c₁, π c₂, π c'] ∧
            ((hasQuadPolF I β 0).Realize Empty.elim ![len, w, c₁, k', e'] ∨
             (hasQuadPolF I β 1).Realize Empty.elim ![len, w, c₂, k', e']))) := by
  rw [seqPosClauseF, polBitF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup, realize_subst1_iff,
    realize_subst3_iff, realize_exsN_iff, realize_domTerm_iff, subst5_realize,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, or_assoc]
  have hp1 : (transArith1 I isOneF 5).Realize Empty.elim ![len, w, c', k', e', p] ↔ π p = 1 := by
    rw [realize_transArith1_iff hI isOneF 5 hp, realize_isOneF_iff]; rfl
  change (transArith1 I isOneF 5).Realize Empty.elim ![len, w, c', k', e', p] ∧ _ ↔ _
  rw [hp1]
  have e2 : ![len, w, c', k', e', p] 2 = c' := rfl
  have e3 : ![len, w, c', k', e', p] 3 = k' := rfl
  have e4 : ![len, w, c', k', e', p] 4 = e' := rfl
  rw [e2, e3, e4]
  refine and_congr_right fun _ ↦ or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨ys, ⟨⟨hc₁, hc₂⟩, himp⟩, hq⟩
    have h2 : Fin.addCases (motive := fun _ ↦ M) ![len, w, c', k', e', p] ys 2 = c' := rfl
    rw [realize_transArith3_iff hI impCodeF 6 7 2 hc₁ hc₂ (h2.symm ▸ hc'), h2] at himp
    exact ⟨ys 0, ys 1, hc₁, hc₂, himp, hq⟩
  · rintro ⟨c₁, c₂, hc₁, hc₂, himp, hq⟩
    refine ⟨![c₁, c₂], ⟨⟨hc₁, hc₂⟩, ?_⟩, hq⟩
    rw [realize_transArith3_iff hI impCodeF 6 7 2 hc₁ hc₂ hc']; exact himp

/-- Semantic characterization of `seqNegClauseF`. -/
theorem realize_seqNegClauseF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (n : ℕ)
    (satSigma satPi : L.BoundedFormula Empty 3)
    {len w c' k' e' p : M} (hc' : c' ∈ I.domSet M) (hk' : k' ∈ I.domSet M)
    (hp : p ∈ I.domSet M) :
    (seqNegClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c', k', e', p] ↔
      π p = 0 ∧
        (((piDepthLeF I β n).Realize Empty.elim ![c'] ∧
            ¬ satPi.Realize Empty.elim ![c', k', e']) ∨
         ((sigmaDepthLeF I β n).Realize Empty.elim ![c'] ∧
            ¬ satSigma.Realize Empty.elim ![c', k', e']) ∨
         (∃ c₁ c₂ : M, c₁ ∈ I.domSet M ∧ c₂ ∈ I.domSet M ∧
            impCodeF.Realize Empty.elim ![π c₁, π c₂, π c'] ∧
            (hasQuadPolF I β 1).Realize Empty.elim ![len, w, c₁, k', e'] ∧
            (hasQuadPolF I β 0).Realize Empty.elim ![len, w, c₂, k', e']) ∨
         (∃ c₀ s x e'' : M, c₀ ∈ I.domSet M ∧ s ∈ I.domSet M ∧
            succF.Realize Empty.elim ![π k', π s] ∧
            allCodeF.Realize Empty.elim ![π c₀, π c'] ∧
            (isEnvExtendF I β).Realize Empty.elim ![k', e', x, e''] ∧
            (hasQuadPolF I β 0).Realize Empty.elim ![len, w, c₀, s, e''])) := by
  rw [seqNegClauseF, polBitF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, realize_subst1_iff, realize_subst3_iff, realize_exsN_iff,
    realize_domTerm_iff, subst4_realize, subst5_realize,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, or_assoc]
  have hp0 : (transArith1 I isZeroF 5).Realize Empty.elim ![len, w, c', k', e', p] ↔
      π p = 0 := by
    rw [realize_transArith1_iff hI isZeroF 5 hp, realize_isZeroF_iff]; rfl
  change (transArith1 I isZeroF 5).Realize Empty.elim ![len, w, c', k', e', p] ∧ _ ↔ _
  rw [hp0]
  have e2 : ![len, w, c', k', e', p] 2 = c' := rfl
  have e3 : ![len, w, c', k', e', p] 3 = k' := rfl
  have e4 : ![len, w, c', k', e', p] 4 = e' := rfl
  rw [e2, e3, e4]
  refine and_congr_right fun _ ↦ or_congr Iff.rfl (or_congr Iff.rfl (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩))
  · rintro ⟨ys, ⟨⟨⟨⟨hc₁, hc₂⟩, himp⟩, hq₁⟩, hq₂⟩⟩
    have h2 : Fin.addCases (motive := fun _ ↦ M) ![len, w, c', k', e', p] ys 2 = c' := rfl
    rw [realize_transArith3_iff hI impCodeF 6 7 2 hc₁ hc₂ (h2.symm ▸ hc'), h2] at himp
    exact ⟨ys 0, ys 1, hc₁, hc₂, himp, hq₁, hq₂⟩
  · rintro ⟨c₁, c₂, hc₁, hc₂, himp, hq₁, hq₂⟩
    refine ⟨![c₁, c₂], ⟨⟨⟨⟨hc₁, hc₂⟩, ?_⟩, hq₁⟩, hq₂⟩⟩
    rw [realize_transArith3_iff hI impCodeF 6 7 2 hc₁ hc₂ hc']; exact himp
  · rintro ⟨ys, ⟨⟨⟨⟨⟨hc₀, hs⟩, hsucc⟩, hall⟩, hext⟩, hq⟩⟩
    have h2 : Fin.addCases (motive := fun _ ↦ M) ![len, w, c', k', e', p] ys 2 = c' := rfl
    have h3 : Fin.addCases (motive := fun _ ↦ M) ![len, w, c', k', e', p] ys 3 = k' := rfl
    rw [realize_transArith2_iff hI succF 3 7 (h3.symm ▸ hk') hs, h3] at hsucc
    rw [realize_transArith2_iff hI allCodeF 6 2 hc₀ (h2.symm ▸ hc'), h2] at hall
    exact ⟨ys 0, ys 1, ys 2, ys 3, hc₀, hs, hsucc, hall, hext, hq⟩
  · rintro ⟨c₀, s, x, e'', hc₀, hs, hsucc, hall, hext, hq⟩
    refine ⟨![c₀, s, x, e''], ⟨⟨⟨⟨⟨hc₀, hs⟩, ?_⟩, ?_⟩, hext⟩, hq⟩⟩
    · rw [realize_transArith2_iff hI succF 3 7 hk' hs]; exact hsucc
    · rw [realize_transArith2_iff hI allCodeF 6 2 hc₀ hc']; exact hall

/-- Semantic predicate stating `(len, w)` is a valid signed witness table for
`(satSigma, satPi)`. -/
def IsSeqWitnessTable {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M] [LinearOrder N]
    (π : M → N) (n : ℕ) (satSigma satPi : L.BoundedFormula Empty 3) (len w : M) : Prop :=
  (isSeqArrayF I β).Realize Empty.elim ![len, w] ∧
  ∀ j ∈ I.domSet M, π j < π len →
    ∃ q c' k' e' p : M,
      (extSeqFormula I β).Realize Empty.elim ![q, j, w] ∧
      c' ∈ I.domSet M ∧ k' ∈ I.domSet M ∧ p ∈ I.domSet M ∧
      (isTuple4F I β).Realize Empty.elim ![c', k', e', p, q] ∧
      ((seqPosClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c', k', e', p] ∨
       (seqNegClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c', k', e', p])

private lemma realize_isSeqWitnessTableF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (n : ℕ)
    (satSigma satPi : L.BoundedFormula Empty 3) (len w : M) :
    (isSeqWitnessTableF I β n satSigma satPi).Realize Empty.elim ![len, w] ↔
      IsSeqWitnessTable (I := I) (β := β) π n satSigma satPi len w := by
  rw [isSeqWitnessTableF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, realize_subst3_iff, realize_domTerm_iff,
    realize_exsN_iff, subst5_realize, subst6_realize, BoundedFormula.realize_sup,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨harr, hall⟩
    have hlen : len ∈ I.domSet M := ((realize_isSeqArrayF_iff hI len w).mp harr).1
    refine ⟨harr, fun j hj hlt ↦ ?_⟩
    obtain ⟨q, hq, ys, ⟨⟨⟨hc', hk'⟩, hp⟩, hquad⟩, hcl⟩ := hall j ⟨hj, by
      rw [realize_transArith2_iff hI ltArith 2 0 hj hlen, realize_ltArith_iff]; exact hlt⟩
    exact ⟨q, ys 0, ys 1, ys 2, ys 3, hq, hc', hk', hp, hquad, hcl⟩
  · rintro ⟨harr, hall⟩
    have hlen : len ∈ I.domSet M := ((realize_isSeqArrayF_iff hI len w).mp harr).1
    refine ⟨harr, fun j ⟨hj, hlt⟩ ↦ ?_⟩
    rw [realize_transArith2_iff hI ltArith 2 0 hj hlen, realize_ltArith_iff] at hlt
    obtain ⟨q, c', k', e', p, hq, hc', hk', hp, hquad, hcl⟩ := hall j hj hlt
    exact ⟨q, hq, ![c', k', e', p], ⟨⟨⟨hc', hk'⟩, hp⟩, hquad⟩, hcl⟩

/-- Injectivity of `isTuple4F` on the encoded 4-tuple given the pair code `q`. -/
theorem isTuple4F_inj {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ q : M}
    (h₁ : (isTuple4F I β).Realize Empty.elim ![a₀, a₁, a₂, a₃, q])
    (h₂ : (isTuple4F I β).Realize Empty.elim ![b₀, b₁, b₂, b₃, q]) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  rw [realize_isTuple4F_iff hI] at h₁ h₂
  exact ⟨(h₂.1 a₀).mp ((h₁.1 a₀).mpr rfl), (h₂.2.1 a₁).mp ((h₁.2.1 a₁).mpr rfl),
    (h₂.2.2.1 a₂).mp ((h₁.2.2.1 a₂).mpr rfl), (h₂.2.2.2 a₃).mp ((h₁.2.2.2 a₃).mpr rfl)⟩

/-- `I`-extensionality of `isEnvExtendF` in variable depth `k`. -/
theorem isEnvExtendF_congr {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {k₁ k₂ : M} (hk₁ : k₁ ∈ I.domSet M) (hk₂ : k₂ ∈ I.domSet M)
    (hπk : π k₁ = π k₂) (e x e' : M) :
    (isEnvExtendF I β).Realize Empty.elim ![k₁, e, x, e'] ↔
      (isEnvExtendF I β).Realize Empty.elim ![k₂, e, x, e'] := by
  simp only [realize_isEnvExtendF_iff hI, hk₁, hk₂, hπk, true_and]

private lemma seqWitnessClause_mono {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) {n : ℕ}
    {satSigma satPi : L.BoundedFormula Empty 3} {len₁ w₁ len₂ w₂ c' k' e' p : M}
    (hc' : c' ∈ I.domSet M) (hk' : k' ∈ I.domSet M) (hp : p ∈ I.domSet M)
    (hsub : ∀ q : M, (inSeqArrayF I β).Realize Empty.elim ![q, len₁, w₁] →
      (inSeqArrayF I β).Realize Empty.elim ![q, len₂, w₂]) :
    ((seqPosClauseF I β n satSigma satPi).Realize Empty.elim ![len₁, w₁, c', k', e', p] ∨
     (seqNegClauseF I β n satSigma satPi).Realize Empty.elim ![len₁, w₁, c', k', e', p]) →
    ((seqPosClauseF I β n satSigma satPi).Realize Empty.elim ![len₂, w₂, c', k', e', p] ∨
     (seqNegClauseF I β n satSigma satPi).Realize Empty.elim ![len₂, w₂, c', k', e', p]) := by
  have hmono : ∀ {pol c k e},
      (hasQuadPolF I β pol).Realize Empty.elim ![len₁, w₁, c, k, e] →
      (hasQuadPolF I β pol).Realize Empty.elim ![len₂, w₂, c, k, e] := by
    intro pol c k e hq
    rw [realize_hasQuadPolF_iff hI] at hq ⊢
    rcases hq with ⟨hc, hk, q, c₀, k₀, p₀, hc₀, hk₀, hp₀, hπc, hπk, hπp, hquad, hin⟩
    exact ⟨hc, hk, q, c₀, k₀, p₀, hc₀, hk₀, hp₀, hπc, hπk, hπp, hquad, hsub q hin⟩
  rintro (hp_cl | hn_cl)
  · left; rw [realize_seqPosClauseF_iff hI _ _ _ hc' hp] at hp_cl ⊢
    rcases hp_cl with ⟨hp1, h | h | ⟨c₁, c₂, hc₁, hc₂, himp, hor⟩⟩
    · exact ⟨hp1, Or.inl h⟩
    · exact ⟨hp1, Or.inr (Or.inl h)⟩
    · exact ⟨hp1, Or.inr (Or.inr ⟨c₁, c₂, hc₁, hc₂, himp, hor.elim (Or.inl ∘ hmono)
        (Or.inr ∘ hmono)⟩)⟩
  · right; rw [realize_seqNegClauseF_iff hI _ _ _ hc' hk' hp] at hn_cl ⊢
    rcases hn_cl with ⟨hp0, h | h | ⟨c₁, c₂, hc₁, hc₂, himp, hq₁, hq₂⟩ |
        ⟨c₀, s, x, e'', hc₀, hs, hsucc, hall, hext, hq⟩⟩
    · exact ⟨hp0, Or.inl h⟩
    · exact ⟨hp0, Or.inr (Or.inl h)⟩
    · exact ⟨hp0, Or.inr (Or.inr (Or.inl ⟨c₁, c₂, hc₁, hc₂, himp, hmono hq₁, hmono hq₂⟩))⟩
    · exact ⟨hp0, Or.inr (Or.inr (Or.inr ⟨c₀, s, x, e'', hc₀, hs, hsucc, hall, hext, hmono hq⟩))⟩

private lemma isSeqWitnessTable_entry_of_mem {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    {len w j : M} (harr : (isSeqArrayF I β).Realize Empty.elim ![len, w]) (hj : j ∈ I.domSet M)
    (hlt : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      hV.proj j < hV.proj len) :
    ∃ q : M, (extSeqFormula I β).Realize Empty.elim ![q, j, w] ∧
      (inSeqArrayF I β).Realize Empty.elim ![q, len, w] ∧
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, j, w] → y = q := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  obtain ⟨q, hqj⟩ := ((realize_isSeqArrayF_iff hIM len w).mp harr).2 j hj hlt
  have hlen : len ∈ I.domSet M := ((realize_isSeqArrayF_iff hIM len w).mp harr).1
  exact ⟨q, (hqj q).mpr rfl,
    (realize_inSeqArrayF_iff hIM q len w).mpr ⟨hlen, j, hj, hlt, (hqj q).mpr rfl⟩,
    fun y hy ↦ (hqj y).mp hy⟩

private lemma seqWitnessClause_mono_models {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    {n : ℕ} {satSigma satPi : L.BoundedFormula Empty 3} {len₁ w₁ len₂ w₂ c' k' e' p : M}
    (hc' : c' ∈ I.domSet M) (hk' : k' ∈ I.domSet M) (hp : p ∈ I.domSet M)
    (hsub : ∀ q : M, (inSeqArrayF I β).Realize Empty.elim ![q, len₁, w₁] →
      (inSeqArrayF I β).Realize Empty.elim ![q, len₂, w₂]) :
    ((seqPosClauseF I β n satSigma satPi).Realize Empty.elim ![len₁, w₁, c', k', e', p] ∨
     (seqNegClauseF I β n satSigma satPi).Realize Empty.elim ![len₁, w₁, c', k', e', p]) →
    ((seqPosClauseF I β n satSigma satPi).Realize Empty.elim ![len₂, w₂, c', k', e', p] ∨
     (seqNegClauseF I β n satSigma satPi).Realize Empty.elim ![len₂, w₂, c', k', e', p]) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  exact seqWitnessClause_mono hV.interprets_quotient hc' hk' hp hsub

private lemma isSeqWitnessTable_subarray_entries {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    {n : ℕ} {satSigma satPi : L.BoundedFormula Empty 3} {len₀ w₀ len w q : M}
    (hW₀ : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := compatibleArithmeticOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      IsSeqWitnessTable (I := I) (β := β) hV.proj n satSigma satPi len₀ w₀)
    (hq₀_in : (inSeqArrayF I β).Realize Empty.elim ![q, len₀, w₀])
    (hsub : ∀ x, (inSeqArrayF I β).Realize Empty.elim ![x, len₀, w₀] →
      (inSeqArrayF I β).Realize Empty.elim ![x, len, w]) :
    ∃ c₁ k₁ e₁ p₁ : M, c₁ ∈ I.domSet M ∧ k₁ ∈ I.domSet M ∧ p₁ ∈ I.domSet M ∧
      (isTuple4F I β).Realize Empty.elim ![c₁, k₁, e₁, p₁, q] ∧
      ((seqPosClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c₁, k₁, e₁, p₁] ∨
       (seqNegClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c₁, k₁, e₁, p₁]) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  obtain ⟨_, j₀, hj₀, hj₀lt, hqj₀⟩ := (realize_inSeqArrayF_iff hIM q len₀ w₀).mp hq₀_in
  obtain ⟨q', c₁, k₁, e₁, p₁, hq'j₀, hc₁, hk₁, hp₁, hquad₁, hcl₁⟩ := hW₀.2 j₀ hj₀ hj₀lt
  obtain ⟨_, _, _, huniq⟩ := isSeqWitnessTable_entry_of_mem hI hW₀.1 hj₀ hj₀lt
  obtain rfl : q = q' := (huniq q hqj₀).trans (huniq q' hq'j₀).symm
  exact ⟨c₁, k₁, e₁, p₁, hc₁, hk₁, hp₁, hquad₁,
    seqWitnessClause_mono_models hI hc₁ hk₁ hp₁ hsub hcl₁⟩

/-- Creates a singleton signed witness table containing `(c', k', e', p)`. -/
theorem isSeqWitnessTable_singleton {L : Language.{0, 0}}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {n : ℕ} {satSigma satPi : L.BoundedFormula Empty 3} {c' k' e' p : M}
    (hc' : c' ∈ I.domSet M) (hk' : k' ∈ I.domSet M) (hp : p ∈ I.domSet M)
    (hcl : ∀ len w : M,
      (seqPosClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c', k', e', p] ∨
      (seqNegClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c', k', e', p]) :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    ∃ len w q : M, (seqCutConcatF I β).Realize Empty.elim ![len] ∧
      IsSeqWitnessTable (I := I) (β := β) hV.proj n satSigma satPi len w ∧
      (isTuple4F I β).Realize Empty.elim ![c', k', e', p, q] ∧
      (inSeqArrayF I β).Realize Empty.elim ![q, len, w] := by
  have hSeq' : T.IsSequentialVia I β := ⟨hI.to_robinsonQ_of_paMinus, hSeq⟩
  obtain ⟨q₀, hq₀⟩ := exists_isTuple4F hSeq' c' k' e' p
  obtain ⟨len, w, _, _, hlen_cut, harr, hmem⟩ := exists_seqArray_singleton hI hSeq q₀
  refine ⟨len, w, q₀, hlen_cut, ⟨harr, fun j hj hjlt ↦ ?_⟩, hq₀, (hmem q₀).mpr rfl⟩
  obtain ⟨q, hqj, hq_in, _⟩ := isSeqWitnessTable_entry_of_mem hI harr hj hjlt
  obtain rfl : q = q₀ := (hmem q).mp hq_in
  exact ⟨q, c', k', e', p, hqj, hc', hk', hp, hq₀, hcl len w⟩

/-- Extends an existing signed witness table by appending `(c', k', e', p)`. -/
theorem isSeqWitnessTable_extend {L : Language.{0, 0}}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {n : ℕ} {satSigma satPi : L.BoundedFormula Empty 3} {len₀ w₀ c' k' e' p : M}
    (hlen₀ : (seqCutConcatF I β).Realize Empty.elim ![len₀])
    (hW₀ : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      IsSeqWitnessTable (I := I) (β := β) hV.proj n satSigma satPi len₀ w₀)
    (hc' : c' ∈ I.domSet M) (hk' : k' ∈ I.domSet M) (hp : p ∈ I.domSet M)
    (hcl : ∀ len w : M,
      (∀ q, (inSeqArrayF I β).Realize Empty.elim ![q, len₀, w₀] →
        (inSeqArrayF I β).Realize Empty.elim ![q, len, w]) →
      (seqPosClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c', k', e', p] ∨
      (seqNegClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c', k', e', p]) :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    ∃ len w q₀ : M, (seqCutConcatF I β).Realize Empty.elim ![len] ∧
      IsSeqWitnessTable (I := I) (β := β) hV.proj n satSigma satPi len w ∧
      (isTuple4F I β).Realize Empty.elim ![c', k', e', p, q₀] ∧
      (inSeqArrayF I β).Realize Empty.elim ![q₀, len, w] := by
  have hSeq' : T.IsSequentialVia I β := ⟨hI.to_robinsonQ_of_paMinus, hSeq⟩
  obtain ⟨q₀, hq₀⟩ := exists_isTuple4F hSeq' c' k' e' p
  obtain ⟨len, w, _, _, hlen_cut, harr, hmem⟩ := exists_seqArray_extend hI hSeq hlen₀ hW₀.1 q₀
  have hsub : ∀ q, (inSeqArrayF I β).Realize Empty.elim ![q, len₀, w₀] →
      (inSeqArrayF I β).Realize Empty.elim ![q, len, w] := fun q hq ↦ (hmem q).mpr (Or.inl hq)
  refine ⟨len, w, q₀, hlen_cut, ⟨harr, fun j hj hjlt ↦ ?_⟩, hq₀, (hmem q₀).mpr (Or.inr rfl)⟩
  obtain ⟨q, hqj, hq_in, _⟩ := isSeqWitnessTable_entry_of_mem hI harr hj hjlt
  rcases (hmem q).mp hq_in with hq₀_in | rfl
  · obtain ⟨c₁, k₁, e₁, p₁, hc₁, hk₁, hp₁, hquad₁, hcl₁⟩ :=
      isSeqWitnessTable_subarray_entries hI hW₀ hq₀_in hsub
    exact ⟨q, c₁, k₁, e₁, p₁, hqj, hc₁, hk₁, hp₁, hquad₁, hcl₁⟩
  · exact ⟨q, c', k', e', p, hqj, hc', hk', hp, hq₀, hcl len w hsub⟩

/-- Concatenates two signed witness tables and appends `(c', k', e', p)`. -/
theorem isSeqWitnessTable_concat_extend {L : Language.{0, 0}}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {n : ℕ} {satSigma satPi : L.BoundedFormula Empty 3}
    {len₁ w₁ len₂ w₂ c' k' e' p : M}
    (hlen₁ : (seqCutConcatF I β).Realize Empty.elim ![len₁])
    (hlen₂ : (seqCutConcatF I β).Realize Empty.elim ![len₂])
    (hW₁ : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      IsSeqWitnessTable (I := I) (β := β) hV.proj n satSigma satPi len₁ w₁)
    (hW₂ : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      IsSeqWitnessTable (I := I) (β := β) hV.proj n satSigma satPi len₂ w₂)
    (hc' : c' ∈ I.domSet M) (hk' : k' ∈ I.domSet M) (hp : p ∈ I.domSet M)
    (hcl : ∀ len w : M,
      (∀ q, (inSeqArrayF I β).Realize Empty.elim ![q, len₁, w₁] →
        (inSeqArrayF I β).Realize Empty.elim ![q, len, w]) →
      (∀ q, (inSeqArrayF I β).Realize Empty.elim ![q, len₂, w₂] →
        (inSeqArrayF I β).Realize Empty.elim ![q, len, w]) →
      (seqPosClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c', k', e', p] ∨
      (seqNegClauseF I β n satSigma satPi).Realize Empty.elim ![len, w, c', k', e', p]) :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    ∃ len w q₀ : M, (seqCutConcatF I β).Realize Empty.elim ![len] ∧
      IsSeqWitnessTable (I := I) (β := β) hV.proj n satSigma satPi len w ∧
      (isTuple4F I β).Realize Empty.elim ![c', k', e', p, q₀] ∧
      (inSeqArrayF I β).Realize Empty.elim ![q₀, len, w] := by
  obtain ⟨len₁₂, w₁₂, _, _, h12_cut, harr₁₂, hmem₁₂⟩ :=
    exists_seqArray_concat hI hSeq hlen₁ hlen₂ hW₁.1 hW₂.1
  have hW₁₂ : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      IsSeqWitnessTable (I := I) (β := β) hV.proj n satSigma satPi len₁₂ w₁₂ := by
    refine ⟨harr₁₂, fun j hj hjlt ↦ ?_⟩
    obtain ⟨q, hqj, hq_in, _⟩ := isSeqWitnessTable_entry_of_mem hI harr₁₂ hj hjlt
    rcases (hmem₁₂ q).mp hq_in with hq1 | hq2
    · obtain ⟨c₁, k₁, e₁, p₁, hc₁, hk₁, hp₁, hquad₁, hcl₁⟩ :=
        isSeqWitnessTable_subarray_entries hI hW₁ hq1 fun p hp ↦ (hmem₁₂ p).mpr (Or.inl hp)
      exact ⟨q, c₁, k₁, e₁, p₁, hqj, hc₁, hk₁, hp₁, hquad₁, hcl₁⟩
    · obtain ⟨c₂, k₂, e₂, p₂, hc₂, hk₂, hp₂, hquad₂, hcl₂⟩ :=
        isSeqWitnessTable_subarray_entries hI hW₂ hq2 fun p hp ↦ (hmem₁₂ p).mpr (Or.inr hp)
      exact ⟨q, c₂, k₂, e₂, p₂, hqj, hc₂, hk₂, hp₂, hquad₂, hcl₂⟩
  exact isSeqWitnessTable_extend hI hSeq h12_cut hW₁₂ hc' hk' hp fun len w hsub ↦
    hcl len w (fun q hq ↦ hsub q ((hmem₁₂ q).mpr (Or.inl hq)))
      (fun q hq ↦ hsub q ((hmem₁₂ q).mpr (Or.inr hq)))

/-- At level `0`, `seqSatPiF` equals `seqSatSigmaF`. -/
@[simp]
theorem seqSatPiF_zero (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    seqSatPiF L I β 0 = seqSatSigmaF L I β 0 := by
  rw [seqSatPiF, seqSatSigmaF, seqSatPairF]

/-- Semantic characterization of `seqSatSigmaF 0`. -/
theorem realize_seqSatSigmaF_zero_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} [L.Structure M] (c k e : M) :
    (seqSatSigmaF L I β 0).Realize Empty.elim ![c, k, e] ↔
      (qfSatF L I β).Realize Empty.elim ![c, e] ∧ k ∈ I.domSet M := by
  rw [seqSatSigmaF, seqSatPairF]
  simp only [BoundedFormula.realize_inf, subst2_realize, realize_domTerm_iff,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  rfl

/-- Semantic characterization of `seqSatPiF 0`. -/
theorem realize_seqSatPiF_zero_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} [L.Structure M] (c k e : M) :
    (seqSatPiF L I β 0).Realize Empty.elim ![c, k, e] ↔
      (qfSatF L I β).Realize Empty.elim ![c, e] ∧ k ∈ I.domSet M := by
  rw [seqSatPiF_zero]; exact realize_seqSatSigmaF_zero_iff c k e

/-- Semantic characterization of `seqSatSigmaF (n + 1)`. -/
theorem realize_seqSatSigmaF_succ_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N]
    [LinearOrder N] [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (n : ℕ)
    (c k e : M) :
    (seqSatSigmaF L I β (n + 1)).Realize Empty.elim ![c, k, e] ↔
      c ∈ I.domSet M ∧ k ∈ I.domSet M ∧
      ∃ len w : M, (seqCutConcatF I β).Realize Empty.elim ![len] ∧
        IsSeqWitnessTable (I := I) (β := β) π n (seqSatSigmaF L I β n)
          (seqSatPiF L I β n) len w ∧
        (hasQuadPolF I β 1).Realize Empty.elim ![len, w, c, k, e] := by
  rw [seqSatSigmaF, seqSatPairF]
  simp only [BoundedFormula.realize_inf, realize_exsN_iff, realize_domTerm_iff,
    realize_subst1_iff, realize_subst2_iff, subst5_realize, Function.comp_apply,
    Term.realize_var, Sum.elim_inr]
  have e0 : ![c, k, e] 0 = c := rfl
  have e1 : ![c, k, e] 1 = k := rfl
  rw [e0, e1, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ys, ⟨hconcat, hwt⟩, hquad⟩
    rw [realize_isSeqWitnessTableF_iff hI] at hwt
    exact ⟨ys 0, ys 1, hconcat, hwt, hquad⟩
  · rintro ⟨len, w, hconcat, hwt, hquad⟩
    refine ⟨![len, w], ⟨hconcat, ?_⟩, hquad⟩
    exact (realize_isSeqWitnessTableF_iff hI n (seqSatSigmaF L I β n)
      (seqSatPiF L I β n) len w).mpr hwt

/-- Semantic characterization of `seqSatPiF (n + 1)`. -/
theorem realize_seqSatPiF_succ_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N]
    [LinearOrder N] [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (n : ℕ)
    (c k e : M) :
    (seqSatPiF L I β (n + 1)).Realize Empty.elim ![c, k, e] ↔
      c ∈ I.domSet M ∧ k ∈ I.domSet M ∧
      ¬ ∃ len w : M, (seqCutConcatF I β).Realize Empty.elim ![len] ∧
        IsSeqWitnessTable (I := I) (β := β) π n (seqSatSigmaF L I β n)
          (seqSatPiF L I β n) len w ∧
        (hasQuadPolF I β 0).Realize Empty.elim ![len, w, c, k, e] := by
  rw [seqSatPiF, seqSatPairF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_exsN_iff,
    realize_domTerm_iff, realize_subst1_iff, realize_subst2_iff, subst5_realize,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  have e0 : ![c, k, e] 0 = c := rfl
  have e1 : ![c, k, e] 1 = k := rfl
  rw [e0, e1, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨ys, ⟨hconcat, hwt⟩, hquad⟩
    rw [realize_isSeqWitnessTableF_iff hI] at hwt
    exact ⟨ys 0, ys 1, hconcat, hwt, hquad⟩
  · rintro ⟨len, w, hconcat, hwt, hquad⟩
    refine ⟨![len, w], ⟨hconcat, ?_⟩, hquad⟩
    exact (realize_isSeqWitnessTableF_iff hI n (seqSatSigmaF L I β n)
      (seqSatPiF L I β n) len w).mpr hwt

/-- `I`-extensionality (in `c` and `k`) of `seqSatSigmaF n` and `seqSatPiF n`. -/
theorem seqSatSigmaF_congr {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) :
    ∀ (n : ℕ) {c₁ c₂ k₁ k₂ : M}, c₁ ∈ I.domSet M → c₂ ∈ I.domSet M →
      k₁ ∈ I.domSet M → k₂ ∈ I.domSet M → π c₁ = π c₂ → π k₁ = π k₂ → ∀ e : M,
      ((seqSatSigmaF L I β n).Realize Empty.elim ![c₁, k₁, e] ↔
        (seqSatSigmaF L I β n).Realize Empty.elim ![c₂, k₂, e]) ∧
      ((seqSatPiF L I β n).Realize Empty.elim ![c₁, k₁, e] ↔
        (seqSatPiF L I β n).Realize Empty.elim ![c₂, k₂, e])
  | 0, c₁, c₂, k₁, k₂, hc₁, hc₂, hk₁, hk₂, hπc, _, e => by
    have hs : (seqSatSigmaF L I β 0).Realize Empty.elim ![c₁, k₁, e] ↔
        (qfSatF L I β).Realize Empty.elim ![c₁, e] ∧ k₁ ∈ I.domSet M := by
      rw [seqSatSigmaF, seqSatPairF]
      simp only [BoundedFormula.realize_inf, subst2_realize, realize_domTerm_iff,
        Function.comp_apply, Term.realize_var, Sum.elim_inr]
      rfl
    have hs' : (seqSatSigmaF L I β 0).Realize Empty.elim ![c₂, k₂, e] ↔
        (qfSatF L I β).Realize Empty.elim ![c₂, e] ∧ k₂ ∈ I.domSet M := by
      rw [seqSatSigmaF, seqSatPairF]
      simp only [BoundedFormula.realize_inf, subst2_realize, realize_domTerm_iff,
        Function.comp_apply, Term.realize_var, Sum.elim_inr]
      rfl
    have heq : (seqSatSigmaF L I β 0).Realize Empty.elim ![c₁, k₁, e] ↔
        (seqSatSigmaF L I β 0).Realize Empty.elim ![c₂, k₂, e] := by
      rw [hs, hs']; simp only [hk₁, hk₂, and_true]; exact qfSatF_congr hI hc₁ hc₂ hπc e
    exact ⟨heq, heq⟩
  | n + 1, c₁, c₂, k₁, k₂, hc₁, hc₂, hk₁, hk₂, hπc, hπk, e => by
    constructor
    · simp only [realize_seqSatSigmaF_succ_iff hI, hc₁, hc₂, hk₁, hk₂, true_and]
      exact exists₂_congr fun len w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        hasQuadPolF_congr hI 1 len w hc₁ hc₂ hk₁ hk₂ hπc hπk e
    · simp only [realize_seqSatPiF_succ_iff hI, hc₁, hc₂, hk₁, hk₂, true_and]
      exact not_congr <| exists₂_congr fun len w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        hasQuadPolF_congr hI 0 len w hc₁ hc₂ hk₁ hk₂ hπc hπk e

/-- `I`-extensionality of `seqSatPiF n` in `c` and `k`. -/
theorem seqSatPiF_congr {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (n : ℕ) {c₁ c₂ k₁ k₂ : M}
    (hc₁ : c₁ ∈ I.domSet M) (hc₂ : c₂ ∈ I.domSet M) (hk₁ : k₁ ∈ I.domSet M)
    (hk₂ : k₂ ∈ I.domSet M) (hπc : π c₁ = π c₂) (hπk : π k₁ = π k₂) (e : M) :
    (seqSatPiF L I β n).Realize Empty.elim ![c₁, k₁, e] ↔
      (seqSatPiF L I β n).Realize Empty.elim ![c₂, k₂, e] :=
  (seqSatSigmaF_congr hI n hc₁ hc₂ hk₁ hk₂ hπc hπk e).2

end SignedWitnessSat

end FirstOrder.Language
