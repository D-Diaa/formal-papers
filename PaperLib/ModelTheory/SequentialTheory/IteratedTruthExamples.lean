module

public import PaperLib.ModelTheory.SequentialTheory.ISigma1
public import PaperLib.ModelTheory.SequentialTheory.IteratedTruth

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import TauCeti.ModelTheory.Semantics

/-!
# $\mathsf{CT}_\omega^-[\mathrm{I}\Sigma_1] + \mathsf{Int}$ and Infinite-Language Counterexamples

This module constructs complete bounded-complexity sequential theories in infinite signatures
over the $\omega$-iterated compositional truth framework
`PaperLib.ModelTheory.SequentialTheory.IteratedTruth` and
`PaperLib.ModelTheory.SequentialTheory.ISigma1`:

1. **Ordered-language & hierarchy bridges**: equips `ctExtendLanguage L Idx` with
   `Language.IsOrdered`, bridges `BoundedFormula.IsSigmaStar` to `BoundedFormula.IsArithSigma`,
   shows `lhomBaseCtOmega` preserves `IsArithSigma`, and records `isSequentialVia_iSigma1Theory`
   for `(SyntacticInterpretation.id Language.arithmetic, ctNatBeta)`.
2. **Internal induction $\mathsf{Int}$ and $\mathsf{CT}_\omega^-[\mathrm{I}\Sigma_1] +
   \mathsf{Int}$**: defines `internalHoldsAt`, `internalInductionSentence`, and
   `ctOmegaISigma1Int`, proves `ctOmegaISigma1Int_isSequential`, `ctOmegaISigma1Int_isArithSigma`,
   and `exists_bounded_axiomatization_of_isComplete_ctOmegaISigma1Int`.
3. **Semantic realization, $\mathsf{PA}$ entailment, and `[Nontrivial]` witnesses**: proves
   `realize_internalHoldsAt_iff`, `ctOmegaISigma1Int_entails_peanoTheory`,
   `nat_models_ctOmegaISigma1Int`, `ctOmegaISigma1Int_isSatisfiable`, and `[Nontrivial]` negative
   separation witnesses on `ℕ` (everywhere-false truth predicates) and `NonnegIntPoly`.

## Main declarations

- `FirstOrder.Language.instIsOrderedCtExtend`,
  `FirstOrder.Language.BoundedFormula.IsSigmaStar.isArithSigma`,
  `FirstOrder.Language.BoundedFormula.IsArithSigma.onLHom_lhomBaseCtOmega`,
  `FirstOrder.Language.isSequentialVia_iSigma1Theory`.
- `FirstOrder.Language.internalHoldsAt`, `FirstOrder.Language.internalHoldsAt_def`,
  `FirstOrder.Language.internalInductionSentence`,
  `FirstOrder.Language.internalInductionSentence_def`,
  `FirstOrder.Language.ctOmegaISigma1Int`, `FirstOrder.Language.ctOmegaISigma1Int_def`,
  `FirstOrder.Language.mem_ctOmegaISigma1Int_iff`,
  `FirstOrder.Language.ctOmegaISigma1Int_isSequential`,
  `FirstOrder.Language.ctOmegaISigma1Int_isArithSigma`,
  `FirstOrder.Language.exists_bounded_axiomatization_of_isComplete_ctOmegaISigma1Int`.
- `FirstOrder.Language.realize_internalHoldsAt_iff`,
  `FirstOrder.Language.nat_models_ctOmegaISigma1Int`,
  `FirstOrder.Language.ctOmegaISigma1Int_isSatisfiable`,
  `FirstOrder.Language.ctOmegaISigma1Int_entails_peanoTheory`,
  `FirstOrder.Language.exists_nontrivial_not_models_ctOmegaISigma1Int_falsePred`,
  `FirstOrder.Language.nonnegIntPoly_not_models_ctOmegaISigma1Int`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

/-! ### 1. Ordered-Language, Hierarchy, and Sequentiality Bridges -/

section HierarchyAndSequentiality

universe u

/-- Canonical `IsOrdered` instance on `ctExtendLanguage L Idx` inherited from `[L.IsOrdered]`. -/
instance instIsOrderedCtExtend {L : Language.{u, 0}} [L.IsOrdered] {Idx : Type} :
    (ctExtendLanguage L Idx).IsOrdered := ⟨leSymb (L := L)⟩

private lemma arithDepth_le_starDepth {L : Language} [L.IsOrdered] {α : Type*} :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k),
      arithSigmaDepth φ ≤ sigmaStarDepth φ ∧ arithPiDepth φ ≤ piStarDepth φ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => ⟨le_rfl, le_rfl⟩
  | _, .imp φ₁ φ₂ => by
    have h₁ := arithDepth_le_starDepth φ₁; have h₂ := arithDepth_le_starDepth φ₂
    exact ⟨(arithSigmaDepth_imp_le φ₁ φ₂).trans (max_le_max h₁.2 h₂.1),
      (arithPiDepth_imp_le φ₁ φ₂).trans (max_le_max h₁.1 h₂.2)⟩
  | _, .all φ => by
    have h := arithDepth_le_starDepth φ
    by_cases hd : φ.all.IsOrderDelta0
    · simp [arithSigmaDepth_of_isOrderDelta0 hd, arithPiDepth_of_isOrderDelta0 hd]
    · rw [arithSigmaDepth_all_of_not hd, arithPiDepth_all_of_not hd,
        sigmaStarDepth_all, piStarDepth_all]
      exact ⟨Nat.add_le_add_right (max_le_max le_rfl h.2) 1, max_le_max le_rfl h.2⟩

/-- Every $\Sigma_n^*$ formula over an ordered language is $\Sigma_n$ over $\Delta_0$. -/
theorem BoundedFormula.IsSigmaStar.isArithSigma {L : Language} [L.IsOrdered] {α : Type*}
    {k n : ℕ} {φ : L.BoundedFormula α k} (h : φ.IsSigmaStar n) : φ.IsArithSigma n :=
  le_trans (arithDepth_le_starDepth φ).1 h

private lemma onBoundedFormula_lhomBaseCtOmega_le {L : Language.{0, 0}} [L.IsOrdered]
    {α : Type*} {k : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    (lhomBaseCtOmega L).onBoundedFormula (t₁.le t₂) =
      ((lhomBaseCtOmega L).onTerm t₁).le ((lhomBaseCtOmega L).onTerm t₂) := by
  change BoundedFormula.rel _ _ = BoundedFormula.rel _ _
  congr 1; ext i; fin_cases i <;> rfl

private lemma onTerm_relabel_sumMap {L₁ L₂ : Language} (g : L₁ →ᴸ L₂) {α : Type*} {k m : ℕ}
    (t : L₁.Term (α ⊕ Fin k)) (f : Fin k → Fin m) :
    g.onTerm (t.relabel (Sum.map id f)) = (g.onTerm t).relabel (Sum.map id f) := by
  induction t with
  | var x => rcases x with _ | _ <;> rfl
  | func fn ts ih =>
    simp only [LHom.onTerm, Term.relabel]
    congr 1; ext i; exact ih i

private lemma isOrderDelta0_onBoundedFormula_lhomBaseCtOmega {L : Language.{0, 0}} [L.IsOrdered]
    {α : Type*} {k : ℕ} {φ : L.BoundedFormula α k} (h : φ.IsOrderDelta0) :
    ((lhomBaseCtOmega L).onBoundedFormula φ).IsOrderDelta0 := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ => exact (IsAtomic.equal _ _).isOrderDelta0
    | rel R ts => exact (IsAtomic.rel _ _).isOrderDelta0
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | @bdAllLe k t ψ _ ih =>
    change (∀' ((lhomBaseCtOmega L).onBoundedFormula
        ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))) ⟹
      (lhomBaseCtOmega L).onBoundedFormula ψ)).IsOrderDelta0
    rw [onBoundedFormula_lhomBaseCtOmega_le, onTerm_relabel_sumMap]
    exact IsOrderDelta0.bdAllLe ((lhomBaseCtOmega L).onTerm t) ih
  | @bdExLe k t ψ _ ih =>
    change (∼(∀' ∼((lhomBaseCtOmega L).onBoundedFormula
        ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))) ⊓
      (lhomBaseCtOmega L).onBoundedFormula ψ))).IsOrderDelta0
    rw [onBoundedFormula_lhomBaseCtOmega_le, onTerm_relabel_sumMap]
    exact IsOrderDelta0.bdExLe ((lhomBaseCtOmega L).onTerm t) ih

private lemma arithDepth_onBoundedFormula_lhomBaseCtOmega_le {L : Language.{0, 0}} [L.IsOrdered]
    {α : Type*} : ∀ {k : ℕ} (φ : L.BoundedFormula α k),
      arithSigmaDepth ((lhomBaseCtOmega L).onBoundedFormula φ) ≤ arithSigmaDepth φ ∧
      arithPiDepth ((lhomBaseCtOmega L).onBoundedFormula φ) ≤ arithPiDepth φ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => ⟨le_rfl, le_rfl⟩
  | _, .imp φ₁ φ₂ => by
    by_cases hd : (φ₁.imp φ₂).IsOrderDelta0
    · have hdo := isOrderDelta0_onBoundedFormula_lhomBaseCtOmega hd
      exact ⟨(arithSigmaDepth_of_isOrderDelta0 hdo).le.trans (Nat.zero_le _),
        (arithPiDepth_of_isOrderDelta0 hdo).le.trans (Nat.zero_le _)⟩
    · have h₁ := arithDepth_onBoundedFormula_lhomBaseCtOmega_le φ₁
      have h₂ := arithDepth_onBoundedFormula_lhomBaseCtOmega_le φ₂
      change arithSigmaDepth ((lhomBaseCtOmega L).onBoundedFormula φ₁ ⟹
          (lhomBaseCtOmega L).onBoundedFormula φ₂) ≤ _ ∧
        arithPiDepth ((lhomBaseCtOmega L).onBoundedFormula φ₁ ⟹
          (lhomBaseCtOmega L).onBoundedFormula φ₂) ≤ _
      rw [arithSigmaDepth_imp_of_not hd, arithPiDepth_imp_of_not hd]
      exact ⟨(arithSigmaDepth_imp_le _ _).trans (max_le_max h₁.2 h₂.1),
        (arithPiDepth_imp_le _ _).trans (max_le_max h₁.1 h₂.2)⟩
  | _, .all φ => by
    by_cases hd : φ.all.IsOrderDelta0
    · have hdo := isOrderDelta0_onBoundedFormula_lhomBaseCtOmega hd
      exact ⟨(arithSigmaDepth_of_isOrderDelta0 hdo).le.trans (Nat.zero_le _),
        (arithPiDepth_of_isOrderDelta0 hdo).le.trans (Nat.zero_le _)⟩
    · have h := arithDepth_onBoundedFormula_lhomBaseCtOmega_le φ
      change arithSigmaDepth ((lhomBaseCtOmega L).onBoundedFormula φ).all ≤ _ ∧
        arithPiDepth ((lhomBaseCtOmega L).onBoundedFormula φ).all ≤ _
      rw [arithSigmaDepth_all_of_not hd, arithPiDepth_all_of_not hd]
      by_cases hdo : ((lhomBaseCtOmega L).onBoundedFormula φ).all.IsOrderDelta0
      · simp [arithSigmaDepth_of_isOrderDelta0 hdo, arithPiDepth_of_isOrderDelta0 hdo]
      · rw [arithSigmaDepth_all_of_not hdo, arithPiDepth_all_of_not hdo]
        exact ⟨Nat.add_le_add_right (max_le_max le_rfl h.2) 1, max_le_max le_rfl h.2⟩

/-- Pushing a $\Sigma_n$ formula along `lhomBaseCtOmega L` preserves `IsArithSigma`. -/
theorem BoundedFormula.IsArithSigma.onLHom_lhomBaseCtOmega {L : Language.{0, 0}} [L.IsOrdered]
    {α : Type*} {k n : ℕ} {φ : L.BoundedFormula α k} (h : φ.IsArithSigma n) :
    ((lhomBaseCtOmega L).onBoundedFormula φ).IsArithSigma n :=
  le_trans (arithDepth_onBoundedFormula_lhomBaseCtOmega_le φ).1 h

/-- `iSigma1Theory` is sequential via
`(SyntacticInterpretation.id Language.arithmetic, ctNatBeta)`. -/
theorem isSequentialVia_iSigma1Theory :
    iSigma1Theory.IsSequentialVia (SyntacticInterpretation.id Language.arithmetic) ctNatBeta := by
  refine ⟨paMinusTheory_interpretsVia_robinsonQ.mono_left paMinusTheory_subset_iSigma1Theory,
    Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  rw [realize_pudlakSeqExtensionSentence_iff (SyntacticInterpretation.interprets_id M)]
  intro w x k; obtain ⟨w', hpres, hval⟩ := exists_betaFormula_extend_of_models_iSigma1 w k x
  refine ⟨w', fun i y _ _ hle ↦ ?_⟩
  have hsub : ∀ c : M, ctNatBeta.Realize Empty.elim ![y, i, c] ↔
      betaFormula.Realize Empty.elim ![c, i, y] := fun c ↦ by
    change (betaFormula.substBound ![&2, &1, &0]).Realize Empty.elim ![y, i, c] ↔ _
    exact (realize_substBound _ _ _ _).trans <| iff_of_eq <|
      congrArg (betaFormula.Realize Empty.elim) (funext fun j ↦ by fin_cases j <;> rfl)
  rw [hsub w', hsub w]
  simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ← lt_iff_le_not_ge]
  rcases lt_or_eq_of_le (by simpa [relMap_le] using hle : i ≤ k) with hlt | rfl
  · simp only [hlt, true_and, ne_of_lt hlt, false_and, or_false]; exact hpres i hlt y
  · simp only [lt_irrefl, false_and, true_and, false_or]
    obtain ⟨_, _, huniq⟩ := existsUnique_betaFormula_of_models_iSigma1 w' i
    exact ⟨fun hy ↦ (huniq y hy).trans (huniq x hval).symm, fun hy ↦ hy ▸ hval⟩

end HierarchyAndSequentiality

/-! ### 2. Internal Induction $\mathsf{Int}$ and
$\mathsf{CT}_\omega^-[\mathrm{I}\Sigma_1] + \mathsf{Int}$ -/

section InternalInductionAndComplexity

/-- Internal stage-0 truth predicate formula (`&0 = k`, `&1 = c`, `&2 = s₀`, `&3 = x`),
asserting the existence of `p = Nat.pair (k + 1) c`, an extended assignment code `s` agreeing
with `s₀` on `i < k` and assigning `x` at `k`, and a pair code `z` with entries `[p, s]`
satisfying `ctTruthPred Language.arithmetic 0`. -/
def internalHoldsAt : (ctOmegaLanguage Language.arithmetic).BoundedFormula Empty 4 :=
  let l := lhomBaseCtOmega Language.arithmetic
  ∃' ∃' ∃' (
    l.onBoundedFormula (pairFormula.substBound ![&0 + 1, &1, &4]) ⊓
    l.onBoundedFormula (betaFormula.substBound ![&5, &0, &3]) ⊓
    ∀' (l.onBoundedFormula ((&7 : Language.arithmetic.Term (Empty ⊕ Fin 8)).lt (&0)) ⟹
      ∃' (l.onBoundedFormula (betaFormula.substBound ![&2, &7, &8]) ⊓
        l.onBoundedFormula (betaFormula.substBound ![&5, &7, &8]))) ⊓
    l.onBoundedFormula (betaFormula.substBound ![&6, 0, &4]) ⊓
    l.onBoundedFormula (betaFormula.substBound ![&6, 1, &5]) ⊓
    Relations.boundedFormula (ctTruthPred Language.arithmetic 0) ![&6])

/-- Definitional equation unfolding `internalHoldsAt`. -/
theorem internalHoldsAt_def :
    internalHoldsAt =
      let l := lhomBaseCtOmega Language.arithmetic
      ∃' ∃' ∃' (
        l.onBoundedFormula (pairFormula.substBound ![&0 + 1, &1, &4]) ⊓
        l.onBoundedFormula (betaFormula.substBound ![&5, &0, &3]) ⊓
        ∀' (l.onBoundedFormula ((&7 : Language.arithmetic.Term (Empty ⊕ Fin 8)).lt (&0)) ⟹
          ∃' (l.onBoundedFormula (betaFormula.substBound ![&2, &7, &8]) ⊓
            l.onBoundedFormula (betaFormula.substBound ![&5, &7, &8]))) ⊓
        l.onBoundedFormula (betaFormula.substBound ![&6, 0, &4]) ⊓
        l.onBoundedFormula (betaFormula.substBound ![&6, 1, &5]) ⊓
        Relations.boundedFormula (ctTruthPred Language.arithmetic 0) ![&6]) := rfl

/-- The internal induction axiom $\mathsf{Int}$ over $\mathsf{T}_1$, stating that every coded
stage-0 arithmetic formula satisfying base at `0` and step `x → x + 1` holds for all `x`. -/
def internalInductionSentence : (ctOmegaLanguage Language.arithmetic).Sentence :=
  let l := lhomBaseCtOmega Language.arithmetic
  let xTerm : Language.arithmetic.Term (Empty ⊕ Fin 4) := &3
  ((internalHoldsAt.substBound ![&0, &1, &2, l.onTerm (0 : Language.arithmetic.Term _)] ⊓
      ∀' (internalHoldsAt ⟹
        internalHoldsAt.substBound ![&0, &1, &2, l.onTerm (xTerm + 1)])) ⟹
    ∀' internalHoldsAt).alls

/-- Definitional equation unfolding `internalInductionSentence`. -/
theorem internalInductionSentence_def :
    internalInductionSentence =
      ((internalHoldsAt.substBound
            ![&0, &1, &2, (lhomBaseCtOmega Language.arithmetic).onTerm
              (0 : Language.arithmetic.Term _)] ⊓
          ∀' (internalHoldsAt ⟹ internalHoldsAt.substBound
            ![&0, &1, &2, (lhomBaseCtOmega Language.arithmetic).onTerm
              ((&3 : Language.arithmetic.Term (Empty ⊕ Fin 4)) + 1)])) ⟹
        ∀' internalHoldsAt).alls := rfl

/-- The iterated truth theory $\mathsf{CT}_\omega^-[\mathrm{I}\Sigma_1] + \mathsf{Int}$ over
`ctOmegaLanguage Language.arithmetic`. -/
def ctOmegaISigma1Int : (ctOmegaLanguage Language.arithmetic).Theory :=
  ctOmegaTheory iSigma1Theory (SyntacticInterpretation.id Language.arithmetic) ctNatBeta ∪
    {internalInductionSentence}

/-- Definitional equation unfolding `ctOmegaISigma1Int`. -/
theorem ctOmegaISigma1Int_def :
    ctOmegaISigma1Int =
      ctOmegaTheory iSigma1Theory (SyntacticInterpretation.id Language.arithmetic) ctNatBeta ∪
        {internalInductionSentence} := rfl

/-- Membership characterization for `ctOmegaISigma1Int`. -/
@[simp, grind =] theorem mem_ctOmegaISigma1Int_iff
    {σ : (ctOmegaLanguage Language.arithmetic).Sentence} :
    σ ∈ ctOmegaISigma1Int ↔
      σ ∈ ctOmegaTheory iSigma1Theory (SyntacticInterpretation.id Language.arithmetic) ctNatBeta ∨
      σ = internalInductionSentence := Iff.rfl

/-- `ctOmegaISigma1Int` is sequential (inherited from `iSigma1Theory`). -/
theorem ctOmegaISigma1Int_isSequential : ctOmegaISigma1Int.IsSequential :=
  (Theory.IsSequential.ctOmegaTheory isSequentialVia_iSigma1Theory).mono Set.subset_union_left

private lemma ctNatBeta_isSigmaStar_one : ctNatBeta.IsSigmaStar 1 := by
  change (betaFormula.substBound ![&2, &1, &0]).IsSigmaStar 1
  rw [isSigmaStar_iff, (ctStarDepth_substBound betaFormula ![&2, &1, &0]).1, betaFormula_def]
  have hp : sigmaStarDepth (pairFormula.substBound (m := 5) ![&3, &4, &0]) = 0 := by
    rw [(ctStarDepth_substBound pairFormula (m := 5) ![&3, &4, &0]).1,
      sigmaStarDepth_eq_zero_iff, pairFormula_def]
    exact (((IsAtomic.rel _ _).isQF.inf (IsAtomic.rel _ _).isQF.not).inf
      (IsAtomic.equal _ _).isQF).sup ((IsAtomic.rel _ _).isQF.inf (IsAtomic.equal _ _).isQF)
  simp only [bdExLe, Term.lt, Term.le, Relations.boundedFormula₂, Relations.boundedFormula,
    sigmaStarDepth_ex, sigmaStarDepth_inf, sigmaStarDepth_not, sigmaStarDepth_bdEqual,
    sigmaStarDepth_rel, piStarDepth_rel, hp]; omega

private lemma betaFormula_starDepth_le :
    sigmaStarDepth (betaFormula : Language.arithmetic.BoundedFormula Empty 3) ≤ 1 ∧
      piStarDepth (betaFormula : Language.arithmetic.BoundedFormula Empty 3) ≤ 2 := by
  have h1 : sigmaStarDepth (betaFormula : Language.arithmetic.BoundedFormula Empty 3) ≤ 1 := by
    have hb := (isSigmaStar_iff 1 ctNatBeta).mp ctNatBeta_isSigmaStar_one
    change sigmaStarDepth (betaFormula.substBound ![&2, &1, &0]) ≤ 1 at hb
    rwa [(ctStarDepth_substBound betaFormula ![&2, &1, &0]).1] at hb
  have h2 := ctStarDepth_bound (betaFormula : Language.arithmetic.BoundedFormula Empty 3)
  omega

private lemma isSigmaStar_six_internalInductionSentence :
    internalInductionSentence.IsSigmaStar 6 := by
  have hpair : sigmaStarDepth (pairFormula : Language.arithmetic.BoundedFormula Empty 3) = 0 := by
    rw [sigmaStarDepth_eq_zero_iff, pairFormula_def]
    exact (((IsAtomic.rel _ _).isQF.inf (IsAtomic.rel _ _).isQF.not).inf
      (IsAtomic.equal _ _).isQF).sup ((IsAtomic.rel _ _).isQF.inf (IsAtomic.equal _ _).isQF)
  have hpair_pi : piStarDepth (pairFormula : Language.arithmetic.BoundedFormula Empty 3) = 0 := by
    rw [piStarDepth_eq_zero_iff]; exact (sigmaStarDepth_eq_zero_iff _).mp hpair
  have hb := betaFormula_starDepth_le
  have hholds : sigmaStarDepth internalHoldsAt ≤ 3 ∧ piStarDepth internalHoldsAt ≤ 4 := by
    rw [internalHoldsAt_def]
    have h1 := ctStarDepth_onBoundedFormula (lhomBaseCtOmega Language.arithmetic)
      (pairFormula.substBound (m := 7) ![&0 + 1, &1, &4])
    have h1s := ctStarDepth_substBound pairFormula (m := 7) ![&0 + 1, &1, &4]
    have h2 := ctStarDepth_onBoundedFormula (lhomBaseCtOmega Language.arithmetic)
      (betaFormula.substBound (m := 7) ![&5, &0, &3])
    have h2s := ctStarDepth_substBound betaFormula (m := 7) ![&5, &0, &3]
    have h3 := ctStarDepth_onBoundedFormula (lhomBaseCtOmega Language.arithmetic)
      ((&7 : Language.arithmetic.Term (Empty ⊕ Fin 8)).lt (&0))
    have h3q : ((&7 : Language.arithmetic.Term (Empty ⊕ Fin 8)).lt (&0)).IsQF :=
      (IsAtomic.rel _ _).isQF.inf (IsAtomic.rel _ _).isQF.not
    have h3s := isQF_ctStarDepth_le_zero h3q
    have h4a := ctStarDepth_onBoundedFormula (lhomBaseCtOmega Language.arithmetic)
      (betaFormula.substBound (m := 9) ![&2, &7, &8])
    have h4as := ctStarDepth_substBound betaFormula (m := 9) ![&2, &7, &8]
    have h4b := ctStarDepth_onBoundedFormula (lhomBaseCtOmega Language.arithmetic)
      (betaFormula.substBound (m := 9) ![&5, &7, &8])
    have h4bs := ctStarDepth_substBound betaFormula (m := 9) ![&5, &7, &8]
    have h5 := ctStarDepth_onBoundedFormula (lhomBaseCtOmega Language.arithmetic)
      (betaFormula.substBound (m := 7) ![&6, 0, &4])
    have h5s := ctStarDepth_substBound betaFormula (m := 7) ![&6, 0, &4]
    have h6 := ctStarDepth_onBoundedFormula (lhomBaseCtOmega Language.arithmetic)
      (betaFormula.substBound (m := 7) ![&6, 1, &5])
    have h6s := ctStarDepth_substBound betaFormula (m := 7) ![&6, 1, &5]
    have h7 : sigmaStarDepth (Relations.boundedFormula (ctTruthPred Language.arithmetic 0)
          (![&6] : Fin 1 → (ctOmegaLanguage Language.arithmetic).Term (Empty ⊕ Fin 7))) = 0 ∧
        piStarDepth (Relations.boundedFormula (ctTruthPred Language.arithmetic 0)
          (![&6] : Fin 1 → (ctOmegaLanguage Language.arithmetic).Term (Empty ⊕ Fin 7))) = 0 := by
      simp [Relations.boundedFormula]
    simp only [sigmaStarDepth_ex, piStarDepth_ex, sigmaStarDepth_inf, sigmaStarDepth_all,
      piStarDepth_imp]
    omega
  rw [internalInductionSentence_def, isSigmaStar_iff]
  have hs0 := ctStarDepth_substBound internalHoldsAt (m := 3)
    ![&0, &1, &2, (lhomBaseCtOmega Language.arithmetic).onTerm (0 : Language.arithmetic.Term _)]
  have hs1 := ctStarDepth_substBound internalHoldsAt (m := 4)
    ![&0, &1, &2, (lhomBaseCtOmega Language.arithmetic).onTerm
      ((&3 : Language.arithmetic.Term (Empty ⊕ Fin 4)) + 1)]
  have hall : ∀ {k : ℕ} (ψ : (ctOmegaLanguage Language.arithmetic).BoundedFormula Empty k),
      piStarDepth ψ ≤ 5 → sigmaStarDepth ψ.alls ≤ 6 := by
    intro k ψ hψ
    induction k with
    | zero => have := ctStarDepth_bound ψ; exact le_trans this.1 (by omega)
    | succ k ih =>
      exact ih ψ.all (by simp only [piStarDepth_all]; omega)
  refine hall _ ?_
  simp only [piStarDepth_imp, piStarDepth_all, sigmaStarDepth_inf, sigmaStarDepth_all]
  omega

/-- Every sentence of `ctOmegaISigma1Int` lies in `IsArithSigma 6` (uniformly bounded arithmetical
complexity over $\Delta_0$). -/
theorem ctOmegaISigma1Int_isArithSigma :
    ∃ d : ℕ, ∀ σ ∈ ctOmegaISigma1Int, σ.IsArithSigma d := by
  refine ⟨6, fun σ hσ ↦ ?_⟩
  rcases mem_ctOmegaISigma1Int_iff.mp hσ with hct | rfl
  · rcases mem_ctOmegaTheory_iff.mp hct with hbase | hax
    · obtain ⟨τ, hτ, rfl⟩ := LHom.mem_onTheory.mp hbase
      exact (isArithSigma_four_of_mem_iSigma1Theory τ hτ).onLHom_lhomBaseCtOmega.mono (by omega)
    · exact (isSigmaStar_ctOmegaAxioms_of_isQF SyntacticInterpretation.isQF_id
        ctNatBeta_isSigmaStar_one σ hax).isArithSigma
  · exact isSigmaStar_six_internalInductionSentence.isArithSigma

/-- **Bounded Axiomatizability of Extensions**: every extension `V` entailing
`ctOmegaISigma1Int` (in particular every complete extension `V ⊇ ctOmegaISigma1Int`) is
semantically equivalent to a theory `A_V` of uniformly bounded arithmetical complexity
`IsArithSigma d` (in fact `d = 6`). -/
theorem exists_bounded_axiomatization_of_isComplete_ctOmegaISigma1Int
    {V : (ctOmegaLanguage Language.arithmetic).Theory}
    (hsub : ∀ ψ ∈ ctOmegaISigma1Int, V ⊨ᵇ ψ) :
    ∃ d : ℕ, ∃ A_V : (ctOmegaLanguage Language.arithmetic).Theory,
      (∀ σ ∈ A_V, σ.IsArithSigma d) ∧
      (∀ σ : (ctOmegaLanguage Language.arithmetic).Sentence, (A_V ⊨ᵇ σ) ↔ (V ⊨ᵇ σ)) ∧
      (V.IsSatisfiable → A_V.IsSatisfiable) ∧
      (V.IsComplete → A_V.IsComplete) := by
  let truthSentences : (ctOmegaLanguage Language.arithmetic).Theory :=
    {ψ | ∃ (n : ℕ) (φ : (ctStageLanguage Language.arithmetic n).Sentence),
      (V ⊨ᵇ (lhomCtStage Language.arithmetic n).onSentence φ) ∧
        ψ = ctTruthSentence (SyntacticInterpretation.id Language.arithmetic) ctNatBeta n φ}
  let A_V : (ctOmegaLanguage Language.arithmetic).Theory := ctOmegaISigma1Int ∪ truthSentences
  obtain ⟨d, hd⟩ := ctOmegaISigma1Int_isArithSigma
  have hsub_ct : ∀ ψ ∈ ctOmegaTheory iSigma1Theory (SyntacticInterpretation.id Language.arithmetic)
      ctNatBeta, V ⊨ᵇ ψ :=
    fun ψ hψ ↦ hsub ψ (mem_ctOmegaISigma1Int_iff.mpr (Or.inl hψ))
  have hV_entails_AV : ∀ ψ ∈ A_V, V ⊨ᵇ ψ := by
    rintro ψ (hψ | ⟨n, φ, hφ, rfl⟩)
    · exact hsub ψ hψ
    · have hbic := Theory.models_of_models_theory hsub_ct
        (models_ctOmegaTheory_iff_ctTruthSentence isSequentialVia_iSigma1Theory n φ)
      exact Theory.models_sentence_iff.2 fun M ↦
        ((BoundedFormula.realize_iff).mp (hbic.realize_sentence M)).mp (hφ.realize_sentence M)
  have hequiv : ∀ σ : (ctOmegaLanguage Language.arithmetic).Sentence,
      (A_V ⊨ᵇ σ) ↔ (V ⊨ᵇ σ) := fun σ ↦ by
    refine ⟨fun hA ↦ Theory.models_of_models_theory hV_entails_AV hA, fun hV ↦ ?_⟩
    have hU := (ctOmegaTheory_union_truthEntailed_entails_iff isSequentialVia_iSigma1Theory
      hsub_ct σ).mpr hV
    refine Theory.models_of_models_theory (fun τ hτ ↦ ?_) hU
    rcases hτ with hτ | hτ
    · exact Theory.models_sentence_of_mem (Or.inl (mem_ctOmegaISigma1Int_iff.mpr (Or.inl hτ)))
    · exact Theory.models_sentence_of_mem (Or.inr hτ)
  refine ⟨max d 2, A_V, ?_, hequiv, ?_, ?_⟩
  · rintro ψ (hψ | ⟨n, φ, _, rfl⟩)
    · exact (hd ψ hψ).mono (le_max_left d 2)
    · exact (isSigmaStar_ctTruthSentence_of_isQF (SyntacticInterpretation.id Language.arithmetic)
        ctNatBeta SyntacticInterpretation.isQF_id ctNatBeta_isSigmaStar_one n φ).isArithSigma.mono
        (le_max_right d 2)
  · rintro ⟨M⟩
    have _ : M ⊨ A_V :=
      (Theory.model_iff A_V).mpr fun τ hτ ↦ (hV_entails_AV τ hτ).realize_sentence M
    exact ⟨Theory.ModelType.of A_V M⟩
  · intro hcomp
    refine ⟨?_, fun σ ↦ ?_⟩
    · obtain ⟨M⟩ := hcomp.1
      have _ : M ⊨ A_V := (Theory.model_iff A_V).mpr fun τ hτ ↦
        (hV_entails_AV τ hτ).realize_sentence M
      exact ⟨Theory.ModelType.of A_V M⟩
    · simpa only [hequiv] using hcomp.2 σ

end InternalInductionAndComplexity

/-! ### 3. Semantic Realization, $\mathsf{PA}$ Entailment, and `[Nontrivial]` Witnesses -/

section RealizationAndWitnesses

private lemma lhomCtStage_comp_lhomBaseCtStage (L : Language.{0, 0}) (n : ℕ) :
    (lhomCtStage L n).comp (lhomBaseCtStage L n) = lhomBaseCtOmega L := by
  ext k r
  · rfl
  · rcases k with _ | _ | k <;> rfl

private lemma isExpansionOn_reduct_lhomBaseCtOmega (M : Type*)
    [(ctOmegaLanguage Language.arithmetic).Structure M] :
    @LHom.IsExpansionOn Language.arithmetic (ctOmegaLanguage Language.arithmetic)
      (lhomBaseCtOmega Language.arithmetic) M
      ((lhomBaseCtOmega Language.arithmetic).reduct M) _ :=
  let _ := (lhomBaseCtOmega Language.arithmetic).reduct M
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma interprets_onLHom_id_reduct (M : Type*)
    [(ctOmegaLanguage Language.arithmetic).Structure M] :
    let _ : Language.arithmetic.Structure M := (lhomBaseCtOmega Language.arithmetic).reduct M
    ((SyntacticInterpretation.id Language.arithmetic).onLHom
      (lhomBaseCtOmega Language.arithmetic)).Interprets M M _root_.id := by
  let _ : Language.arithmetic.Structure M := (lhomBaseCtOmega Language.arithmetic).reduct M
  have _ := isExpansionOn_reduct_lhomBaseCtOmega M
  have hid := SyntacticInterpretation.interprets_id (L := Language.arithmetic) M
  have hdom : ∀ b : M, b ∈ (SyntacticInterpretation.id Language.arithmetic).domSet M :=
    fun b ↦ let ⟨x, hx, hxb⟩ := hid.surjOn_dom b; hxb ▸ hx
  have hdomω : ∀ b : M, b ∈ ((SyntacticInterpretation.id Language.arithmetic).onLHom
      (lhomBaseCtOmega Language.arithmetic)).domSet M := fun b ↦ by
    rw [SyntacticInterpretation.mem_domSet_iff, SyntacticInterpretation.onLHom_domFormula,
      LHom.realize_onBoundedFormula]
    exact (SyntacticInterpretation.mem_domSet_iff
      (I := SyntacticInterpretation.id Language.arithmetic) (a := b)).mp (hdom b)
  refine ⟨fun b ↦ ⟨b, hdomω b, rfl⟩, fun {a₁ a₂} _ _ ↦ ?_, fun f zs y _ _ ↦ ?_,
    fun R zs _ ↦ ?_⟩
  · rw [SyntacticInterpretation.onLHom_eqFormula, LHom.realize_onBoundedFormula]
    exact hid.eqFormula_iff (hdom a₁) (hdom a₂)
  · rw [SyntacticInterpretation.onLHom_funFormula, LHom.realize_onBoundedFormula]
    exact hid.funFormula_iff f zs y (fun i ↦ hdom (zs i)) (hdom y)
  · rw [SyntacticInterpretation.onLHom_relFormula, LHom.realize_onBoundedFormula]
    exact hid.relFormula_iff R zs (fun i ↦ hdom (zs i))

private lemma realize_ctNatBeta_iff {M : Type*} [Language.arithmetic.Structure M] (y i w : M) :
    ctNatBeta.Realize Empty.elim ![y, i, w] ↔ betaFormula.Realize Empty.elim ![w, i, y] := by
  change (betaFormula.substBound ![&2, &1, &0]).Realize Empty.elim ![y, i, w] ↔ _
  rw [realize_substBound]
  exact iff_of_eq <| congrArg (betaFormula.Realize Empty.elim)
    (funext fun j ↦ by fin_cases j <;> rfl)

private lemma realize_ctSeqAtNumeral_iSigma1_iff {M : Type*}
    [(ctOmegaLanguage Language.arithmetic).Structure M]
    [M ⊨ ctOmegaTheory iSigma1Theory
      (SyntacticInterpretation.id Language.arithmetic) ctNatBeta]
    (j : ℕ) (y w : M) :
    let _ : Language.arithmetic.Structure M := (lhomBaseCtOmega Language.arithmetic).reduct M
    (ctSeqAtNumeral (SyntacticInterpretation.id Language.arithmetic) ctNatBeta j).Realize
        Empty.elim ![y, w] ↔
      betaFormula.Realize Empty.elim ![w, evalNumeral M j, y] := by
  let _ : Language.arithmetic.Structure M := (lhomBaseCtOmega Language.arithmetic).reduct M
  have _ := isExpansionOn_reduct_lhomBaseCtOmega M
  have hM : M ⊨ iSigma1Theory := (LHom.onTheory_model (lhomBaseCtOmega Language.arithmetic)
    iSigma1Theory).mp ((inferInstance : M ⊨ ctOmegaTheory iSigma1Theory
    (SyntacticInterpretation.id Language.arithmetic) ctNatBeta).mono Set.subset_union_left)
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  have hIω := interprets_onLHom_id_reduct M
  have hdom : ∀ a : M, a ∈ ((SyntacticInterpretation.id Language.arithmetic).onLHom
      (lhomBaseCtOmega Language.arithmetic)).domSet M := fun a ↦ by
    obtain ⟨b, hb, hba⟩ := hIω.surjOn_dom a; exact hba ▸ hb
  have hext : ∀ y' i' : M,
      (extSeqFormula ((SyntacticInterpretation.id Language.arithmetic).onLHom
          (lhomBaseCtOmega Language.arithmetic))
        ((lhomBaseCtOmega Language.arithmetic).onBoundedFormula ctNatBeta)).Realize
        Empty.elim ![y', i', w] ↔ betaFormula.Realize Empty.elim ![w, i', y'] := fun y' i' ↦ by
    rw [realize_extSeqFormula_iff hIω (hdom i')]
    simp only [id_eq, LHom.realize_onBoundedFormula, realize_ctNatBeta_iff]
    exact ⟨fun ⟨_, _, rfl, h⟩ ↦ h, fun h ↦ ⟨i', hdom i', rfl, h⟩⟩
  rw [realize_ctSeqAtNumeral_iff hIω j y w]
  refine ⟨fun ⟨im, _, hπ, he⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have h1 := ((realize_ctSeqEntryFormula_iff y im w).mp he).1
    have hπ' : im = evalNumeral M j := hπ
    rw [← hπ']
    exact (hext y im).mp h1
  · refine ⟨evalNumeral M j, hdom _, rfl, (realize_ctSeqEntryFormula_iff y _ w).mpr
      ⟨(hext y _).mpr hy, fun y' hy' ↦ ?_⟩⟩
    exact (existsUnique_betaFormula_of_models_iSigma1 w (evalNumeral M j)).unique
      ((hext y' _).mp hy') hy

private lemma evalNumeral_strictMono_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {x y : ℕ} (hxy : x < y) :
    evalNumeral M x < evalNumeral M y := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  induction y with
  | zero => exact absurd hxy (Nat.not_lt_zero _)
  | succ y ih =>
    simp only [evalNumeral_eq_natCast, Nat.cast_succ] at ih ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hxy with hlt' | rfl
    · exact (ih hlt').trans (lt_add_of_pos_right _ zero_lt_one)
    · exact lt_add_of_pos_right _ zero_lt_one

private lemma lt_evalNumeral_iff_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {i : M} {k : ℕ} :
    i < evalNumeral M k ↔ ∃ j : ℕ, j < k ∧ i = evalNumeral M j := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  constructor
  · induction k with
    | zero =>
      intro hi; rw [evalNumeral_eq_natCast, Nat.cast_zero] at hi
      exact absurd hi (not_lt_of_ge zero_le)
    | succ k ih =>
      intro hi; rw [evalNumeral_eq_natCast, Nat.cast_succ] at hi
      rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hi) with hlt' | rfl
      · rw [← evalNumeral_eq_natCast] at hlt'
        obtain ⟨j, hj, rfl⟩ := ih hlt'; exact ⟨j, hj.trans (Nat.lt_succ_self k), rfl⟩
      · exact ⟨k, Nat.lt_succ_self k, by simp [evalNumeral_eq_natCast]⟩
  · rintro ⟨j, hj, rfl⟩; exact evalNumeral_strictMono_paMinus hj

private lemma realize_pairFormula_evalNumeral_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] (a b : ℕ) (p : M) :
    pairFormula.Realize Empty.elim ![evalNumeral M a, evalNumeral M b, p] ↔
      p = evalNumeral M (Nat.pair a b) := by
  rw [realize_pairFormula_iff_of_models_peanoTheory, Nat.pair]
  split_ifs with h
  · have hlt := evalNumeral_strictMono_paMinus (M := M) h
    simp only [hlt, not_le_of_gt hlt, false_and, or_false, true_and]
    simp only [evalNumeral_eq_natCast, Nat.cast_add, Nat.cast_mul]
  · have hle : evalNumeral M b ≤ evalNumeral M a := by
      rcases eq_or_lt_of_le (Nat.le_of_not_lt h) with rfl | hlt'
      · exact le_rfl
      · exact (evalNumeral_strictMono_paMinus (M := M) hlt').le
    simp only [hle, not_lt_of_ge hle, false_and, false_or, true_and]
    simp only [evalNumeral_eq_natCast, Nat.cast_add, Nat.cast_mul]

private lemma fin_snoc7 {α : Type*} (k c s₀ x p s z : α) :
    Fin.snoc (Fin.snoc (Fin.snoc ![k, c, s₀, x] p) s) z = ![k, c, s₀, x, p, s, z] := by
  ext i; fin_cases i <;> rfl

/-- Semantic characterization of `internalHoldsAt` in any model of
`ctOmegaTheory iSigma1Theory (SyntacticInterpretation.id Language.arithmetic) ctNatBeta`:
when `s₀` codes the parameter tuple `u : Fin k → M`, `internalHoldsAt` at `(k, ⌜φ₀⌝, s₀, x)` holds
if and only if `φ` holds at `Fin.snoc u x`. -/
theorem realize_internalHoldsAt_iff {M : Type*}
    [(ctOmegaLanguage Language.arithmetic).Structure M]
    [M ⊨ ctOmegaTheory iSigma1Theory (SyntacticInterpretation.id Language.arithmetic) ctNatBeta]
    {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (u : Fin k → M) (s₀ : M)
    (hs₀ : let _ : Language.arithmetic.Structure M := (lhomBaseCtOmega Language.arithmetic).reduct M
      ∀ i : Fin k, betaFormula.Realize Empty.elim ![s₀, evalNumeral M i.1, u i]) (x : M) :
    let _ : Language.arithmetic.Structure M := (lhomBaseCtOmega Language.arithmetic).reduct M
    internalHoldsAt.Realize Empty.elim ![evalNumeral M k,
      evalNumeral M (encodeBoundedFormula
        ((lhomBaseCtStage Language.arithmetic 0).onBoundedFormula φ)), s₀, x] ↔
      ((lhomBaseCtOmega Language.arithmetic).onBoundedFormula φ).Realize Empty.elim
        (Fin.snoc u x) := by
  let _ : Language.arithmetic.Structure M := (lhomBaseCtOmega Language.arithmetic).reduct M
  have _ := isExpansionOn_reduct_lhomBaseCtOmega M
  have _ : M ⊨ iSigma1Theory := (LHom.onTheory_model (lhomBaseCtOmega Language.arithmetic)
    iSigma1Theory).mp ((inferInstance : M ⊨ ctOmegaTheory iSigma1Theory
    (SyntacticInterpretation.id Language.arithmetic) ctNatBeta).mono Set.subset_union_left)
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  let _ : Nonempty M := ⟨(0 : M)⟩
  let φ₀ := (lhomBaseCtStage Language.arithmetic 0).onBoundedFormula φ
  let c := encodeBoundedFormula φ₀
  have hIω := interprets_onLHom_id_reduct M
  have hdom : ∀ a : M, a ∈ ((SyntacticInterpretation.id Language.arithmetic).onLHom
      (lhomBaseCtOmega Language.arithmetic)).domSet M := fun a ↦ by
    obtain ⟨b, hb, hba⟩ := hIω.surjOn_dom a; exact hba ▸ hb
  let xs : Fin (k + 1) → M := Fin.snoc u x
  have hsat : ∀ s : M,
      (∀ i : Fin (k + 1),
        betaFormula.Realize Empty.elim ![s, evalNumeral M i.1, xs i]) →
      ((ctSatAtFormula (SyntacticInterpretation.id Language.arithmetic) ctNatBeta 0
          (ctCode φ₀)).Realize Empty.elim ![s] ↔
        ((lhomBaseCtOmega Language.arithmetic).onBoundedFormula φ).Realize Empty.elim
          xs) := fun s hs ↦ by
    have h1 := realize_ctSatAtFormula_iff_of_models_ctOmegaTheory isSequentialVia_iSigma1Theory 0
      φ₀ xs s fun i ↦ (realize_ctSeqAtNumeral_iSigma1_iff i.1 (xs i) s).mpr (hs i)
    have hcomp : (lhomCtStage Language.arithmetic 0).onBoundedFormula φ₀ =
        (lhomBaseCtOmega Language.arithmetic).onBoundedFormula φ := by
      dsimp only [φ₀]
      change ((lhomCtStage Language.arithmetic 0).onBoundedFormula ∘
        (lhomBaseCtStage Language.arithmetic 0).onBoundedFormula) φ = _
      rw [← LHom.comp_onBoundedFormula, lhomCtStage_comp_lhomBaseCtStage]
    rwa [hcomp] at h1
  have hsat_dec : ∀ s : M,
      (ctSatAtFormula (SyntacticInterpretation.id Language.arithmetic) ctNatBeta 0
          (ctCode φ₀)).Realize Empty.elim ![s] ↔
      ∃ z : M, betaFormula.Realize Empty.elim ![z, 0, evalNumeral M (ctCode φ₀)] ∧
        betaFormula.Realize Empty.elim ![z, 1, s] ∧
        Structure.RelMap (ctTruthPred Language.arithmetic 0) ![z] := fun s ↦ by
    rw [realize_ctSatAtFormula_iff]
    refine exists_congr fun z ↦ ?_
    rw [realize_ctHasCodeFormula_iff hIω _ s z]
    constructor
    · rintro ⟨⟨_, _, rfl, hz0, hz1⟩, hrel⟩
      have hz0' := (realize_ctSeqAtNumeral_iSigma1_iff 0 (evalNumeral M (ctCode φ₀)) z).mp hz0
      have hz1' := (realize_ctSeqAtNumeral_iSigma1_iff 1 s z).mp hz1
      rw [evalNumeral_eq_natCast 0, Nat.cast_zero] at hz0'
      rw [evalNumeral_eq_natCast 1, Nat.cast_one] at hz1'
      exact ⟨hz0', hz1', hrel⟩
    · rintro ⟨hz0, hz1, hrel⟩
      refine ⟨⟨evalNumeral M (ctCode φ₀), hdom _, rfl, ?_, ?_⟩, hrel⟩
      · refine (realize_ctSeqAtNumeral_iSigma1_iff 0 _ z).mpr ?_
        rw [evalNumeral_eq_natCast 0, Nat.cast_zero]; exact hz0
      · refine (realize_ctSeqAtNumeral_iSigma1_iff 1 s z).mpr ?_
        rw [evalNumeral_eq_natCast 1, Nat.cast_one]; exact hz1
  have hseq_iff : ∀ s : M,
      (betaFormula.Realize Empty.elim ![s, evalNumeral M k, x] ∧
       ∀ i : M, i < evalNumeral M k →
         ∃ r : M, betaFormula.Realize Empty.elim ![s₀, i, r] ∧
           betaFormula.Realize Empty.elim ![s, i, r]) ↔
      ∀ i : Fin (k + 1),
        betaFormula.Realize Empty.elim ![s, evalNumeral M i.1, xs i] := fun s ↦ by
    constructor
    · rintro ⟨hlast, hprev⟩ i
      refine Fin.lastCases
        (by simp only [xs, Fin.snoc_last, Fin.val_last]; exact hlast) (fun j ↦ ?_) i
      obtain ⟨r, hr0, hrs⟩ := hprev (evalNumeral M j.1) (evalNumeral_strictMono_paMinus j.2)
      simp only [xs, Fin.snoc_castSucc, Fin.val_castSucc]
      exact (existsUnique_betaFormula_of_models_iSigma1 s₀ (evalNumeral M j.1)).unique
        (hs₀ j) hr0 ▸ hrs
    · intro h
      refine ⟨by have h' := h (Fin.last k)
                 simp only [xs, Fin.snoc_last, Fin.val_last] at h'
                 exact h',
        fun i hi ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := lt_evalNumeral_iff_paMinus.mp hi
      have h' := h (Fin.castSucc ⟨j, hj⟩)
      simp only [xs, Fin.snoc_castSucc, Fin.val_castSucc] at h'
      exact ⟨u ⟨j, hj⟩, hs₀ ⟨j, hj⟩, h'⟩
  have hk1 : evalNumeral M k + (1 : M) = evalNumeral M (k + 1) := by
    simp only [evalNumeral_eq_natCast, Nat.cast_add, Nat.cast_one]
  have hv_pair (p s z : M) :
      (fun i : Fin 3 ↦ Term.realize (Sum.elim Empty.elim
        ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z])
        ((![&0 + 1, &1, &4] : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin 7)) i)) =
        ![evalNumeral M k + 1, evalNumeral M c, p] := funext fun i ↦ by
    fin_cases i <;> first | rfl |
      (change Term.realize _ (&0 + 1) = evalNumeral M k + 1; rw [realize_add, realize_one]; rfl)
  have hv_bk (p s z : M) :
      (fun i : Fin 3 ↦ Term.realize (Sum.elim Empty.elim
        ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z])
        ((![&5, &0, &3] : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin 7)) i)) =
        ![s, evalNumeral M k, x] := funext fun i ↦ by fin_cases i <;> rfl
  have hv_r0 (p s z i r : M) :
      (fun j : Fin 3 ↦ Term.realize (Sum.elim Empty.elim
        (Fin.snoc (Fin.snoc ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z] i) r))
        ((![&2, &7, &8] : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin 9)) j)) =
        ![s₀, i, r] := funext fun j ↦ by
    let v : Fin 7 → M := ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z]
    fin_cases j
    · change (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v i) r)
        (2 : Fin 7).castSucc.castSucc = s₀; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    · change (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v i) r)
        (Fin.last 7).castSucc = i; rw [Fin.snoc_castSucc, Fin.snoc_last]
    · change (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v i) r) (Fin.last 8) = r
      rw [Fin.snoc_last]
  have hv_rs (p s z i r : M) :
      (fun j : Fin 3 ↦ Term.realize (Sum.elim Empty.elim
        (Fin.snoc (Fin.snoc ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z] i) r))
        ((![&5, &7, &8] : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin 9)) j)) =
        ![s, i, r] := funext fun j ↦ by
    let v : Fin 7 → M := ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z]
    fin_cases j
    · change (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v i) r)
        (5 : Fin 7).castSucc.castSucc = s; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    · change (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v i) r)
        (Fin.last 7).castSucc = i; rw [Fin.snoc_castSucc, Fin.snoc_last]
    · change (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v i) r) (Fin.last 8) = r
      rw [Fin.snoc_last]
  have hv_z0 (p s z : M) :
      (fun i : Fin 3 ↦ Term.realize (Sum.elim Empty.elim
        ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z])
        ((![&6, 0, &4] : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin 7)) i)) =
        ![z, 0, p] := funext fun i ↦ by
    fin_cases i <;> first | rfl |
      (change Term.realize _ (0 : Language.arithmetic.Term (Empty ⊕ Fin 7)) = 0; rw [realize_zero])
  have hv_z1 (p s z : M) :
      (fun i : Fin 3 ↦ Term.realize (Sum.elim Empty.elim
        ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z])
        ((![&6, 1, &5] : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin 7)) i)) =
        ![z, 1, s] := funext fun i ↦ by
    fin_cases i <;> first | rfl |
      (change Term.realize _ (1 : Language.arithmetic.Term (Empty ⊕ Fin 7)) = 1; rw [realize_one])
  have hv_rel (p s z : M) :
      (fun i : Fin 1 ↦ Term.realize (Sum.elim Empty.elim
        ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z])
        ((![&6] : Fin 1 → (ctOmegaLanguage Language.arithmetic).Term (Empty ⊕ Fin 7)) i)) =
        ![z] := funext fun i ↦ by fin_cases i; dsimp only; rfl
  have hv_lt (p s z i : M) :
      (Term.realize (Sum.elim Empty.elim
        (Fin.snoc ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z] i))
        (&7 : Language.arithmetic.Term (Empty ⊕ Fin 8)) <
       Term.realize (Sum.elim Empty.elim
        (Fin.snoc ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z] i))
        (&0 : Language.arithmetic.Term (Empty ⊕ Fin 8))) ↔
        i < evalNumeral M k := by
    change ((Fin.snoc (α := fun _ ↦ M) ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z] i)
        (Fin.last 7) <
      (Fin.snoc (α := fun _ ↦ M) ![evalNumeral M k, evalNumeral M c, s₀, x, p, s, z] i)
        (0 : Fin 7).castSucc) ↔ i < evalNumeral M k
    rw [Fin.snoc_last, Fin.snoc_castSucc]; rfl
  rw [internalHoldsAt_def]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, LHom.realize_onBoundedFormula, realize_substBound,
    Term.realize_lt, BoundedFormula.realize_rel, fin_snoc7]
  constructor
  · rintro ⟨p, s, z, ⟨⟨⟨⟨⟨hp, hbk⟩, hprev⟩, hz0⟩, hz1⟩, hrel⟩⟩
    rw [hv_pair] at hp
    rw [hk1, realize_pairFormula_evalNumeral_paMinus (k + 1) c p] at hp
    subst hp
    rw [hv_bk] at hbk; rw [hv_z0] at hz0; rw [hv_z1] at hz1; rw [hv_rel] at hrel
    have hprev' : ∀ i : M, i < evalNumeral M k →
        ∃ r : M, betaFormula.Realize Empty.elim ![s₀, i, r] ∧
          betaFormula.Realize Empty.elim ![s, i, r] := fun i hi ↦ by
      obtain ⟨r, hr0, hrs⟩ := hprev i ((hv_lt _ s z i).mpr hi)
      rw [hv_r0] at hr0; rw [hv_rs] at hrs
      exact ⟨r, hr0, hrs⟩
    have hs := (hseq_iff s).mp ⟨hbk, hprev'⟩
    have hres := (hsat s hs).mp ((hsat_dec s).mpr ⟨z, hz0, hz1, hrel⟩)
    rwa [LHom.realize_onBoundedFormula] at hres
  · intro hreal
    obtain ⟨s, hpres, hlast⟩ := exists_betaFormula_extend_of_models_iSigma1 s₀ (evalNumeral M k) x
    have hprev : ∀ i : M, i < evalNumeral M k →
        ∃ r : M, betaFormula.Realize Empty.elim ![s₀, i, r] ∧
          betaFormula.Realize Empty.elim ![s, i, r] := fun i hi ↦ by
      obtain ⟨r, hr0, _⟩ := existsUnique_betaFormula_of_models_iSigma1 s₀ i
      exact ⟨r, hr0, (hpres i hi r).mpr hr0⟩
    have hs := (hseq_iff s).mp ⟨hlast, hprev⟩
    have hreal' : ((lhomBaseCtOmega Language.arithmetic).onBoundedFormula φ).Realize
        Empty.elim xs := by rwa [LHom.realize_onBoundedFormula]
    obtain ⟨z, hz0, hz1, hrel⟩ := (hsat_dec s).mp ((hsat s hs).mpr hreal')
    refine ⟨evalNumeral M (ctCode φ₀), s, z, ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [hv_pair, hk1, realize_pairFormula_evalNumeral_paMinus (k + 1) c, ctCode_def]
    · rwa [hv_bk]
    · intro i hi
      obtain ⟨r, hr0, hrs⟩ := hprev i ((hv_lt _ s z i).mp hi)
      exact ⟨r, (hv_r0 _ s z i r).symm ▸ hr0, (hv_rs _ s z i r).symm ▸ hrs⟩
    · rwa [hv_z0]
    · rwa [hv_z1]
    · rwa [hv_rel]

/-- Standard arithmetic `ℕ` equipped with `ctOmegaNatStructure` models `ctOmegaISigma1Int`. -/
theorem nat_models_ctOmegaISigma1Int :
    @Theory.Model _ ℕ ctOmegaNatStructure ctOmegaISigma1Int := by
  let _ : (ctOmegaLanguage Language.arithmetic).Structure ℕ := ctOmegaNatStructure
  have _ : LHom.IsExpansionOn (lhomBaseCtOmega Language.arithmetic) ℕ :=
    isExpansionOn_ctExtendStructure ℕ ctNatPred
  rw [ctOmegaISigma1Int_def, ctOmegaTheory_def, Theory.model_union_iff, Theory.model_union_iff]
  refine ⟨⟨(LHom.onTheory_model (lhomBaseCtOmega Language.arithmetic) iSigma1Theory).mpr
      inferInstance, nat_models_ctOmegaAxioms⟩,
    Theory.model_singleton_iff.mpr ?_⟩
  rw [internalInductionSentence_def, Sentence.realize_alls]
  intro xs
  have hreal_v : ∀ {k : ℕ} (ψ : (ctOmegaLanguage Language.arithmetic).BoundedFormula Empty k)
      (v : Empty → ℕ) (ys : Fin k → ℕ), ψ.Realize v ys = ψ.Realize Empty.elim ys :=
    fun ψ v ys ↦ congrArg (fun f ↦ ψ.Realize f ys) (funext fun a ↦ a.elim)
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    realize_substBound]
  rintro ⟨h0, hstep⟩ x
  induction x with
  | zero =>
    have hsub0 : (fun i : Fin 4 ↦ Term.realize (Sum.elim Empty.elim xs)
        (![&0, &1, &2, (lhomBaseCtOmega Language.arithmetic).onTerm
          (0 : Language.arithmetic.Term (Empty ⊕ Fin 3))] i)) = Fin.snoc xs 0 :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hreal_v] at h0 ⊢; rwa [hsub0] at h0
  | succ y ih =>
    have hsub1 : (fun i : Fin 4 ↦ Term.realize (Sum.elim Empty.elim (Fin.snoc xs y))
        (![&0, &1, &2, (lhomBaseCtOmega Language.arithmetic).onTerm
          ((&3 : Language.arithmetic.Term (Empty ⊕ Fin 4)) + 1)] i)) =
        Fin.snoc xs (y + 1) :=
      funext fun i ↦ by fin_cases i <;> rfl
    have ih' := hstep y (by rwa [hreal_v])
    rw [hreal_v, hsub1] at ih'; rwa [hreal_v]

/-- `ctOmegaISigma1Int` is satisfiable, witnessed by `ℕ` with `ctOmegaNatStructure`. -/
theorem ctOmegaISigma1Int_isSatisfiable : ctOmegaISigma1Int.IsSatisfiable := by
  let _ : (ctOmegaLanguage Language.arithmetic).Structure ℕ := ctOmegaNatStructure
  have _ : ℕ ⊨ ctOmegaISigma1Int := nat_models_ctOmegaISigma1Int
  exact ⟨Theory.ModelType.of ctOmegaISigma1Int ℕ⟩

/-- **$\mathsf{PA}$-Recovery**: every sentence of `peanoTheory` translated along
`lhomBaseCtOmega Language.arithmetic` is entailed by `ctOmegaISigma1Int`. -/
theorem ctOmegaISigma1Int_entails_peanoTheory :
    ∀ σ ∈ peanoTheory,
      ctOmegaISigma1Int ⊨ᵇ (lhomBaseCtOmega Language.arithmetic).onSentence σ := by
  intro σ hσ
  rw [Theory.models_sentence_iff]; intro M
  let _ : Language.arithmetic.Structure M := (lhomBaseCtOmega Language.arithmetic).reduct M
  have _ := isExpansionOn_reduct_lhomBaseCtOmega M
  have hct : M ⊨ ctOmegaTheory iSigma1Theory
      (SyntacticInterpretation.id Language.arithmetic) ctNatBeta :=
    (inferInstance : M ⊨ ctOmegaISigma1Int).mono Set.subset_union_left
  have _ : M ⊨ iSigma1Theory := (LHom.onTheory_model (lhomBaseCtOmega Language.arithmetic)
    iSigma1Theory).mp (hct.mono Set.subset_union_left)
  rcases hσ with hpa | ⟨k, φ, rfl⟩
  · rw [LHom.realize_onSentence]
    exact Theory.realize_sentence_of_mem iSigma1Theory (paMinusTheory_subset_iSigma1Theory hpa)
  · let _ : CommSemiring M := commSemiringOfPaMinus M
    let _ : LinearOrder M := linearOrderOfPaMinus M
    let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
    let _ : Nonempty M := ⟨(0 : M)⟩
    rw [LHom.realize_onSentence, realize_inductionSentence]; intro u ⟨h0, hstep⟩ x
    obtain ⟨s₀, hs₀⟩ := exists_seqCode_ctSeqAtNumeral
      (T := ctOmegaTheory iSigma1Theory (SyntacticInterpretation.id Language.arithmetic) ctNatBeta)
      isSequentialVia_iSigma1Theory.ctOmegaTheory u
    have hs₀' : ∀ i : Fin k, betaFormula.Realize Empty.elim ![s₀, evalNumeral M i.1, u i] :=
      fun i ↦ (realize_ctSeqAtNumeral_iSigma1_iff i.1 (u i) s₀).mp (hs₀ i)
    let c := encodeBoundedFormula ((lhomBaseCtStage Language.arithmetic 0).onBoundedFormula φ)
    have hvec : ∀ y : M, Fin.snoc ![evalNumeral M k, evalNumeral M c, s₀] y =
        ![evalNumeral M k, evalNumeral M c, s₀, y] := fun y ↦
      funext fun i ↦ by fin_cases i <;> rfl
    have hind := Theory.realize_sentence_of_mem ctOmegaISigma1Int
      (mem_ctOmegaISigma1Int_iff.mpr (Or.inr rfl)) (M := M)
    rw [internalInductionSentence_def, Sentence.realize_alls] at hind
    have hind' := hind ![evalNumeral M k, evalNumeral M c, s₀]
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, realize_substBound] at hind'
    rw [← LHom.realize_onBoundedFormula (lhomBaseCtOmega Language.arithmetic)]
    have hreal_v : ∀ {m : ℕ} (ψ : (ctOmegaLanguage Language.arithmetic).BoundedFormula Empty m)
        (v : Empty → M) (ys : Fin m → M), ψ.Realize v ys = ψ.Realize Empty.elim ys :=
      fun ψ v ys ↦ congrArg (fun f ↦ ψ.Realize f ys) (funext fun a ↦ a.elim)
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    rw [hreal_v]
    refine (realize_internalHoldsAt_iff φ u s₀ hs₀' x).mp ?_
    rw [← hvec x]
    refine (hreal_v internalHoldsAt _ _).mp (hind' ⟨?_, ?_⟩ x)
    · have hsub0 : (fun i : Fin 4 ↦ Term.realize (Sum.elim Empty.elim
          ![evalNumeral M k, evalNumeral M c, s₀])
          (![&0, &1, &2, (lhomBaseCtOmega Language.arithmetic).onTerm
            (0 : Language.arithmetic.Term (Empty ⊕ Fin 3))] i)) =
          ![evalNumeral M k, evalNumeral M c, s₀, 0] :=
        funext fun i ↦ by fin_cases i <;> first | rfl |
          (change Term.realize _ ((lhomBaseCtOmega Language.arithmetic).onTerm
              (0 : Language.arithmetic.Term (Empty ⊕ Fin 3))) = 0
           rw [LHom.realize_onTerm, realize_zero])
      rw [hreal_v, hsub0]
      refine (realize_internalHoldsAt_iff φ u s₀ hs₀' 0).mpr ?_
      rw [LHom.realize_onBoundedFormula, ← hemp]
      exact h0
    · intro y hy
      have hy' : ((lhomBaseCtOmega Language.arithmetic).onBoundedFormula φ).Realize Empty.elim
          (Fin.snoc u y) :=
        (realize_internalHoldsAt_iff φ u s₀ hs₀' y).mp (by rwa [← hvec y, ← hreal_v])
      have hsub1 : (fun i : Fin 4 ↦ Term.realize (Sum.elim Empty.elim
          (Fin.snoc ![evalNumeral M k, evalNumeral M c, s₀] y))
          (![&0, &1, &2, (lhomBaseCtOmega Language.arithmetic).onTerm
            ((&3 : Language.arithmetic.Term (Empty ⊕ Fin 4)) + 1)] i)) =
          ![evalNumeral M k, evalNumeral M c, s₀, y + 1] :=
        funext fun i ↦ by fin_cases i <;> first | rfl |
          (change Term.realize _ ((lhomBaseCtOmega Language.arithmetic).onTerm
              ((&3 : Language.arithmetic.Term (Empty ⊕ Fin 4)) + 1)) = y + 1
           rw [LHom.realize_onTerm, realize_add, realize_one]
           change (Fin.snoc (α := fun _ ↦ M) ![evalNumeral M k, evalNumeral M c, s₀] y)
             (Fin.last 3) + 1 = y + 1; rw [Fin.snoc_last])
      rw [hreal_v, hsub1]
      refine (realize_internalHoldsAt_iff φ u s₀ hs₀' (y + 1)).mpr ?_
      rw [LHom.realize_onBoundedFormula, ← hemp]
      exact hstep y (by
        rwa [hemp, ← LHom.realize_onBoundedFormula (lhomBaseCtOmega Language.arithmetic)])

/-- Positive `[Nontrivial]` witness: `ℕ` with `ctOmegaNatStructure` models `ctOmegaISigma1Int`,
and `ctOmegaLanguage Language.arithmetic` has infinitely many relation symbols. -/
theorem exists_nontrivial_complete_bounded_ctOmegaISigma1Int_extension :
    ∃ (S : (ctOmegaLanguage Language.arithmetic).Structure ℕ)
      (V A_V : (ctOmegaLanguage Language.arithmetic).Theory) (d : ℕ),
      Nontrivial ℕ ∧
      Infinite (Σ k, (ctOmegaLanguage Language.arithmetic).Relations k) ∧
      @Theory.Model _ ℕ S V ∧ ctOmegaISigma1Int ⊆ V ∧ V.IsComplete ∧
      (∀ σ ∈ A_V, σ.IsArithSigma d) ∧ A_V.IsComplete ∧
      (∀ σ : (ctOmegaLanguage Language.arithmetic).Sentence, (A_V ⊨ᵇ σ) ↔ (V ⊨ᵇ σ)) := by
  let _ : (ctOmegaLanguage Language.arithmetic).Structure ℕ := ctOmegaNatStructure
  let V := (ctOmegaLanguage Language.arithmetic).completeTheory ℕ
  have hsub : ctOmegaISigma1Int ⊆ V := fun σ hσ ↦ Language.mem_completeTheory.mpr
    (@Theory.realize_sentence_of_mem _ ℕ _ _ nat_models_ctOmegaISigma1Int σ hσ)
  obtain ⟨d, A_V, hd, hequiv, _, hcompA⟩ :=
    exists_bounded_axiomatization_of_isComplete_ctOmegaISigma1Int
      fun _ hψ ↦ Theory.models_sentence_of_mem (hsub hψ)
  exact ⟨ctOmegaNatStructure, V, A_V, d, inferInstance, infinite_relations_ctOmegaLanguage _,
    inferInstance, hsub, Language.completeTheory.isComplete _ ℕ, hd,
    hcompA (Language.completeTheory.isComplete _ ℕ), hequiv⟩

/-- Negative `[Nontrivial]` witness on `ℕ`: equipping `ℕ` with everywhere-false truth
predicates `fun _ _ ↦ False` satisfies `(lhomBaseCtOmega Language.arithmetic).onTheory peanoTheory`
but refutes `ctOmegaISigma1Int`. -/
theorem exists_nontrivial_not_models_ctOmegaISigma1Int_falsePred :
    ∃ S : (ctOmegaLanguage Language.arithmetic).Structure ℕ,
      Nontrivial ℕ ∧
      @Theory.Model _ ℕ S ((lhomBaseCtOmega Language.arithmetic).onTheory peanoTheory) ∧
      ¬ @Theory.Model _ ℕ S ctOmegaISigma1Int := by
  let S : (ctOmegaLanguage Language.arithmetic).Structure ℕ :=
    ctExtendStructure (L := Language.arithmetic) ℕ fun _ _ ↦ False
  let _ : (ctOmegaLanguage Language.arithmetic).Structure ℕ := S
  have _ : LHom.IsExpansionOn (lhomBaseCtOmega Language.arithmetic) ℕ :=
    isExpansionOn_ctExtendStructure ℕ (fun _ _ ↦ False)
  refine ⟨S, inferInstance,
    (LHom.onTheory_model (lhomBaseCtOmega Language.arithmetic) peanoTheory).mpr inferInstance,
    fun hMod ↦ ?_⟩
  let zTerm : (ctStageLanguage Language.arithmetic 0).Term (Empty ⊕ Fin 0) :=
    (lhomBaseCtStage Language.arithmetic 0).onTerm 0
  have hmem : IsCtOmegaAxiom (SyntacticInterpretation.id Language.arithmetic) ctNatBeta _ :=
    IsCtOmegaAxiom.equal (L := Language.arithmetic)
      (I := SyntacticInterpretation.id Language.arithmetic) (β := ctNatBeta) 0 0 zTerm zTerm
  have hax := @Theory.realize_sentence_of_mem _ ℕ S _ hMod _
    (mem_ctOmegaISigma1Int_iff.mpr
      (Or.inl (mem_ctOmegaTheory_iff.mpr (Or.inr (mem_ctOmegaAxioms_iff.mpr hmem)))))
  simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
    BoundedFormula.realize_listInf, List.mem_ofFn, BoundedFormula.realize_iff] at hax
  have hrhs : ((((lhomCtStage Language.arithmetic 0).onBoundedFormula
      (zTerm =' zTerm)).castLE (Nat.le_succ 0))).Realize default (![0] : Fin 1 → ℕ) := rfl
  have h0 := (hax ![0] fun _ h ↦ absurd h (by rintro ⟨i, _⟩; exact i.elim0)).mpr hrhs
  have hreal_v : ∀ {k : ℕ} (ψ : (ctOmegaLanguage Language.arithmetic).BoundedFormula Empty k)
      (v : Empty → ℕ) (xs : Fin k → ℕ), ψ.Realize v xs = ψ.Realize Empty.elim xs :=
    fun ψ v xs ↦ congrArg (fun f ↦ ψ.Realize f xs) (funext fun a ↦ a.elim)
  rw [hreal_v] at h0
  simp only [realize_substBound] at h0
  rw [show (fun i : Fin 1 ↦ _) = ![0] from funext fun i ↦ by fin_cases i; rfl] at h0
  rw [realize_ctSatAtFormula_iff 0 _ 0] at h0
  obtain ⟨_, _, hF⟩ := h0
  exact hF

/-- Negative `[Nontrivial]` witness on `NonnegIntPoly`: for every truth-predicate interpretation
`P`, `ctExtendStructure NonnegIntPoly P` models `(lhomBaseCtOmega Language.arithmetic).onTheory
paMinusTheory` but refutes `ctOmegaISigma1Int`. -/
theorem nonnegIntPoly_not_models_ctOmegaISigma1Int (P : ℕ → NonnegIntPoly → Prop) :
    Nontrivial NonnegIntPoly ∧
      @Theory.Model _ NonnegIntPoly (ctExtendStructure NonnegIntPoly P)
        ((lhomBaseCtOmega Language.arithmetic).onTheory paMinusTheory) ∧
      ¬ @Theory.Model _ NonnegIntPoly (ctExtendStructure NonnegIntPoly P) ctOmegaISigma1Int := by
  let _ : (ctOmegaLanguage Language.arithmetic).Structure NonnegIntPoly :=
    ctExtendStructure NonnegIntPoly P
  have _ : LHom.IsExpansionOn (lhomBaseCtOmega Language.arithmetic) NonnegIntPoly :=
    isExpansionOn_ctExtendStructure NonnegIntPoly P
  refine ⟨inferInstance,
    (LHom.onTheory_model (lhomBaseCtOmega Language.arithmetic) paMinusTheory).mpr inferInstance,
    fun hMod ↦ NonnegIntPoly.not_models_iSigma1Theory ?_⟩
  exact (LHom.onTheory_model (lhomBaseCtOmega Language.arithmetic) iSigma1Theory).mp
    (hMod.mono (Set.subset_union_left.trans Set.subset_union_left))

end RealizationAndWitnesses

end FirstOrder.Language
