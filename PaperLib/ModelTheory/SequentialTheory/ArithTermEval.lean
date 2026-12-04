module

public import PaperLib.ModelTheory.SequentialTheory.ArithExpCoding

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import TauCeti.ModelTheory.Semantics

/-!
# Bounded Term Evaluation in $\mathrm{I}\Delta_0 + \mathsf{Exp}$

This module defines internal bounded term evaluation (`bdTermTableStepFormula`,
`bdTermTableFormula`, `bdTermEvalFormula`, `arithTermEvalFormula`) for `Language.arithmetic`
terms inside compatible models of `FirstOrder.Arithmetic.iDelta0ExpTheory`, and proves
compositionality (`realize_arithTermEvalFormula_iff`).

## Main declarations

- `FirstOrder.Arithmetic.binOpTermBranch`, `FirstOrder.Arithmetic.bdTermTableStepFormula`,
  `FirstOrder.Arithmetic.bdTermTableFormula`, `FirstOrder.Arithmetic.bdTermEvalFormula`:
  bounded $\Delta_0$ term-evaluation table formulas.
- `FirstOrder.Arithmetic.arithTermEvalFormula`,
  `FirstOrder.Arithmetic.realize_arithTermEvalFormula_iff`:
  uniform $\Sigma_1$ term evaluation over `IsArithEnv` environments.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language Structure BoundedFormula

section TermEval

/-- Binary-operator branch helper for `bdTermTableStepFormula` (`&0..&12 = c, d, E, k, m_env,
code_env, m_t, L_t, code_t, j, entry, tc, val`). -/
def binOpTermBranch (isMul : Bool) : Language.arithmetic.BoundedFormula Empty 13 :=
  bdExLe (&9) (Term.lt (L := Language.arithmetic) (&13) (&9) ⊓
    bdExLe (&9) (Term.lt (L := Language.arithmetic) (&14) (&9) ⊓
      bdExLe (&0) (bdExLe (&0) (
        bdSeqAtFormula.substBound ![&0, &1, &2, &6, &8, &13, &15] ⊓
        bdSeqAtFormula.substBound ![&0, &1, &2, &6, &8, &14, &16] ⊓
        bdExLe (&15) (bdExLe (&15) (bdExLe (&16) (bdExLe (&16) (
          pairFormula.substBound ![&17, &18, &15] ⊓
          pairFormula.substBound ![&19, &20, &16] ⊓
          (if isMul then
            isMulCodeArithFormula.substBound ![&11, &17, &19] ⊓ (&12 =' (&18 * &20))
           else
            isAddCodeArithFormula.substBound ![&11, &17, &19] ⊓ (&12 =' (&18 + &20)))))))))))

theorem binOpTermBranch_def (isMul : Bool) :
    binOpTermBranch isMul =
      bdExLe (&9) (Term.lt (L := Language.arithmetic) (&13) (&9) ⊓
        bdExLe (&9) (Term.lt (L := Language.arithmetic) (&14) (&9) ⊓
          bdExLe (&0) (bdExLe (&0) (
            bdSeqAtFormula.substBound ![&0, &1, &2, &6, &8, &13, &15] ⊓
            bdSeqAtFormula.substBound ![&0, &1, &2, &6, &8, &14, &16] ⊓
            bdExLe (&15) (bdExLe (&15) (bdExLe (&16) (bdExLe (&16) (
              pairFormula.substBound ![&17, &18, &15] ⊓
              pairFormula.substBound ![&19, &20, &16] ⊓
              (if isMul then
                isMulCodeArithFormula.substBound ![&11, &17, &19] ⊓ (&12 =' (&18 * &20))
               else
                isAddCodeArithFormula.substBound ![&11, &17, &19] ⊓
                  (&12 =' (&18 + &20))))))))))) :=
  rfl

/-- `binOpTermBranch isMul` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_binOpTermBranch (isMul : Bool) :
    (binOpTermBranch isMul).IsOrderDelta0 := by
  dsimp only [binOpTermBranch]
  refine .bdExLe _ ((isOrderDelta0_term_lt_M _ _).inf (.bdExLe _ ((isOrderDelta0_term_lt_M _ _).inf
    (.bdExLe _ (.bdExLe _ (((isOrderDelta0_bdSeqAtFormula.substBound _).inf
      (isOrderDelta0_bdSeqAtFormula.substBound _)).inf (.bdExLe _ (.bdExLe _ (.bdExLe _
        (.bdExLe _ (((isOrderDelta0_pairFormula.substBound _).inf
          (isOrderDelta0_pairFormula.substBound _)).inf ?_)))))))))))
  cases isMul
  · exact (isOrderDelta0_isAddCodeArithFormula.substBound _).inf (isOrderDelta0_bdEqual_M _ _)
  · exact (isOrderDelta0_isMulCodeArithFormula.substBound _).inf (isOrderDelta0_bdEqual_M _ _)

/-- $\Delta_0$-formula `bdTermTableStepFormula` (`&0..&9 = c, d, E, k, m_env, code_env, m_t, L_t,
code_t, j`) checking that entry `j` of `code_t` is a valid `(tc, val)` pair. -/
def bdTermTableStepFormula : Language.arithmetic.BoundedFormula Empty 10 :=
  bdExLe (&0) (bdExLe (&10) (bdExLe (&10) (
    bdSeqAtFormula.substBound ![&0, &1, &2, &6, &8, &9, &10] ⊓
    pairFormula.substBound ![&11, &12, &10] ⊓ (
      bdExLe (&3) (Term.lt (L := Language.arithmetic) (&13) (&3) ⊓
        isVarCodeArithFormula.substBound ![&11, &13] ⊓
        bdSeqAtFormula.substBound ![&0, &1, &2, &4, &5, &13, &12]) ⊔
      (isZeroCodeArithFormula.substBound ![&11] ⊓ (&12 =' 0)) ⊔
      (isOneCodeArithFormula.substBound ![&11] ⊓ (&12 =' 1)) ⊔
      binOpTermBranch false ⊔ binOpTermBranch true))))

theorem bdTermTableStepFormula_def :
    bdTermTableStepFormula =
      bdExLe (&0) (bdExLe (&10) (bdExLe (&10) (
        bdSeqAtFormula.substBound ![&0, &1, &2, &6, &8, &9, &10] ⊓
        pairFormula.substBound ![&11, &12, &10] ⊓ (
          bdExLe (&3) (Term.lt (L := Language.arithmetic) (&13) (&3) ⊓
            isVarCodeArithFormula.substBound ![&11, &13] ⊓
            bdSeqAtFormula.substBound ![&0, &1, &2, &4, &5, &13, &12]) ⊔
          (isZeroCodeArithFormula.substBound ![&11] ⊓ (&12 =' 0)) ⊔
          (isOneCodeArithFormula.substBound ![&11] ⊓ (&12 =' 1)) ⊔
          binOpTermBranch false ⊔ binOpTermBranch true)))) :=
  rfl

/-- `bdTermTableStepFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_bdTermTableStepFormula : bdTermTableStepFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _
    (((isOrderDelta0_bdSeqAtFormula.substBound _).inf (isOrderDelta0_pairFormula.substBound _)).inf
    (((((IsOrderDelta0.bdExLe _ (((isOrderDelta0_term_lt_M _ _).inf
      (isOrderDelta0_isVarCodeArithFormula.substBound _)).inf
      (isOrderDelta0_bdSeqAtFormula.substBound _))).sup
    ((isOrderDelta0_isZeroCodeArithFormula.substBound _).inf (isOrderDelta0_bdEqual_M _ _))).sup
    ((isOrderDelta0_isOneCodeArithFormula.substBound _).inf (isOrderDelta0_bdEqual_M _ _))).sup
    (isOrderDelta0_binOpTermBranch false)).sup (isOrderDelta0_binOpTermBranch true)))))

/-- $\Delta_0$-formula `bdTermTableFormula` (`&0..&8 = c, d, E, k, m_env, code_env, m_t, L_t,
code_t`) checking `bdTermTableStepFormula` for all `j < L_t`. -/
def bdTermTableFormula : Language.arithmetic.BoundedFormula Empty 9 :=
  bdAllLe (&7) (Term.lt (L := Language.arithmetic) (&9) (&7) ⟹ bdTermTableStepFormula)

theorem bdTermTableFormula_def :
    bdTermTableFormula =
      bdAllLe (&7) (Term.lt (L := Language.arithmetic) (&9) (&7) ⟹ bdTermTableStepFormula) :=
  rfl

/-- `bdTermTableFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_bdTermTableFormula : bdTermTableFormula.IsOrderDelta0 :=
  .bdAllLe _ ((isOrderDelta0_term_lt_M _ _).imp isOrderDelta0_bdTermTableStepFormula)

/-- $\Delta_0$-formula `bdTermEvalFormula` (`&0..&7 = c, d, E, k, m_env, code_env, tc, val`)
asserting existence of a bounded term-evaluation table evaluating `tc` to `val`. -/
def bdTermEvalFormula : Language.arithmetic.BoundedFormula Empty 8 :=
  bdExLe (&2) (bdExLe (&2) (bdExLe (&0) (bdExLe (&9) (bdExLe (&0) (
    Term.lt (L := Language.arithmetic) (&11) (&9) ⊓
    bdTermTableFormula.substBound ![&0, &1, &2, &3, &4, &5, &8, &9, &10] ⊓
    bdSeqAtFormula.substBound ![&0, &1, &2, &8, &10, &11, &12] ⊓
    pairFormula.substBound ![&6, &7, &12])))))

theorem bdTermEvalFormula_def :
    bdTermEvalFormula =
      bdExLe (&2) (bdExLe (&2) (bdExLe (&0) (bdExLe (&9) (bdExLe (&0) (
        Term.lt (L := Language.arithmetic) (&11) (&9) ⊓
        bdTermTableFormula.substBound ![&0, &1, &2, &3, &4, &5, &8, &9, &10] ⊓
        bdSeqAtFormula.substBound ![&0, &1, &2, &8, &10, &11, &12] ⊓
        pairFormula.substBound ![&6, &7, &12]))))) :=
  rfl

/-- `bdTermEvalFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_bdTermEvalFormula : bdTermEvalFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ ((((isOrderDelta0_term_lt_M _ _).inf
    (isOrderDelta0_bdTermTableFormula.substBound _)).inf
    (isOrderDelta0_bdSeqAtFormula.substBound _)).inf (isOrderDelta0_pairFormula.substBound _))))))

/-- $\Sigma_1$-formula `arithTermEvalFormula` (`&0 = tc, &1 = e, &2 = val`) asserting that `tc`
evaluates to `val` under environment `e` inside models of `iDelta0ExpTheory`. -/
def arithTermEvalFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' (
    expWitnessFormula.substBound ![&5, &6, &3, &4] ⊓
    pairFormula.substBound ![&7, &10, &1] ⊓
    pairFormula.substBound ![&8, &9, &10] ⊓
    expGraphFormula.substBound ![&11 * &7, &13] ⊓
    Term.lt (L := Language.arithmetic) (&12) (&13) ⊓
    bdAllLe (&7) (Term.lt (L := Language.arithmetic) (&14) (&7) ⟹ bdExLe (&3) (
      bdSeqAtFormula.substBound ![&3, &4, &5, &8, &9, &14, &15] ⊓
      bdSeqAtFormula.substBound ![&3, &4, &5, &11, &12, &14, &15])) ⊓
    bdTermEvalFormula.substBound ![&3, &4, &5, &7, &11, &12, &0, &2])

theorem arithTermEvalFormula_def :
    arithTermEvalFormula =
      ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' (
        expWitnessFormula.substBound ![&5, &6, &3, &4] ⊓
        pairFormula.substBound ![&7, &10, &1] ⊓
        pairFormula.substBound ![&8, &9, &10] ⊓
        expGraphFormula.substBound ![&11 * &7, &13] ⊓
        Term.lt (L := Language.arithmetic) (&12) (&13) ⊓
        bdAllLe (&7) (Term.lt (L := Language.arithmetic) (&14) (&7) ⟹ bdExLe (&3) (
          bdSeqAtFormula.substBound ![&3, &4, &5, &8, &9, &14, &15] ⊓
          bdSeqAtFormula.substBound ![&3, &4, &5, &11, &12, &14, &15])) ⊓
        bdTermEvalFormula.substBound ![&3, &4, &5, &7, &11, &12, &0, &2]) :=
  rfl

private lemma realize_binOpTermBranch_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] (isMul : Bool)
    {c d E k m_env code_env m_t L_t code_t j entry tc val : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d]) :
    (binOpTermBranch isMul).Realize Empty.elim
        ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val] ↔
      ∃ j₁ < j, ∃ j₂ < j, ∃ e₁ ≤ c, ∃ e₂ ≤ c,
        (m_t ≤ E ∧ m_t * j₁ ≤ E ∧
          modM (divM code_t (pow2 (m_t * j₁))) (pow2 m_t) = e₁) ∧
        (m_t ≤ E ∧ m_t * j₂ ≤ E ∧
          modM (divM code_t (pow2 (m_t * j₂))) (pow2 m_t) = e₂) ∧
        ∃ tc₁ ≤ e₁, ∃ v₁ ≤ e₁, ∃ tc₂ ≤ e₂, ∃ v₂ ≤ e₂,
          pairFormula.Realize Empty.elim ![tc₁, v₁, e₁] ∧
          pairFormula.Realize Empty.elim ![tc₂, v₂, e₂] ∧
          (if isMul then
            isMulCodeArithFormula.Realize Empty.elim ![tc, tc₁, tc₂] ∧ val = v₁ * v₂
           else
            isAddCodeArithFormula.Realize Empty.elim ![tc, tc₁, tc₂] ∧
              val = v₁ + v₂) := by
  have hb_base : ∀ (j₁ j₂ e₁ e₂ : M),
      let v17 := ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val,
        j₁, j₂, e₁, e₂]
      (bdSeqAtFormula.substBound ![&0, &1, &2, &6, &8, &13, &15]).Realize Empty.elim v17 ∧
      (bdSeqAtFormula.substBound ![&0, &1, &2, &6, &8, &14, &16]).Realize Empty.elim v17 ↔
        (m_t ≤ E ∧ m_t * j₁ ≤ E ∧
          modM (divM code_t (pow2 (m_t * j₁))) (pow2 m_t) = e₁) ∧
        (m_t ≤ E ∧ m_t * j₂ ≤ E ∧
          modM (divM code_t (pow2 (m_t * j₂))) (pow2 m_t) = e₂) := by
    intro j₁ j₂ e₁ e₂
    have ha : (fun i : Fin 7 ↦ (![&0, &1, &2, &6, &8, &13, &15] i :
        Language.arithmetic.Term (Empty ⊕ Fin 17)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val,
            j₁, j₂, e₁, e₂])) = ![c, d, E, m_t, code_t, j₁, e₁] := by
      ext i; fin_cases i <;> rfl
    have hb : (fun i : Fin 7 ↦ (![&0, &1, &2, &6, &8, &14, &16] i :
        Language.arithmetic.Term (Empty ⊕ Fin 17)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val,
            j₁, j₂, e₁, e₂])) = ![c, d, E, m_t, code_t, j₂, e₂] := by
      ext i; fin_cases i <;> rfl
    dsimp only; rw [realize_substBound, ha, realize_bdSeqAtFormula_iff hw,
      realize_substBound, hb, realize_bdSeqAtFormula_iff hw]
  have hb_tail : ∀ (j₁ j₂ e₁ e₂ tc₁ v₁ tc₂ v₂ : M),
      let v21 := ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val,
        j₁, j₂, e₁, e₂, tc₁, v₁, tc₂, v₂]
      ((pairFormula.substBound ![&17, &18, &15]).Realize Empty.elim v21 ∧
       (pairFormula.substBound ![&19, &20, &16]).Realize Empty.elim v21) ∧
      ((if isMul then
          isMulCodeArithFormula.substBound ![&11, &17, &19] ⊓ (&12 =' (&18 * &20))
        else
          isAddCodeArithFormula.substBound ![&11, &17, &19] ⊓ (&12 =' (&18 + &20))).Realize
          Empty.elim v21) ↔
        pairFormula.Realize Empty.elim ![tc₁, v₁, e₁] ∧
        pairFormula.Realize Empty.elim ![tc₂, v₂, e₂] ∧
        (if isMul then
          isMulCodeArithFormula.Realize Empty.elim ![tc, tc₁, tc₂] ∧ val = v₁ * v₂
         else
          isAddCodeArithFormula.Realize Empty.elim ![tc, tc₁, tc₂] ∧ val = v₁ + v₂) := by
    intro j₁ j₂ e₁ e₂ tc₁ v₁ tc₂ v₂
    have hp1 : (fun i : Fin 3 ↦ (![&17, &18, &15] i :
        Language.arithmetic.Term (Empty ⊕ Fin 21)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val,
            j₁, j₂, e₁, e₂, tc₁, v₁, tc₂, v₂])) = ![tc₁, v₁, e₁] := by
      ext i; fin_cases i <;> rfl
    have hp2 : (fun i : Fin 3 ↦ (![&19, &20, &16] i :
        Language.arithmetic.Term (Empty ⊕ Fin 21)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val,
            j₁, j₂, e₁, e₂, tc₁, v₁, tc₂, v₂])) = ![tc₂, v₂, e₂] := by
      ext i; fin_cases i <;> rfl
    have hpc : (fun i : Fin 3 ↦ (![&11, &17, &19] i :
        Language.arithmetic.Term (Empty ⊕ Fin 21)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val,
            j₁, j₂, e₁, e₂, tc₁, v₁, tc₂, v₂])) = ![tc, tc₁, tc₂] := by
      ext i; fin_cases i <;> rfl
    dsimp only; rw [realize_substBound, hp1, realize_substBound, hp2, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    cases isMul <;> simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_inf,
      realize_substBound, hpc, BoundedFormula.realize_bdEqual, realize_add, realize_mul,
      realize_bvar_M] <;> rfl
  simp only [binOpTermBranch, realize_bdExLe, BoundedFormula.realize_inf, Term.realize_lt,
    realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  refine ⟨fun ⟨j₁, _, hj₁, j₂, _, hj₂, e₁, he₁, e₂, he₂, hseq,
      tc₁, htc1, v₁, hv1, tc₂, htc2, v₂, hv2, htail⟩ ↦ ?_,
    fun ⟨j₁, hj₁, j₂, hj₂, e₁, he₁, e₂, he₂, ha, hb,
      tc₁, htc1, v₁, hv1, tc₂, htc2, v₂, hv2, hp1, hp2, hspec⟩ ↦ ?_⟩
  · obtain ⟨ha, hb⟩ := (hb_base j₁ j₂ e₁ e₂).mp hseq
    obtain ⟨hp1, hp2, hspec⟩ := (hb_tail j₁ j₂ e₁ e₂ tc₁ v₁ tc₂ v₂).mp htail
    exact ⟨j₁, hj₁, j₂, hj₂, e₁, he₁, e₂, he₂, ha, hb,
      tc₁, htc1, v₁, hv1, tc₂, htc2, v₂, hv2, hp1, hp2, hspec⟩
  · exact ⟨j₁, hj₁.le, hj₁, j₂, hj₂.le, hj₂, e₁, he₁, e₂, he₂,
      (hb_base j₁ j₂ e₁ e₂).mpr ⟨ha, hb⟩, tc₁, htc1, v₁, hv1,
      tc₂, htc2, v₂, hv2,
      (hb_tail j₁ j₂ e₁ e₂ tc₁ v₁ tc₂ v₂).mpr ⟨hp1, hp2, hspec⟩⟩

private lemma realize_bdTermTableStepFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E k m_env code_env m_t L_t code_t j : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d]) :
    bdTermTableStepFormula.Realize Empty.elim
        ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j] ↔
      ∃ entry ≤ c, ∃ tc ≤ entry, ∃ val ≤ entry,
        (m_t ≤ E ∧ m_t * j ≤ E ∧ modM (divM code_t (pow2 (m_t * j))) (pow2 m_t) = entry) ∧
        pairFormula.Realize Empty.elim ![tc, val, entry] ∧
        ((∃ i < k, isVarCodeArithFormula.Realize Empty.elim ![tc, i] ∧
            m_env ≤ E ∧ m_env * i ≤ E ∧
            modM (divM code_env (pow2 (m_env * i))) (pow2 m_env) = val) ∨
         (isZeroCodeArithFormula.Realize Empty.elim ![tc] ∧ val = 0) ∨
         (isOneCodeArithFormula.Realize Empty.elim ![tc] ∧ val = 1) ∨
         (binOpTermBranch false).Realize Empty.elim
            ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val] ∨
         (binOpTermBranch true).Realize Empty.elim
            ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val]) := by
  have hhead : ∀ entry tc val : M,
      (bdSeqAtFormula.substBound ![&0, &1, &2, &6, &8, &9, &10]).Realize Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val] ∧
      (pairFormula.substBound ![&11, &12, &10]).Realize Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val] ↔
        (m_t ≤ E ∧ m_t * j ≤ E ∧ modM (divM code_t (pow2 (m_t * j))) (pow2 m_t) = entry) ∧
        pairFormula.Realize Empty.elim ![tc, val, entry] := by
    intro entry tc val
    have h1 : (fun i : Fin 7 ↦ (![&0, &1, &2, &6, &8, &9, &10] i :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val])) =
        ![c, d, E, m_t, code_t, j, entry] := by ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 3 ↦ (![&11, &12, &10] i :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val])) =
        ![tc, val, entry] := by ext i; fin_cases i <;> rfl
    rw [realize_substBound, h1, realize_bdSeqAtFormula_iff hw, realize_substBound, h2]
  have hvar : ∀ entry tc val i : M,
      (isVarCodeArithFormula.substBound ![&11, &13]).Realize Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val, i] ∧
      (bdSeqAtFormula.substBound ![&0, &1, &2, &4, &5, &13, &12]).Realize Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val, i] ↔
        isVarCodeArithFormula.Realize Empty.elim ![tc, i] ∧
        (m_env ≤ E ∧ m_env * i ≤ E ∧
          modM (divM code_env (pow2 (m_env * i))) (pow2 m_env) = val) := by
    intro entry tc val i
    have h1 : (fun r : Fin 2 ↦ (![&11, &13] r :
        Language.arithmetic.Term (Empty ⊕ Fin 14)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val, i])) =
        ![tc, i] := by ext r; fin_cases r <;> rfl
    have h2 : (fun r : Fin 7 ↦ (![&0, &1, &2, &4, &5, &13, &12] r :
        Language.arithmetic.Term (Empty ⊕ Fin 14)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val, i])) =
        ![c, d, E, m_env, code_env, i, val] := by ext r; fin_cases r <;> rfl
    rw [realize_substBound, h1, realize_substBound, h2, realize_bdSeqAtFormula_iff hw]
  have hz1 : ∀ (φ : Language.arithmetic.BoundedFormula Empty 1) (entry tc val : M),
      (φ.substBound ![&11]).Realize Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val] ↔
        φ.Realize Empty.elim ![tc] := fun φ entry tc val ↦ by
    rw [realize_substBound]
    have h : (fun r : Fin 1 ↦ (![&11] r :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j, entry, tc, val])) = ![tc] := by
      ext r; fin_cases r; rfl
    rw [h]
  simp only [bdTermTableStepFormula, realize_bdExLe, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_lt,
    realize_zero, realize_one, realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  refine exists_congr fun entry ↦ and_congr_right fun _ ↦
    exists_congr fun tc ↦ and_congr_right fun _ ↦
    exists_congr fun val ↦ and_congr_right fun _ ↦ ?_
  rw [hhead, hz1 isZeroCodeArithFormula, hz1 isOneCodeArithFormula, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [or_assoc, or_assoc, or_assoc]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨i, _, ⟨hi, hvc⟩, hse⟩
    obtain ⟨hvc', hse'⟩ := (hvar entry tc val i).mp ⟨hvc, hse⟩
    exact ⟨i, hi, hvc', hse'⟩
  · rintro ⟨i, hi, hvc, hse⟩
    obtain ⟨hvc', hse'⟩ := (hvar entry tc val i).mpr ⟨hvc, hse⟩
    exact ⟨i, hi.le, ⟨hi, hvc'⟩, hse'⟩

lemma realize_bdTermTableFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M]
    {c d E k m_env code_env m_t L_t code_t : M} :
    bdTermTableFormula.Realize Empty.elim ![c, d, E, k, m_env, code_env, m_t, L_t, code_t] ↔
      ∀ j < L_t, bdTermTableStepFormula.Realize Empty.elim
        ![c, d, E, k, m_env, code_env, m_t, L_t, code_t, j] := by
  simp only [bdTermTableFormula, realize_bdAllLe, BoundedFormula.realize_imp, Term.realize_lt,
    realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  exact ⟨fun h j hj ↦ h j hj.le hj, fun h j _ hj ↦ h j hj⟩

/-- Realization of `bdTermEvalFormula` relative to an `expWitnessFormula` witness `(c, d)`
for `E`. -/
theorem realize_bdTermEvalFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E k m_env code_env tc val : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d]) :
    bdTermEvalFormula.Realize Empty.elim ![c, d, E, k, m_env, code_env, tc, val] ↔
      ∃ m_t ≤ E, ∃ L_t ≤ E, ∃ code_t ≤ c, ∃ j < L_t, ∃ entry ≤ c,
        bdTermTableFormula.Realize Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t] ∧
        (m_t ≤ E ∧ m_t * j ≤ E ∧ modM (divM code_t (pow2 (m_t * j))) (pow2 m_t) = entry) ∧
        pairFormula.Realize Empty.elim ![tc, val, entry] := by
  have hbody : ∀ m_t L_t code_t j entry : M,
      (bdTermTableFormula.substBound ![&0, &1, &2, &3, &4, &5, &8, &9, &10]).Realize Empty.elim
          ![c, d, E, k, m_env, code_env, tc, val, m_t, L_t, code_t, j, entry] ∧
      (bdSeqAtFormula.substBound ![&0, &1, &2, &8, &10, &11, &12]).Realize Empty.elim
          ![c, d, E, k, m_env, code_env, tc, val, m_t, L_t, code_t, j, entry] ∧
      (pairFormula.substBound ![&6, &7, &12]).Realize Empty.elim
          ![c, d, E, k, m_env, code_env, tc, val, m_t, L_t, code_t, j, entry] ↔
        bdTermTableFormula.Realize Empty.elim
          ![c, d, E, k, m_env, code_env, m_t, L_t, code_t] ∧
        (m_t ≤ E ∧ m_t * j ≤ E ∧ modM (divM code_t (pow2 (m_t * j))) (pow2 m_t) = entry) ∧
        pairFormula.Realize Empty.elim ![tc, val, entry] := by
    intro m_t L_t code_t j entry
    have h1 : (fun i : Fin 9 ↦ (![&0, &1, &2, &3, &4, &5, &8, &9, &10] i :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, tc, val, m_t, L_t, code_t, j, entry])) =
        ![c, d, E, k, m_env, code_env, m_t, L_t, code_t] := by ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 7 ↦ (![&0, &1, &2, &8, &10, &11, &12] i :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, tc, val, m_t, L_t, code_t, j, entry])) =
        ![c, d, E, m_t, code_t, j, entry] := by ext i; fin_cases i <;> rfl
    have h3 : (fun i : Fin 3 ↦ (![&6, &7, &12] i :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim
          ![c, d, E, k, m_env, code_env, tc, val, m_t, L_t, code_t, j, entry])) =
        ![tc, val, entry] := by ext i; fin_cases i <;> rfl
    rw [realize_substBound, h1, realize_substBound, h2, realize_bdSeqAtFormula_iff hw,
      realize_substBound, h3]
  simp only [bdTermEvalFormula, realize_bdExLe, BoundedFormula.realize_inf, Term.realize_lt,
    realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  refine ⟨fun ⟨m_t, hm_t, L_t, hL_t, code_t, hcode_t, j, _, entry, hentry,
      ⟨⟨⟨hj, htab⟩, hseq⟩, hp⟩⟩ ↦ ?_,
    fun ⟨m_t, hm_t, L_t, hL_t, code_t, hcode_t, j, hj, entry, hentry, htab, hseq, hp⟩ ↦ ?_⟩
  · obtain ⟨htab', hseq', hp'⟩ := (hbody m_t L_t code_t j entry).mp ⟨htab, hseq, hp⟩
    exact ⟨m_t, hm_t, L_t, hL_t, code_t, hcode_t, j, hj, entry, hentry, htab', hseq', hp'⟩
  · obtain ⟨htab', hseq', hp'⟩ := (hbody m_t L_t code_t j entry).mpr ⟨htab, hseq, hp⟩
    exact ⟨m_t, hm_t, L_t, hL_t, code_t, hcode_t, j, hj.le, entry, hentry,
      ⟨⟨⟨hj, htab'⟩, hseq'⟩, hp'⟩⟩

lemma bdTermTableFormula_sound {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env code_env m_t L_t code_t : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    {k : ℕ} (xs : Fin k → M)
    (henv : ∀ i : Fin k, modM (divM code_env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i)
    (htab : bdTermTableFormula.Realize Empty.elim
      ![c, d, E, (k : M), m_env, code_env, m_t, L_t, code_t]) :
    ∀ (t : Language.arithmetic.Term (Empty ⊕ Fin k)) {j val : M},
      j < L_t →
      pairFormula.Realize Empty.elim ![((Language.encodeTerm t : ℕ) : M), val,
        modM (divM code_t (pow2 (m_t * j))) (pow2 m_t)] →
      val = t.realize (Sum.elim Empty.elim xs) := by
  intro t
  induction t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · intro j val hj hp
      have hstep := realize_bdTermTableFormula_iff.mp htab j hj
      rw [realize_bdTermTableStepFormula_iff hw] at hstep
      obtain ⟨entry, _, tc, _, val', _, ⟨_, _, hmod⟩, hp', hbr⟩ := hstep
      rw [hmod] at hp
      obtain ⟨htc, rfl⟩ := pairFormula_inj_M hp hp'
      have hC : Language.encodeTerm (Term.var (Sum.inr i) :
          Language.arithmetic.Term (Empty ⊕ Fin k)) = Language.varCode (2 * i.val + 1) := by
        rw [Language.encodeTerm_var]; rfl
      rcases hbr with ⟨i', _, hvc, _, _, hval'⟩ | ⟨hz, _⟩ | ⟨ho, _⟩ | ha | hm
      · rw [← htc, hC] at hvc
        obtain ⟨iv, hiv, hvar⟩ := isVarCodeArith_iff.mp hvc
        have hiv' : iv = i.val := by
          rw [Language.varCode_def, Language.varCode_def, Nat.pair_eq_pair] at hvar; omega
        rw [← hval', hiv, hiv', henv i]; rfl
      · rw [← htc, hC] at hz
        have h0 := isZeroCodeArith_iff (k := k).mp hz
        rw [← hC, show (0 : Language.arithmetic.Term (Empty ⊕ Fin k)) =
            Term.func zeroFunc Fin.elim0 from rfl,
          Language.encodeTerm_var, Language.encodeTerm_func] at h0
        simp [Language.varCode_def, Language.funcCode_def] at h0
      · rw [← htc, hC] at ho
        have h1 := isOneCodeArith_iff (k := k).mp ho
        rw [← hC, show (1 : Language.arithmetic.Term (Empty ⊕ Fin k)) =
            Term.func oneFunc Fin.elim0 from rfl,
          Language.encodeTerm_var, Language.encodeTerm_func] at h1
        simp [Language.varCode_def, Language.funcCode_def] at h1
      · rw [realize_binOpTermBranch_iff false hw] at ha
        obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩,
          _, _, _, _, _, _, _, _, _, _, hadd, _⟩ := ha
        rw [← htc, hC] at hadd
        obtain ⟨_, _, _, _, heq⟩ := isAddCodeArith_iff.mp hadd
        simp [Language.varCode_def, Language.funcCode_def] at heq
      · rw [realize_binOpTermBranch_iff true hw] at hm
        obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩,
          _, _, _, _, _, _, _, _, _, _, hmul, _⟩ := hm
        rw [← htc, hC] at hmul
        obtain ⟨_, _, _, _, heq⟩ := isMulCodeArith_iff.mp hmul
        simp [Language.varCode_def, Language.funcCode_def] at heq
  | @func l f ts ih =>
    intro j val hj hp
    have hstep := realize_bdTermTableFormula_iff.mp htab j hj
    rw [realize_bdTermTableStepFormula_iff hw] at hstep
    obtain ⟨entry, _, tc, _, val', _, ⟨_, _, hmod⟩, hp', hbr⟩ := hstep
    rw [hmod] at hp
    obtain ⟨htc, rfl⟩ := pairFormula_inj_M hp hp'
    have hfn : ∀ (g : Language.arithmetic.Functions 2) (av bv : ℕ),
        Language.encodeTerm (Term.func f ts) = Language.funcCode 2
          (ComputableLanguage.encodeFunc (L := Language.arithmetic) g)
          (Encodable.encode [av, bv]) →
        ∃ (hl : l = 2), f = hl ▸ g ∧
          Language.encodeTerm (ts (hl ▸ 0)) = av ∧
          Language.encodeTerm (ts (hl ▸ 1)) = bv := by
      intro g av bv hfc
      rw [Language.encodeTerm_func, Language.funcCode_def, Language.funcCode_def,
        Nat.pair_eq_pair] at hfc
      obtain ⟨hl, hg_args⟩ := Nat.pair_eq_pair.1 hfc.2
      subst hl
      obtain ⟨hg, hargs⟩ := Nat.pair_eq_pair.1 hg_args
      have hlist := Encodable.encode_injective hargs
      simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at hlist
      exact ⟨rfl, ComputableLanguage.encodeFunc_injective hg, hlist.1, hlist.2⟩
    rcases hbr with ⟨i', _, hvc, _⟩ | ⟨hz, rfl⟩ | ⟨ho, rfl⟩ | ha | hm
    · rw [← htc] at hvc; obtain ⟨iv, _, hvar⟩ := isVarCodeArith_iff.mp hvc
      rw [Language.encodeTerm_func] at hvar
      simp [Language.varCode_def, Language.funcCode_def] at hvar
    · rw [← htc] at hz
      have hf0 := Language.encodeTerm_injective (isZeroCodeArith_iff (k := k).mp hz)
      change Term.func f ts = Term.func zeroFunc Fin.elim0 at hf0
      cases hf0; rw [Term.realize_func, funMap_zero]
    · rw [← htc] at ho
      have hf1 := Language.encodeTerm_injective (isOneCodeArith_iff (k := k).mp ho)
      change Term.func f ts = Term.func oneFunc Fin.elim0 at hf1
      cases hf1; rw [Term.realize_func, funMap_one]
    · rw [realize_binOpTermBranch_iff false hw] at ha
      obtain ⟨j₁, hj₁, j₂, hj₂, e₁, _, e₂, _, ⟨_, _, hm1⟩, ⟨_, _, hm2⟩,
        tc₁, _, v₁, _, tc₂, _, v₂, _, hp1, hp2, hadd, rfl⟩ := ha
      rw [← htc] at hadd
      obtain ⟨av, bv, rfl, rfl, hfc⟩ := isAddCodeArith_iff.mp hadd
      obtain ⟨rfl, rfl, h0, h1⟩ := hfn addFunc av bv hfc
      rw [Term.realize_func, funMap_add]
      have h0' : ((av : ℕ) : M) = ((Language.encodeTerm (ts 0) : ℕ) : M) := by rw [h0]
      have h1' : ((bv : ℕ) : M) = ((Language.encodeTerm (ts 1) : ℕ) : M) := by rw [h1]
      have p1' : pairFormula.Realize Empty.elim ![((Language.encodeTerm (ts 0) : ℕ) : M), v₁,
          modM (divM code_t (pow2 (m_t * j₁))) (pow2 m_t)] := by rw [← h0', hm1]; exact hp1
      have p2' : pairFormula.Realize Empty.elim ![((Language.encodeTerm (ts 1) : ℕ) : M), v₂,
          modM (divM code_t (pow2 (m_t * j₂))) (pow2 m_t)] := by rw [← h1', hm2]; exact hp2
      rw [ih 0 (hj₁.trans hj) p1', ih 1 (hj₂.trans hj) p2']
    · rw [realize_binOpTermBranch_iff true hw] at hm
      obtain ⟨j₁, hj₁, j₂, hj₂, e₁, _, e₂, _, ⟨_, _, hm1⟩, ⟨_, _, hm2⟩,
        tc₁, _, v₁, _, tc₂, _, v₂, _, hp1, hp2, hmul, rfl⟩ := hm
      rw [← htc] at hmul
      obtain ⟨av, bv, rfl, rfl, hfc⟩ := isMulCodeArith_iff.mp hmul
      obtain ⟨rfl, rfl, h0, h1⟩ := hfn mulFunc av bv hfc
      rw [Term.realize_func, funMap_mul]
      have h0' : ((av : ℕ) : M) = ((Language.encodeTerm (ts 0) : ℕ) : M) := by rw [h0]
      have h1' : ((bv : ℕ) : M) = ((Language.encodeTerm (ts 1) : ℕ) : M) := by rw [h1]
      have p1' : pairFormula.Realize Empty.elim ![((Language.encodeTerm (ts 0) : ℕ) : M), v₁,
          modM (divM code_t (pow2 (m_t * j₁))) (pow2 m_t)] := by rw [← h0', hm1]; exact hp1
      have p2' : pairFormula.Realize Empty.elim ![((Language.encodeTerm (ts 1) : ℕ) : M), v₂,
          modM (divM code_t (pow2 (m_t * j₂))) (pow2 m_t)] := by rw [← h1', hm2]; exact hp2
      rw [ih 0 (hj₁.trans hj) p1', ih 1 (hj₂.trans hj) p2']

/-- Syntactic degree bound for terms in `Language.arithmetic`. -/
def termBoundDeg {k : ℕ} : Language.arithmetic.Term (Empty ⊕ Fin k) → ℕ
  | .var _ => 1
  | .func (l := l) _ ts =>
    if hl : l = 2 then
      termBoundDeg (ts ⟨0, hl ▸ by decide⟩) + termBoundDeg (ts ⟨1, hl ▸ by decide⟩)
    else 1

@[simp]
theorem termBoundDeg_var {k : ℕ} (v : Empty ⊕ Fin k) :
    termBoundDeg (Term.var v) = 1 :=
  rfl

theorem termBoundDeg_func_def {k l : ℕ} (f : Language.arithmetic.Functions l)
    (ts : Fin l → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termBoundDeg (Term.func f ts) =
      if hl : l = 2 then
        termBoundDeg (ts ⟨0, hl ▸ by decide⟩) + termBoundDeg (ts ⟨1, hl ▸ by decide⟩)
      else 1 :=
  rfl

@[simp]
theorem termBoundDeg_func_zero {k : ℕ}
    (ts : Fin 0 → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termBoundDeg (Term.func (.inl .zero) ts) = 1 :=
  rfl

@[simp]
theorem termBoundDeg_func_one {k : ℕ}
    (ts : Fin 0 → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termBoundDeg (Term.func (.inl .one) ts) = 1 :=
  rfl

@[simp]
theorem termBoundDeg_func_add {k : ℕ}
    (ts : Fin 2 → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termBoundDeg (Term.func (.inl .add) ts) = termBoundDeg (ts 0) + termBoundDeg (ts 1) := by
  simp [termBoundDeg]

@[simp]
theorem termBoundDeg_func_mul {k : ℕ}
    (ts : Fin 2 → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termBoundDeg (Term.func (.inl .mul) ts) = termBoundDeg (ts 0) + termBoundDeg (ts 1) := by
  simp [termBoundDeg]

lemma termBoundDeg_pos {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    1 ≤ termBoundDeg t := by
  cases t with
  | var _ => exact le_rfl
  | func _ ts =>
    dsimp [termBoundDeg]; split_ifs
    · exact (termBoundDeg_pos _).trans (Nat.le_add_right _ _)
    · exact le_rfl

private lemma mem_encode_list_le :
    ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ Encodable.encode l
  | [], _, hx => by simp at hx
  | a :: as, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (Nat.left_le_pair x (Encodable.encode as)).trans (Nat.le_succ _)
    · exact (mem_encode_list_le hx').trans ((Nat.right_le_pair a _).trans (Nat.le_succ _))

private lemma encodeTerm_subterm_le {k l : ℕ} (f : Language.arithmetic.Functions l)
    (ts : Fin l → Language.arithmetic.Term (Empty ⊕ Fin k)) (i : Fin l) :
    Language.encodeTerm (ts i) ≤ Language.encodeTerm (Term.func f ts) := by
  rw [Language.encodeTerm_func, Language.funcCode_def]
  have hmem : Language.encodeTerm (ts i) ∈ List.ofFn fun j ↦ Language.encodeTerm (ts j) :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  exact (mem_encode_list_le hmem).trans
    ((Nat.right_le_pair _ _).trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))

lemma term_realize_le_pow {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {k : ℕ} (xs : Fin k → M) {V : M}
    (hV : ∀ i : Fin k, xs i ≤ V) (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    t.realize (Sum.elim Empty.elim xs) ≤ (V + 2) ^ termBoundDeg t := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have h1 : (1 : M) ≤ V + 2 := one_le_of_pos_M (add_pos_of_nonneg_of_pos zero_le two_pos_M)
  have h2 : (2 : M) ≤ V + 2 := le_add_of_nonneg_left zero_le
  induction t with
  | var v =>
    rcases v with e | i; · exact e.elim
    · simpa [termBoundDeg] using (hV i).trans ((le_add_of_nonneg_right zero_le).trans' le_rfl)
  | @func l f ts ih =>
    rcases f with f_sr | f_ord
    · cases f_sr with
      | zero =>
        simp only [termBoundDeg]
        rw [show (Term.func (Sum.inl semiringFunc.zero) ts :
            Language.arithmetic.Term (Empty ⊕ Fin k)) = Term.func zeroFunc ts from rfl,
          Term.realize_func, funMap_zero]; exact zero_le
      | one => simpa [termBoundDeg, Term.realize_func, funMap_one] using h1
      | add =>
        have hdeg : termBoundDeg (Term.func addFunc ts) =
            termBoundDeg (ts 0) + termBoundDeg (ts 1) := by simp [termBoundDeg]
        change (Term.func addFunc ts).realize (Sum.elim Empty.elim xs) ≤
          (V + 2) ^ termBoundDeg (Term.func addFunc ts)
        rw [hdeg, Term.realize_func, funMap_add, pow_add]
        have h2a : (2 : M) ≤ (V + 2) ^ termBoundDeg (ts 0) :=
          h2.trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 (termBoundDeg_pos (ts 0)))
        have h2b : (2 : M) ≤ (V + 2) ^ termBoundDeg (ts 1) :=
          h2.trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 (termBoundDeg_pos (ts 1)))
        obtain ⟨da, hda⟩ := exists_add_of_le h2a; obtain ⟨db, hdb⟩ := exists_add_of_le h2b
        calc (ts 0).realize (Sum.elim Empty.elim xs) + (ts 1).realize (Sum.elim Empty.elim xs)
            ≤ (V + 2) ^ termBoundDeg (ts 0) + (V + 2) ^ termBoundDeg (ts 1) :=
              add_le_add (ih 0) (ih 1)
          _ = (2 + da) + (2 + db) := by rw [hda, hdb]
          _ ≤ (2 + da) * (2 + db) := by
              have : (2 + da) * (2 + db) = (2 + da + (2 + db)) + (da + db + da * db) := by ring
              rw [this]; exact le_self_add
          _ = (V + 2) ^ termBoundDeg (ts 0) * (V + 2) ^ termBoundDeg (ts 1) := by rw [hda, hdb]
      | mul =>
        have hdeg : termBoundDeg (Term.func mulFunc ts) =
            termBoundDeg (ts 0) + termBoundDeg (ts 1) := by simp [termBoundDeg]
        change (Term.func mulFunc ts).realize (Sum.elim Empty.elim xs) ≤
          (V + 2) ^ termBoundDeg (Term.func mulFunc ts)
        rw [hdeg, Term.realize_func, funMap_mul, pow_add]
        exact mul_le_mul (ih 0) (ih 1) zero_le (pow_nonneg (zero_le : (0 : M) ≤ V + 2) _)
    · exact Empty.elim f_ord

/-- Length of the internal evaluation table for a term `t`. -/
def termTableLen {k : ℕ} : Language.arithmetic.Term (Empty ⊕ Fin k) → ℕ
  | .var _ => 1
  | .func (l := l) _ ts =>
    if hl : l = 2 then
      termTableLen (ts ⟨0, hl ▸ by decide⟩) + termTableLen (ts ⟨1, hl ▸ by decide⟩) + 1
    else 1

@[simp]
theorem termTableLen_var {k : ℕ} (v : Empty ⊕ Fin k) :
    termTableLen (Term.var v) = 1 :=
  rfl

theorem termTableLen_func_def {k l : ℕ} (f : Language.arithmetic.Functions l)
    (ts : Fin l → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termTableLen (Term.func f ts) =
      if hl : l = 2 then
        termTableLen (ts ⟨0, hl ▸ by decide⟩) +
          termTableLen (ts ⟨1, hl ▸ by decide⟩) + 1
      else 1 :=
  rfl

@[simp]
theorem termTableLen_func_zero {k : ℕ}
    (ts : Fin 0 → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termTableLen (Term.func (.inl .zero) ts) = 1 :=
  rfl

@[simp]
theorem termTableLen_func_one {k : ℕ}
    (ts : Fin 0 → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termTableLen (Term.func (.inl .one) ts) = 1 :=
  rfl

@[simp]
theorem termTableLen_func_add {k : ℕ}
    (ts : Fin 2 → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termTableLen (Term.func (.inl .add) ts) =
      termTableLen (ts 0) + termTableLen (ts 1) + 1 := by
  simp [termTableLen]

@[simp]
theorem termTableLen_func_mul {k : ℕ}
    (ts : Fin 2 → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termTableLen (Term.func (.inl .mul) ts) =
      termTableLen (ts 0) + termTableLen (ts 1) + 1 := by
  simp [termTableLen]

lemma termTableLen_pos {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    1 ≤ termTableLen t := by
  cases t with | var _ => exact le_rfl | func _ ts => dsimp [termTableLen]; split_ifs <;> omega

private lemma bdTermTableStepFormula_concat_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E k m_env code_env m_t L₁ L₂ code₁ code₂ L_off j : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d]) (hj : j < L_off)
    (hs : bdTermTableStepFormula.Realize Empty.elim
      ![c, d, E, k, m_env, code_env, m_t, L₁, code₁, j]) :
    bdTermTableStepFormula.Realize Empty.elim
      ![c, d, E, k, m_env, code_env, m_t, L₂, code₁ + code₂ * pow2 (m_t * L_off), j] := by
  rw [realize_bdTermTableStepFormula_iff hw] at hs ⊢
  obtain ⟨entry, hent, tc, htc, val, hval, ⟨hm, hmj, hd⟩, hp, hbr⟩ := hs
  refine ⟨entry, hent, tc, htc, val, hval, ⟨hm, hmj, (digit_concat_lt hj).trans hd⟩, hp, ?_⟩
  have shift : ∀ isMul,
      (binOpTermBranch isMul).Realize Empty.elim
        ![c, d, E, k, m_env, code_env, m_t, L₁, code₁, j, entry, tc, val] →
      (binOpTermBranch isMul).Realize Empty.elim
        ![c, d, E, k, m_env, code_env, m_t, L₂, code₁ + code₂ * pow2 (m_t * L_off), j, entry,
          tc, val] := fun isMul hb ↦ by
    rw [realize_binOpTermBranch_iff isMul hw] at hb ⊢
    obtain ⟨j₁, hj₁, j₂, hj₂, e₁, he₁, e₂, he₂,
      ⟨hm1, hm1', hd1⟩, ⟨hm2, hm2', hd2⟩,
      tc₁, htc1, v₁, hv1, tc₂, htc2, v₂, hv2, hp1, hp2, hspec⟩ := hb
    exact ⟨j₁, hj₁, j₂, hj₂, e₁, he₁, e₂, he₂,
      ⟨hm1, hm1', (digit_concat_lt (hj₁.trans hj)).trans hd1⟩,
      ⟨hm2, hm2', (digit_concat_lt (hj₂.trans hj)).trans hd2⟩,
      tc₁, htc1, v₁, hv1, tc₂, htc2, v₂, hv2, hp1, hp2, hspec⟩
  rcases hbr with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (shift _ h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (shift _ h))))

private lemma bdTermTableStepFormula_concat_ge {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E k m_env code_env m_t L₁ L₂ code₁ code₂ L_off j' : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (hc₁ : code₁ < pow2 (m_t * L_off)) (hmE : m_t * (L_off + j') ≤ E)
    (hs : bdTermTableStepFormula.Realize Empty.elim
      ![c, d, E, k, m_env, code_env, m_t, L₁, code₂, j']) :
    bdTermTableStepFormula.Realize Empty.elim
      ![c, d, E, k, m_env, code_env, m_t, L₂,
        code₁ + code₂ * pow2 (m_t * L_off), L_off + j'] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_bdTermTableStepFormula_iff hw] at hs ⊢
  obtain ⟨entry, hent, tc, htc, val, hval, ⟨hm, _, hd⟩, hp, hbr⟩ := hs
  refine ⟨entry, hent, tc, htc, val, hval,
    ⟨hm, hmE, (digit_concat_ge hc₁).trans hd⟩, hp, ?_⟩
  have shift : ∀ isMul,
      (binOpTermBranch isMul).Realize Empty.elim
        ![c, d, E, k, m_env, code_env, m_t, L₁, code₂, j', entry, tc, val] →
      (binOpTermBranch isMul).Realize Empty.elim
        ![c, d, E, k, m_env, code_env, m_t, L₂, code₁ + code₂ * pow2 (m_t * L_off),
          L_off + j', entry, tc, val] := fun isMul hb ↦ by
    rw [realize_binOpTermBranch_iff isMul hw] at hb ⊢
    obtain ⟨j₁, hj₁, j₂, hj₂, e₁, he₁, e₂, he₂,
      ⟨hm1, _, hd1⟩, ⟨hm2, _, hd2⟩,
      tc₁, htc1, v₁, hv1, tc₂, htc2, v₂, hv2, hp1, hp2, hspec⟩ := hb
    exact ⟨L_off + j₁, add_lt_add_right hj₁ L_off, L_off + j₂, add_lt_add_right hj₂ L_off,
      e₁, he₁, e₂, he₂,
      ⟨hm1, (mul_le_mul_of_nonneg_left (add_le_add_right hj₁.le L_off) zero_le).trans hmE,
        (digit_concat_ge hc₁).trans hd1⟩,
      ⟨hm2, (mul_le_mul_of_nonneg_left (add_le_add_right hj₂.le L_off) zero_le).trans hmE,
        (digit_concat_ge hc₁).trans hd2⟩,
      tc₁, htc1, v₁, hv1, tc₂, htc2, v₂, hv2, hp1, hp2, hspec⟩
  rcases hbr with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (shift _ h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (shift _ h))))

private lemma bdTermTableFormula_concat {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E k m_env code_env m_t L₁ L₂ code₁ code₂ : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (hc₁ : code₁ < pow2 (m_t * L₁)) (hmE : m_t * (L₁ + L₂) ≤ E)
    (ht₁ : bdTermTableFormula.Realize Empty.elim
      ![c, d, E, k, m_env, code_env, m_t, L₁, code₁])
    (ht₂ : bdTermTableFormula.Realize Empty.elim
      ![c, d, E, k, m_env, code_env, m_t, L₂, code₂]) :
    bdTermTableFormula.Realize Empty.elim
      ![c, d, E, k, m_env, code_env, m_t, L₁ + L₂, code₁ + code₂ * pow2 (m_t * L₁)] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_bdTermTableFormula_iff] at ht₁ ht₂ ⊢
  intro j hj
  by_cases hj1 : j < L₁
  · exact bdTermTableStepFormula_concat_lt hw hj1 (ht₁ j hj1)
  · obtain ⟨j', rfl⟩ := exists_add_of_le (not_lt.mp hj1)
    exact bdTermTableStepFormula_concat_ge hw hc₁
      ((mul_le_mul_of_nonneg_left hj.le zero_le).trans hmE)
      (ht₂ j' ((add_lt_add_iff_left L₁).mp hj))

private lemma exists_bdTermTable_const {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E k m_env code_env m_t B : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (hB2 : B * B ≤ pow2 m_t) (hmc : pow2 m_t ≤ c) (hmE : m_t ≤ E)
    {tc val : M} (htc : tc < B) (hval : val < B)
    (hdisj : isZeroCodeArithFormula.Realize Empty.elim ![tc] ∧ val = 0 ∨
      isOneCodeArithFormula.Realize Empty.elim ![tc] ∧ val = 1) :
    ∃ code_t < pow2 (m_t * 1),
      bdTermTableFormula.Realize Empty.elim ![c, d, E, k, m_env, code_env, m_t, 1, code_t] ∧
      pairFormula.Realize Empty.elim ![tc, val,
        modM (divM code_t (pow2 (m_t * 0))) (pow2 m_t)] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨p, hp⟩ := exists_pair_M tc val
  have hp_lt : p < pow2 m_t := (pair_lt_sq_M hp htc hval).trans_le hB2
  have hdig : modM (divM p (pow2 (m_t * 0))) (pow2 m_t) = p := by
    rw [mul_zero, pow2_zero, divM_one_M, modM_of_lt hp_lt]
  refine ⟨p, by rw [mul_one]; exact hp_lt, ?_, by rw [hdig]; exact hp⟩
  rw [realize_bdTermTableFormula_iff]; intro j hj
  obtain rfl : j = 0 := le_antisymm (Order.lt_add_one_iff.mp (by simpa using hj)) zero_le
  rw [realize_bdTermTableStepFormula_iff hw]
  refine ⟨p, hp_lt.le.trans hmc, _, (pairFormula_le_M hp).1, _, (pairFormula_le_M hp).2,
    ⟨hmE, by rw [mul_zero]; exact zero_le.trans hmE, hdig⟩, hp, ?_⟩
  rcases hdisj with h0 | h1'
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr (Or.inl h1'))

private lemma exists_bdTermTable_binOp {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env code_env m_t V B : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    {k : ℕ} (xs : Fin k → M) (hV : ∀ i : Fin k, xs i ≤ V)
    (hB2 : B * B ≤ pow2 m_t) (hmc : pow2 m_t ≤ c)
    (op : Language.arithmetic.Functions 2) (isMul : Bool)
    (ts : Fin 2 → Language.arithmetic.Term (Empty ⊕ Fin k))
    (htB : ((Language.encodeTerm (Term.func op ts) : ℕ) : M) < B)
    (hvB : (V + 2) ^ termBoundDeg (Term.func op ts) < B)
    (hmE : m_t ≤ E) (hLE : m_t * (termTableLen (Term.func op ts) : M) ≤ E)
    (ih0 : ∃ code₁ < pow2 (m_t * (termTableLen (ts 0) : M)),
      bdTermTableFormula.Realize Empty.elim
        ![c, d, E, (k : M), m_env, code_env, m_t, (termTableLen (ts 0) : M), code₁] ∧
      pairFormula.Realize Empty.elim ![((Language.encodeTerm (ts 0) : ℕ) : M),
        (ts 0).realize (Sum.elim Empty.elim xs),
        modM (divM code₁ (pow2 (m_t * ((termTableLen (ts 0) - 1 : ℕ) : M)))) (pow2 m_t)])
    (ih1 : ∃ code₂ < pow2 (m_t * (termTableLen (ts 1) : M)),
      bdTermTableFormula.Realize Empty.elim
        ![c, d, E, (k : M), m_env, code_env, m_t, (termTableLen (ts 1) : M), code₂] ∧
      pairFormula.Realize Empty.elim ![((Language.encodeTerm (ts 1) : ℕ) : M),
        (ts 1).realize (Sum.elim Empty.elim xs),
        modM (divM code₂ (pow2 (m_t * ((termTableLen (ts 1) - 1 : ℕ) : M)))) (pow2 m_t)])
    (hspec : if isMul then
      isMulCodeArithFormula.Realize Empty.elim
        ![((Language.encodeTerm (Term.func op ts) : ℕ) : M),
          ((Language.encodeTerm (ts 0) : ℕ) : M), ((Language.encodeTerm (ts 1) : ℕ) : M)] ∧
      (Term.func op ts).realize (Sum.elim Empty.elim xs) =
        (ts 0).realize (Sum.elim Empty.elim xs) * (ts 1).realize (Sum.elim Empty.elim xs)
     else
      isAddCodeArithFormula.Realize Empty.elim
        ![((Language.encodeTerm (Term.func op ts) : ℕ) : M),
          ((Language.encodeTerm (ts 0) : ℕ) : M), ((Language.encodeTerm (ts 1) : ℕ) : M)] ∧
      (Term.func op ts).realize (Sum.elim Empty.elim xs) =
        (ts 0).realize (Sum.elim Empty.elim xs) + (ts 1).realize (Sum.elim Empty.elim xs)) :
    ∃ code_t < pow2 (m_t * (termTableLen (Term.func op ts) : M)),
      bdTermTableFormula.Realize Empty.elim
        ![c, d, E, (k : M), m_env, code_env, m_t, (termTableLen (Term.func op ts) : M), code_t] ∧
      pairFormula.Realize Empty.elim ![((Language.encodeTerm (Term.func op ts) : ℕ) : M),
        (Term.func op ts).realize (Sum.elim Empty.elim xs),
        modM (divM code_t (pow2 (m_t * ((termTableLen (Term.func op ts) - 1 : ℕ) : M))))
          (pow2 m_t)] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨code₁, hc₁, htab₁, hp₁⟩ := ih0
  obtain ⟨code₂, hc₂, htab₂, hp₂⟩ := ih1
  have hL12 : termTableLen (Term.func op ts) =
      termTableLen (ts 0) + termTableLen (ts 1) + 1 := by simp [termTableLen]
  obtain ⟨p, hp⟩ := exists_pair_M ((Language.encodeTerm (Term.func op ts) : ℕ) : M)
    ((Term.func op ts).realize (Sum.elim Empty.elim xs))
  have hp_lt : p < pow2 m_t :=
    (pair_lt_sq_M hp htB ((term_realize_le_pow xs hV _).trans_lt hvB)).trans_le hB2
  let L₁ := termTableLen (ts 0); let L₂ := termTableLen (ts 1)
  have hL₁_pos := termTableLen_pos (ts 0); have hL₂_pos := termTableLen_pos (ts 1)
  have hm12 : m_t * ((L₁ : M) + (L₂ : M)) ≤ E := by
    rw [← Nat.cast_add]
    exact (mul_le_mul_of_nonneg_left (natCast_strictMono_M.monotone (by omega)) zero_le).trans hLE
  have htab₁₂ := bdTermTableFormula_concat hw hc₁ hm12 htab₁ htab₂
  let code₁₂ := code₁ + code₂ * pow2 (m_t * (L₁ : M))
  have hc₁₂ : code₁₂ < pow2 (m_t * ((L₁ : M) + (L₂ : M))) := concat_lt_pow2 hc₁ hc₂
  let code_t := code₁₂ + p * pow2 (m_t * ((L₁ : M) + (L₂ : M)))
  have hdigit_top : modM (divM code_t (pow2 (m_t * ((L₁ : M) + (L₂ : M))))) (pow2 m_t) = p := by
    have hge := digit_concat_ge (m := m_t) (L₁ := (L₁ : M) + (L₂ : M))
      (code₁ := code₁₂) (code₂ := p) (j := 0) hc₁₂
    simpa [pow2_zero, divM_one_M, modM_of_lt hp_lt] using hge
  have hsub : ((termTableLen (Term.func op ts) - 1 : ℕ) : M) = (L₁ : M) + (L₂ : M) := by
    rw [hL12]; simp [L₁, L₂, Nat.cast_add]
  refine ⟨code_t, ?_, ?_, by rw [hsub, hdigit_top]; exact hp⟩
  · rw [hL12, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact concat_lt_pow2 hc₁₂ (by simpa [mul_one] using hp_lt)
  · rw [realize_bdTermTableFormula_iff]; intro j hj
    rw [hL12, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hj
    by_cases hj_lt : j < (L₁ : M) + (L₂ : M)
    · exact bdTermTableStepFormula_concat_lt hw hj_lt
        (realize_bdTermTableFormula_iff.mp htab₁₂ j hj_lt)
    · obtain rfl : j = (L₁ : M) + (L₂ : M) :=
        le_antisymm (Order.lt_add_one_iff.mp hj) (not_lt.mp hj_lt)
      rw [realize_bdTermTableStepFormula_iff hw]
      let j₁ : M := ((L₁ - 1 : ℕ) : M); let j₂ : M := (L₁ : M) + ((L₂ - 1 : ℕ) : M)
      have hj1_lt1 : j₁ < (L₁ : M) := natCast_strictMono_M (by omega)
      have hj1_lt : j₁ < (L₁ : M) + (L₂ : M) := hj1_lt1.trans_le le_self_add
      have hj2_lt : j₂ < (L₁ : M) + (L₂ : M) :=
        add_lt_add_right (natCast_strictMono_M (by omega)) (L₁ : M)
      have hd1 : modM (divM code_t (pow2 (m_t * j₁))) (pow2 m_t) =
          modM (divM code₁ (pow2 (m_t * ((L₁ - 1 : ℕ) : M)))) (pow2 m_t) := by
        rw [digit_concat_lt hj1_lt, digit_concat_lt hj1_lt1]
      have hd2 : modM (divM code_t (pow2 (m_t * j₂))) (pow2 m_t) =
          modM (divM code₂ (pow2 (m_t * ((L₂ - 1 : ℕ) : M)))) (pow2 m_t) := by
        have hge2 := digit_concat_ge (m := m_t) (L₁ := (L₁ : M)) (code₁ := code₁)
          (code₂ := code₂) (j := ((L₂ - 1 : ℕ) : M)) hc₁
        exact (digit_concat_lt hj2_lt).trans hge2
      have hbr : (binOpTermBranch isMul).Realize Empty.elim ![c, d, E, (k : M), m_env, code_env,
          m_t, (termTableLen (Term.func op ts) : M), code_t, (L₁ : M) + (L₂ : M), p,
          ((Language.encodeTerm (Term.func op ts) : ℕ) : M),
          (Term.func op ts).realize (Sum.elim Empty.elim xs)] := by
        rw [realize_binOpTermBranch_iff isMul hw]
        exact ⟨j₁, hj1_lt, j₂, hj2_lt, _, (divMod_spec (pow2_pos m_t)).1.le.trans hmc, _,
          (divMod_spec (pow2_pos m_t)).1.le.trans hmc,
          ⟨hmE, (mul_le_mul_of_nonneg_left hj1_lt.le zero_le).trans hm12, hd1⟩,
          ⟨hmE, (mul_le_mul_of_nonneg_left hj2_lt.le zero_le).trans hm12, hd2⟩,
          _, (pairFormula_le_M hp₁).1, _, (pairFormula_le_M hp₁).2,
          _, (pairFormula_le_M hp₂).1, _, (pairFormula_le_M hp₂).2, hp₁, hp₂, hspec⟩
      refine ⟨p, hp_lt.le.trans hmc, _, (pairFormula_le_M hp).1, _, (pairFormula_le_M hp).2,
        ⟨hmE, hm12, hdigit_top⟩, hp, ?_⟩
      cases isMul
      · exact Or.inr (Or.inr (Or.inr (Or.inl hbr)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hbr)))

lemma exists_bdTermTable_of_term {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env code_env m_t V B : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    {k : ℕ} (xs : Fin k → M)
    (henv : ∀ i : Fin k, m_env ≤ E ∧ m_env * (i.val : M) ≤ E ∧
      modM (divM code_env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i)
    (hV : ∀ i : Fin k, xs i ≤ V) (hB2 : B * B ≤ pow2 m_t) (hmc : pow2 m_t ≤ c)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (htB : ((Language.encodeTerm t : ℕ) : M) < B) (hvB : (V + 2) ^ termBoundDeg t < B)
    (hmE : m_t ≤ E) (hLE : m_t * (termTableLen t : M) ≤ E) :
    ∃ code_t < pow2 (m_t * (termTableLen t : M)),
      bdTermTableFormula.Realize Empty.elim
        ![c, d, E, (k : M), m_env, code_env, m_t, (termTableLen t : M), code_t] ∧
      pairFormula.Realize Empty.elim ![((Language.encodeTerm t : ℕ) : M),
        t.realize (Sum.elim Empty.elim xs),
        modM (divM code_t (pow2 (m_t * ((termTableLen t - 1 : ℕ) : M)))) (pow2 m_t)] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have h1 : (1 : M) ≤ V + 2 := one_le_of_pos_M (add_pos_of_nonneg_of_pos zero_le two_pos_M)
  induction t with
  | var v =>
    rcases v with e | i; · exact e.elim
    · have hval : xs i < B := (term_realize_le_pow xs hV (Term.var (Sum.inr i))).trans_lt hvB
      obtain ⟨p, hp⟩ := exists_pair_M ((Language.encodeTerm (Term.var (Sum.inr i) :
        Language.arithmetic.Term (Empty ⊕ Fin k)) : ℕ) : M) (xs i)
      have hp_lt : p < pow2 m_t := (pair_lt_sq_M hp htB hval).trans_le hB2
      refine ⟨p, by simpa [termTableLen, mul_one] using hp_lt, ?_, ?_⟩
      · rw [realize_bdTermTableFormula_iff]; intro j hj
        obtain rfl : j = 0 := le_antisymm (Order.lt_add_one_iff.mp
          (by simpa [termTableLen] using hj)) zero_le
        rw [realize_bdTermTableStepFormula_iff hw]
        refine ⟨p, hp_lt.le.trans hmc, _, (pairFormula_le_M hp).1, _, (pairFormula_le_M hp).2,
          ⟨hmE, by simp [zero_le.trans hmE], by simp [pow2_zero, divM_one_M, modM_of_lt hp_lt]⟩,
          hp, Or.inl ⟨(i.val : M), natCast_strictMono_M i.isLt, ?_, henv i⟩⟩
        rw [show (Language.encodeTerm (Term.var (Sum.inr i) :
          Language.arithmetic.Term (Empty ⊕ Fin k))) = Language.varCode (2 * i.val + 1) by
          rw [Language.encodeTerm_var]; rfl]
        exact isVarCodeArith_iff.mpr ⟨i.val, rfl, rfl⟩
      · simpa [termTableLen, pow2_zero, divM_one_M, modM_of_lt hp_lt] using hp
  | @func l f ts ih =>
    rcases f with f_sr | f_ord
    · cases f_sr with
      | zero =>
        have hlen : termTableLen (Term.func zeroFunc ts) = 1 := rfl
        have hrz : (Term.func zeroFunc ts).realize (Sum.elim Empty.elim xs) = 0 := by
          rw [Term.realize_func, funMap_zero]
        change ∃ code_t < pow2 (m_t * (termTableLen (Term.func zeroFunc ts) : M)),
          bdTermTableFormula.Realize Empty.elim
            ![c, d, E, (k : M), m_env, code_env, m_t, (termTableLen (Term.func zeroFunc ts) : M),
              code_t] ∧
          pairFormula.Realize Empty.elim
            ![((Language.encodeTerm (Term.func zeroFunc ts) : ℕ) : M),
            (Term.func zeroFunc ts).realize (Sum.elim Empty.elim xs),
            modM (divM code_t (pow2 (m_t * ((termTableLen (Term.func zeroFunc ts) - 1 : ℕ) : M))))
              (pow2 m_t)]
        rw [hlen, Nat.sub_self, hrz, Nat.cast_one, Nat.cast_zero]
        exact exists_bdTermTable_const hw hB2 hmc hmE htB
          ((zero_le : (0 : M) ≤ _).trans_lt hvB)
          (Or.inl ⟨isZeroCodeArith_iff (k := k).mpr rfl, rfl⟩)
      | one =>
        have hval : (1 : M) < B := h1.trans_lt (by simpa [termBoundDeg] using hvB)
        have hlen : termTableLen (Term.func oneFunc ts) = 1 := rfl
        have hrz : (Term.func oneFunc ts).realize (Sum.elim Empty.elim xs) = 1 := by
          rw [Term.realize_func, funMap_one]
        change ∃ code_t < pow2 (m_t * (termTableLen (Term.func oneFunc ts) : M)),
          bdTermTableFormula.Realize Empty.elim
            ![c, d, E, (k : M), m_env, code_env, m_t, (termTableLen (Term.func oneFunc ts) : M),
              code_t] ∧
          pairFormula.Realize Empty.elim ![((Language.encodeTerm (Term.func oneFunc ts) : ℕ) : M),
            (Term.func oneFunc ts).realize (Sum.elim Empty.elim xs),
            modM (divM code_t (pow2 (m_t * ((termTableLen (Term.func oneFunc ts) - 1 : ℕ) : M))))
              (pow2 m_t)]
        rw [hlen, Nat.sub_self, hrz, Nat.cast_one, Nat.cast_zero]
        exact exists_bdTermTable_const hw hB2 hmc hmE htB hval
          (Or.inr ⟨isOneCodeArith_iff (k := k).mpr rfl, rfl⟩)
      | add =>
        have hL12 : termTableLen (Term.func addFunc ts) =
            termTableLen (ts 0) + termTableLen (ts 1) + 1 := by simp [termTableLen]
        have hmL0 : m_t * (termTableLen (ts 0) : M) ≤ E :=
          (mul_le_mul_of_nonneg_left (natCast_strictMono_M.monotone (by
            change termTableLen (ts 0) ≤ termTableLen (Term.func addFunc ts)
            rw [hL12]; omega)) zero_le).trans hLE
        have hmL1 : m_t * (termTableLen (ts 1) : M) ≤ E :=
          (mul_le_mul_of_nonneg_left (natCast_strictMono_M.monotone (by
            change termTableLen (ts 1) ≤ termTableLen (Term.func addFunc ts)
            rw [hL12]; omega)) zero_le).trans hLE
        have hdeg0 : termBoundDeg (ts 0) ≤ termBoundDeg (Term.func addFunc ts) := by
          simp [termBoundDeg]
        have hdeg1 : termBoundDeg (ts 1) ≤ termBoundDeg (Term.func addFunc ts) := by
          simp [termBoundDeg]
        exact exists_bdTermTable_binOp hw xs hV hB2 hmc addFunc false ts htB hvB hmE hLE
          (ih 0 ((natCast_strictMono_M.monotone (encodeTerm_subterm_le addFunc ts 0)).trans_lt htB)
            ((pow_le_pow_right₀ h1 hdeg0).trans_lt hvB) hmL0)
          (ih 1 ((natCast_strictMono_M.monotone (encodeTerm_subterm_le addFunc ts 1)).trans_lt htB)
            ((pow_le_pow_right₀ h1 hdeg1).trans_lt hvB) hmL1)
          ⟨isAddCodeArith_iff.mpr ⟨_, _, rfl, rfl, by
            rw [Language.encodeTerm_func, Language.funcCode_def]
            simp only [List.ofFn_succ, List.ofFn_zero]; rfl⟩,
            by rw [Term.realize_func, funMap_add]⟩
      | mul =>
        have hL12 : termTableLen (Term.func mulFunc ts) =
            termTableLen (ts 0) + termTableLen (ts 1) + 1 := by simp [termTableLen]
        have hmL0 : m_t * (termTableLen (ts 0) : M) ≤ E :=
          (mul_le_mul_of_nonneg_left (natCast_strictMono_M.monotone (by
            change termTableLen (ts 0) ≤ termTableLen (Term.func mulFunc ts)
            rw [hL12]; omega)) zero_le).trans hLE
        have hmL1 : m_t * (termTableLen (ts 1) : M) ≤ E :=
          (mul_le_mul_of_nonneg_left (natCast_strictMono_M.monotone (by
            change termTableLen (ts 1) ≤ termTableLen (Term.func mulFunc ts)
            rw [hL12]; omega)) zero_le).trans hLE
        have hdeg0 : termBoundDeg (ts 0) ≤ termBoundDeg (Term.func mulFunc ts) := by
          simp [termBoundDeg]
        have hdeg1 : termBoundDeg (ts 1) ≤ termBoundDeg (Term.func mulFunc ts) := by
          simp [termBoundDeg]
        exact exists_bdTermTable_binOp hw xs hV hB2 hmc mulFunc true ts htB hvB hmE hLE
          (ih 0 ((natCast_strictMono_M.monotone (encodeTerm_subterm_le mulFunc ts 0)).trans_lt htB)
            ((pow_le_pow_right₀ h1 hdeg0).trans_lt hvB) hmL0)
          (ih 1 ((natCast_strictMono_M.monotone (encodeTerm_subterm_le mulFunc ts 1)).trans_lt htB)
            ((pow_le_pow_right₀ h1 hdeg1).trans_lt hvB) hmL1)
          ⟨isMulCodeArith_iff.mpr ⟨_, _, rfl, rfl, by
            rw [Language.encodeTerm_func, Language.funcCode_def]
            simp only [List.ofFn_succ, List.ofFn_zero]; rfl⟩,
            by rw [Term.realize_func, funMap_mul]⟩
    · exact Empty.elim f_ord

/-- Realization of `arithTermEvalFormula` at `[encodeTerm t, e, val]` under `IsArithEnv xs e`
equals `val = t.realize (Sum.elim Empty.elim xs)`. -/
theorem realize_arithTermEvalFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] {k : ℕ} {xs : Fin k → M} {e : M}
    (he : IsArithEnv xs e) (t : Language.arithmetic.Term (Empty ⊕ Fin k)) (val : M) :
    arithTermEvalFormula.Realize Empty.elim ![((Language.encodeTerm t : ℕ) : M), e, val] ↔
      val = t.realize (Sum.elim Empty.elim xs) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨w, hpw, hw⟩ := he
  have houter : ∀ c d E y_E k' m0 code0 w0 m_env code_env B_env : M,
      (expWitnessFormula.substBound ![&5, &6, &3, &4]).Realize Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env] ∧
      (pairFormula.substBound ![&7, &10, &1]).Realize Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env] ∧
      (pairFormula.substBound ![&8, &9, &10]).Realize Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env] ∧
      (expGraphFormula.substBound ![&11 * &7, &13]).Realize Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env] ∧
      (bdTermEvalFormula.substBound ![&3, &4, &5, &7, &11, &12, &0, &2]).Realize Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env] ↔
        expWitnessFormula.Realize Empty.elim ![E, y_E, c, d] ∧
        pairFormula.Realize Empty.elim ![k', w0, e] ∧
        pairFormula.Realize Empty.elim ![m0, code0, w0] ∧
        expGraphFormula.Realize Empty.elim ![m_env * k', B_env] ∧
        bdTermEvalFormula.Realize Empty.elim ![c, d, E, k', m_env, code_env,
          ((Language.encodeTerm t : ℕ) : M), val] := by
    intro c d E y_E k' m0 code0 w0 m_env code_env B_env
    have h1 : (fun i : Fin 4 ↦ (![&5, &6, &3, &4] i :
        Language.arithmetic.Term (Empty ⊕ Fin 14)).realize (Sum.elim Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env])) = ![E, y_E, c, d] := by ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 3 ↦ (![&7, &10, &1] i :
        Language.arithmetic.Term (Empty ⊕ Fin 14)).realize (Sum.elim Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env])) = ![k', w0, e] := by ext i; fin_cases i <;> rfl
    have h3 : (fun i : Fin 3 ↦ (![&8, &9, &10] i :
        Language.arithmetic.Term (Empty ⊕ Fin 14)).realize (Sum.elim Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env])) = ![m0, code0, w0] := by ext i; fin_cases i <;> rfl
    have h4 : (fun i : Fin 2 ↦ (![&11 * &7, &13] i :
        Language.arithmetic.Term (Empty ⊕ Fin 14)).realize (Sum.elim Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env])) = ![m_env * k', B_env] := by
      ext i; fin_cases i
      · simp
      · rfl
    have h5 : (fun i : Fin 8 ↦ (![&3, &4, &5, &7, &11, &12, &0, &2] i :
        Language.arithmetic.Term (Empty ⊕ Fin 14)).realize (Sum.elim Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env])) = ![c, d, E, k', m_env, code_env,
          ((Language.encodeTerm t : ℕ) : M), val] := by ext i; fin_cases i <;> rfl
    rw [realize_substBound, h1, realize_substBound, h2, realize_substBound, h3,
      realize_substBound, h4, realize_substBound, h5]
  have hcopy_step : ∀ c d E y_E k' m0 code0 w0 m_env code_env B_env i y : M,
      (bdSeqAtFormula.substBound ![&3, &4, &5, &8, &9, &14, &15]).Realize Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env, i, y] ∧
      (bdSeqAtFormula.substBound ![&3, &4, &5, &11, &12, &14, &15]).Realize Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env, i, y] ↔
        bdSeqAtFormula.Realize Empty.elim ![c, d, E, m0, code0, i, y] ∧
        bdSeqAtFormula.Realize Empty.elim ![c, d, E, m_env, code_env, i, y] := by
    intro c d E y_E k' m0 code0 w0 m_env code_env B_env i y
    have h1 : (fun r : Fin 7 ↦ (![&3, &4, &5, &8, &9, &14, &15] r :
        Language.arithmetic.Term (Empty ⊕ Fin 16)).realize (Sum.elim Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env, i, y])) = ![c, d, E, m0, code0, i, y] := by
      ext r; fin_cases r <;> rfl
    have h2 : (fun r : Fin 7 ↦ (![&3, &4, &5, &11, &12, &14, &15] r :
        Language.arithmetic.Term (Empty ⊕ Fin 16)).realize (Sum.elim Empty.elim
          ![((Language.encodeTerm t : ℕ) : M), e, val, c, d, E, y_E, k', m0, code0, w0,
            m_env, code_env, B_env, i, y])) = ![c, d, E, m_env, code_env, i, y] := by
      ext r; fin_cases r <;> rfl
    rw [realize_substBound, h1, realize_substBound, h2]
  simp only [arithTermEvalFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllLe, BoundedFormula.realize_imp, Term.realize_lt, realize_bdExLe,
    realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  constructor
  · rintro ⟨c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env,
      ⟨⟨⟨⟨⟨⟨hexpW, hp_e⟩, hp_w⟩, hexpB⟩, _⟩, hcopy⟩, hbe⟩⟩
    obtain ⟨hexpW', hp_e', hp_w', _, hbe'⟩ :=
      (houter c d E y_E k' m0 code0 w0 m_env code_env B_env).mp ⟨hexpW, hp_e, hp_w, hexpB, hbe⟩
    have hyE : y_E = pow2 E := (expGraphFormula_iff_eq_pow2 E y_E).mp
      ((realize_expGraphFormula_iff E y_E).mpr ⟨c, d, hexpW'⟩)
    subst hyE
    obtain ⟨rfl, rfl⟩ := pairFormula_inj_M hp_e' hpw
    have henv0 : ∀ i : Fin k,
        modM (divM code0 (pow2 (m0 * (i.val : M)))) (pow2 m0) = xs i := fun i ↦ by
      obtain ⟨m', c', hp', hd'⟩ := (realize_base2mSeqFormula_iff _ _ _).mp (hw i)
      obtain ⟨rfl, rfl⟩ := pairFormula_inj_M hp' hp_w'; exact hd'
    have henv : ∀ i : Fin k,
        modM (divM code_env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i := fun i ↦ by
      obtain ⟨y, _, h12⟩ := hcopy (i.val : M) (natCast_strictMono_M i.isLt).le
        (natCast_strictMono_M i.isLt)
      obtain ⟨h1, h2⟩ :=
        (hcopy_step c d E (pow2 E) (k : M) m0 code0 w0 m_env code_env B_env (i.val : M) y).mp h12
      rw [realize_bdSeqAtFormula_iff hexpW'] at h1 h2
      rw [h2.2.2, ← h1.2.2, henv0 i]
    rw [realize_bdTermEvalFormula_iff hexpW'] at hbe'
    obtain ⟨m_t, _, L_t, _, code_t, _, j, hj, entry, _, htab, ⟨_, _, hmod⟩, hp⟩ := hbe'
    exact bdTermTableFormula_sound hexpW' xs henv htab t hj (hmod ▸ hp)
  · rintro rfl
    obtain ⟨⟨m0, code0⟩, hp_w, _⟩ := (existsUnique_unpair_of_models_iDelta0 w).exists
    have henv0 : ∀ i : Fin k,
        modM (divM code0 (pow2 (m0 * (i.val : M)))) (pow2 m0) = xs i := fun i ↦ by
      obtain ⟨m', c', hp', hd'⟩ := (realize_base2mSeqFormula_iff _ _ _).mp (hw i)
      obtain ⟨rfl, rfl⟩ := pairFormula_inj_M hp' hp_w; exact hd'
    let V : M := maxFin xs
    have hV : ∀ i : Fin k, xs i ≤ V := le_maxFin xs
    let m_env : M := V + 1
    have hxs_pow : ∀ i : Fin k, xs i < pow2 m_env := fun i ↦
      (hV i).trans_lt ((lt_add_of_pos_right V zero_lt_one).trans (lt_pow2 m_env))
    obtain ⟨code_env, hc_env, hdig_env⟩ := exists_clean_env_code xs m_env hxs_pow
    let B : M := ((Language.encodeTerm t : ℕ) : M) + (V + 2) ^ termBoundDeg t + 1
    have htB : ((Language.encodeTerm t : ℕ) : M) < B :=
      (le_self_add : ((Language.encodeTerm t : ℕ) : M) ≤
        ((Language.encodeTerm t : ℕ) : M) + (V + 2) ^ termBoundDeg t).trans_lt
        (lt_add_of_pos_right _ zero_lt_one)
    have hvB : (V + 2) ^ termBoundDeg t < B :=
      (le_add_self : (V + 2) ^ termBoundDeg t ≤
        ((Language.encodeTerm t : ℕ) : M) + (V + 2) ^ termBoundDeg t).trans_lt
        (lt_add_of_pos_right _ zero_lt_one)
    let m_t : M := 2 * B
    have hB2 : B * B ≤ pow2 m_t := by
      dsimp [m_t]; rw [two_mul, pow2_add]
      exact mul_le_mul (lt_pow2 B).le (lt_pow2 B).le zero_le (pow2_pos B).le
    let L : M := (termTableLen t : M)
    let E : M := m0 * (k : M) + m0 + m_env * (k : M) + m_env + m_t * L + m_t + L
    obtain ⟨c, d, hexpW⟩ := (realize_expGraphFormula_iff E (pow2 E)).mp (pow2_spec E)
    have hm0E : m0 ≤ E := le_add_self.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add))))
    have hm_envE : m_env ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    have hm_tE : m_t ≤ E := le_add_self.trans le_self_add
    have hLE : m_t * L ≤ E := le_add_self.trans (le_self_add.trans le_self_add)
    have hL_lt : L ≤ E := le_add_self
    have hmc : pow2 m_t ≤ c := (pow2_mono hm_tE).trans (pow2_le_of_expWitness hexpW le_rfl).1
    have hc_pow : pow2 (m_t * L) ≤ c :=
      (pow2_mono hLE).trans (pow2_le_of_expWitness hexpW le_rfl).1
    have henvE : ∀ i : Fin k, m_env ≤ E ∧ m_env * (i.val : M) ≤ E ∧
        modM (divM code_env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i := fun i ↦
      ⟨hm_envE, (mul_le_mul_of_nonneg_left (natCast_strictMono_M i.isLt).le zero_le).trans
        (le_add_self.trans (le_self_add.trans (le_self_add.trans
          (le_self_add.trans le_self_add)))), hdig_env i⟩
    obtain ⟨code_t, hct_lt, htab, hp_t⟩ :=
      exists_bdTermTable_of_term hexpW xs henvE hV hB2 hmc t htB hvB hm_tE hLE
    have hLpos := termTableLen_pos t
    let j : M := ((termTableLen t - 1 : ℕ) : M)
    have hj_lt : j < L := natCast_strictMono_M (by omega)
    have hj_le : m_t * j ≤ E := (mul_le_mul_of_nonneg_left hj_lt.le zero_le).trans hLE
    let entry := modM (divM code_t (pow2 (m_t * j))) (pow2 m_t)
    have hent_le : entry ≤ c := ((divMod_spec (pow2_pos m_t)).1.le).trans hmc
    have hbe_ok : bdTermEvalFormula.Realize Empty.elim ![c, d, E, (k : M), m_env, code_env,
        ((Language.encodeTerm t : ℕ) : M), t.realize (Sum.elim Empty.elim xs)] := by
      rw [realize_bdTermEvalFormula_iff hexpW]
      exact ⟨m_t, hm_tE, L, hL_lt, code_t, hct_lt.le.trans hc_pow, j, hj_lt, entry, hent_le,
        htab, ⟨hm_tE, hj_le, rfl⟩, hp_t⟩
    obtain ⟨hexpW', hp_e', hp_w', hexpB', hbe'⟩ :=
      (houter c d E (pow2 E) (k : M) m0 code0 w m_env code_env (pow2 (m_env * (k : M)))).mpr
        ⟨hexpW, hpw, hp_w, pow2_spec _, hbe_ok⟩
    refine ⟨c, d, E, pow2 E, (k : M), m0, code0, w, m_env, code_env, pow2 (m_env * (k : M)),
      ⟨⟨⟨⟨⟨⟨hexpW', hp_e'⟩, hp_w'⟩, hexpB'⟩, hc_env⟩, ?_⟩, hbe'⟩⟩
    intro i_M _ hi_M
    obtain ⟨i, rfl⟩ := lt_natCast_iff_M.mp hi_M
    have hmi0 : m0 * (i.val : M) ≤ E :=
      (mul_le_mul_of_nonneg_left (natCast_strictMono_M i.isLt).le zero_le).trans
        (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
          (le_self_add.trans le_self_add)))))
    refine ⟨xs i, (hxs_pow i).le.trans
        ((pow2_mono hm_envE).trans (pow2_le_of_expWitness hexpW le_rfl).1), ?_⟩
    exact (hcopy_step c d E (pow2 E) (k : M) m0 code0 w m_env code_env
      (pow2 (m_env * (k : M))) (i.val : M) (xs i)).mpr
      ⟨(realize_bdSeqAtFormula_iff hexpW).mpr ⟨hm0E, hmi0, henv0 i⟩,
       (realize_bdSeqAtFormula_iff hexpW).mpr (henvE i)⟩

end TermEval

end FirstOrder.Arithmetic
