module

public import PaperLib.ModelTheory.SequentialTheory.ArithTermEval
public import PaperLib.ModelTheory.SequentialTheory.Hierarchy

import TauCeti.ModelTheory.Semantics

/-!
# Bounded $\Delta_0$-Satisfaction Tables in $\mathrm{I}\Delta_0 + \mathsf{Exp}$

This module defines the internal bounded $\Delta_0$-satisfaction-table formulas
(`quadPackFormula`, `tableEntryFormula`, `atomSatBranch`, `impSatBranch`, `bdQuantSatBranch`,
`bdDelta0SatStepFormula`, `bdDelta0SatTableFormula`, `bdDelta0SatFormula`) in
`FirstOrder.Language.arithmetic` for compatible models of `FirstOrder.Arithmetic.iDelta0ExpTheory`,
establishes their realization characterizations, proves table soundness
(`bdDelta0SatTableFormula_sound`), and provides table concatenation and zero-padding combinators
(`bdDelta0SatTableFormula_concat`, `bdDelta0SatTableFormula_pad`).

## Main declarations

- `FirstOrder.Arithmetic.quadPackFormula`, `FirstOrder.Arithmetic.tableEntryFormula`:
  bounded $\Delta_0$ quadruple packing and satisfaction-table entry extraction.
- `FirstOrder.Arithmetic.atomSatBranch`, `FirstOrder.Arithmetic.impSatBranch`,
  `FirstOrder.Arithmetic.bdQuantSatBranch`, `FirstOrder.Arithmetic.bdDelta0SatStepFormula`,
  `FirstOrder.Arithmetic.bdDelta0SatTableFormula`, `FirstOrder.Arithmetic.bdDelta0SatFormula`:
  bounded $\Delta_0$ satisfaction-table formulas.
- `FirstOrder.Arithmetic.bdDelta0SatTableFormula_sound`:
  soundness of bounded $\Delta_0$-satisfaction tables on `IsOrderDelta0` formulas.
- `FirstOrder.Arithmetic.bdDelta0SatTableFormula_concat`,
  `FirstOrder.Arithmetic.bdDelta0SatTableFormula_pad`:
  combinators for concatenating and zero-padding bounded satisfaction tables.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language Structure BoundedFormula

section Delta0TableFormulas

/-! ### 1. Quadruple Coding and Bounded Satisfaction-Table Formulas -/

/-- $\Delta_0$-formula `quadPackFormula` (`&0 = c, &1 = k, &2 = env, &3 = v, &4 = entry`)
packing a quadruple `(c, k, env, v)` via nested `pairFormula` into `entry`. -/
def quadPackFormula : Language.arithmetic.BoundedFormula Empty 5 :=
  bdExLe (&4) (bdExLe (&4) (
    pairFormula.substBound ![&0, &1, &5] ⊓
    pairFormula.substBound ![&2, &3, &6] ⊓
    pairFormula.substBound ![&5, &6, &4]))

theorem quadPackFormula_def :
    quadPackFormula =
      bdExLe (&4) (bdExLe (&4) (
        pairFormula.substBound ![&0, &1, &5] ⊓
        pairFormula.substBound ![&2, &3, &6] ⊓
        pairFormula.substBound ![&5, &6, &4])) :=
  rfl

/-- `quadPackFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_quadPackFormula : quadPackFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (((isOrderDelta0_pairFormula.substBound _).inf
    (isOrderDelta0_pairFormula.substBound _)).inf (isOrderDelta0_pairFormula.substBound _)))

/-- $\Delta_0$-formula `tableEntryFormula` (`&0..&6 = c, d, E, m_env, m_s, L_s, code_s`, `&7 = j`,
`&8..&11 = c', k', env', v'`) asserting entry `j` of `code_s` unpacks to `(c', k', env', v')`. -/
def tableEntryFormula : Language.arithmetic.BoundedFormula Empty 12 :=
  bdExLe (&0) (
    bdSeqAtFormula.substBound ![&0, &1, &2, &4, &6, &7, &12] ⊓
    quadPackFormula.substBound ![&8, &9, &10, &11, &12])

theorem tableEntryFormula_def :
    tableEntryFormula =
      bdExLe (&0) (
        bdSeqAtFormula.substBound ![&0, &1, &2, &4, &6, &7, &12] ⊓
        quadPackFormula.substBound ![&8, &9, &10, &11, &12]) :=
  rfl

/-- `tableEntryFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_tableEntryFormula : tableEntryFormula.IsOrderDelta0 :=
  .bdExLe _ ((isOrderDelta0_bdSeqAtFormula.substBound _).inf
    (isOrderDelta0_quadPackFormula.substBound _))

/-- Atomic branch helper (`isLe = false` for `=`, `isLe = true` for `≤`) for
`bdDelta0SatStepFormula` (`&0..&11 = c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j`). -/
def atomSatBranch (isLe : Bool) : Language.arithmetic.BoundedFormula Empty 12 :=
  bdExLe (&8) (bdExLe (&8) (bdExLe (&0) (bdExLe (&0) (
    (if isLe then
      isLeCodeArithFormula.substBound ![&8, &12, &13] ⊓ ((&11 =' 1) ⇔ Term.le (&14) (&15))
     else
      isEqCodeArithFormula.substBound ![&8, &12, &13] ⊓ ((&11 =' 1) ⇔ (&14 =' &15))) ⊓
    bdTermEvalFormula.substBound ![&0, &1, &2, &9, &3, &10, &12, &14] ⊓
    bdTermEvalFormula.substBound ![&0, &1, &2, &9, &3, &10, &13, &15]))))

theorem atomSatBranch_def (isLe : Bool) :
    atomSatBranch isLe =
      bdExLe (&8) (bdExLe (&8) (bdExLe (&0) (bdExLe (&0) (
        (if isLe then
          isLeCodeArithFormula.substBound ![&8, &12, &13] ⊓ ((&11 =' 1) ⇔ Term.le (&14) (&15))
         else
          isEqCodeArithFormula.substBound ![&8, &12, &13] ⊓ ((&11 =' 1) ⇔ (&14 =' &15))) ⊓
        bdTermEvalFormula.substBound ![&0, &1, &2, &9, &3, &10, &12, &14] ⊓
        bdTermEvalFormula.substBound ![&0, &1, &2, &9, &3, &10, &13, &15])))) :=
  rfl

/-- `atomSatBranch isLe` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_atomSatBranch (isLe : Bool) : (atomSatBranch isLe).IsOrderDelta0 := by
  dsimp only [atomSatBranch]
  refine .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (IsOrderDelta0.inf (IsOrderDelta0.inf ?_
    (isOrderDelta0_bdTermEvalFormula.substBound _))
    (isOrderDelta0_bdTermEvalFormula.substBound _)))))
  cases isLe
  · exact (isOrderDelta0_isEqCodeArithFormula.substBound _).inf
      ((isOrderDelta0_bdEqual_M _ _).iff (isOrderDelta0_bdEqual_M _ _))
  · exact (isOrderDelta0_isLeCodeArithFormula.substBound _).inf
      ((isOrderDelta0_bdEqual_M _ _).iff (isOrderDelta0_term_le_M _ _))

/-- Implication branch helper for `bdDelta0SatStepFormula`
(`&0..&11 = c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j`). -/
def impSatBranch : Language.arithmetic.BoundedFormula Empty 12 :=
  bdExLe (&8) (bdExLe (&8) (bdExLe (&7) (Term.lt (L := Language.arithmetic) (&14) (&7) ⊓
    bdExLe (&7) (Term.lt (L := Language.arithmetic) (&15) (&7) ⊓
      bdExLe 1 (bdExLe 1 (
        isImpCodeArithFormula.substBound ![&8, &12, &13] ⊓
        tableEntryFormula.substBound ![&0, &1, &2, &3, &4, &5, &6, &14, &12, &9, &10, &16] ⊓
        tableEntryFormula.substBound ![&0, &1, &2, &3, &4, &5, &6, &15, &13, &9, &10, &17] ⊓
        ((&11 =' 1) ⇔ ((&16 =' 1) ⟹ (&17 =' 1)))))))))

theorem impSatBranch_def :
    impSatBranch =
      bdExLe (&8) (bdExLe (&8) (bdExLe (&7) (Term.lt (L := Language.arithmetic) (&14) (&7) ⊓
        bdExLe (&7) (Term.lt (L := Language.arithmetic) (&15) (&7) ⊓
          bdExLe 1 (bdExLe 1 (
            isImpCodeArithFormula.substBound ![&8, &12, &13] ⊓
            tableEntryFormula.substBound
              ![&0, &1, &2, &3, &4, &5, &6, &14, &12, &9, &10, &16] ⊓
            tableEntryFormula.substBound
              ![&0, &1, &2, &3, &4, &5, &6, &15, &13, &9, &10, &17] ⊓
            ((&11 =' 1) ⇔ ((&16 =' 1) ⟹ (&17 =' 1))))))))) :=
  rfl

/-- `impSatBranch` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_impSatBranch : impSatBranch.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _ ((isOrderDelta0_term_lt_M _ _).inf
    (.bdExLe _ ((isOrderDelta0_term_lt_M _ _).inf (.bdExLe _ (.bdExLe _
      ((((isOrderDelta0_isImpCodeArithFormula.substBound _).inf
        (isOrderDelta0_tableEntryFormula.substBound _)).inf
        (isOrderDelta0_tableEntryFormula.substBound _)).inf
        ((isOrderDelta0_bdEqual_M _ _).iff
          ((isOrderDelta0_bdEqual_M _ _).imp (isOrderDelta0_bdEqual_M _ _)))))))))))

/-- Bounded-quantifier branch helper (`isEx = false` for `bdAllLe`, `isEx = true` for `bdExLe`)
for `bdDelta0SatStepFormula`
(`&0..&11 = c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j`). -/
def bdQuantSatBranch (isEx : Bool) : Language.arithmetic.BoundedFormula Empty 12 :=
  bdExLe (&8) (bdExLe (&8) (bdExLe (&0) (bdExLe (&0) (bdExLe (&0) (
    (if isEx then isBdExCodeArithFormula else isBdAllCodeArithFormula).substBound
      ![&8, &9, &12, &13] ⊓
    bdTermEvalFormula.substBound ![&0, &1, &2, &9, &3, &10, &12, &14] ⊓
    Term.le (L := Language.arithmetic) (&3) (&2) ⊓
    Term.le (L := Language.arithmetic) (&3 * &9) (&2) ⊓
    betaRemFormula.substBound ![&0, &1, &3, &16] ⊓
    betaRemFormula.substBound ![&0, &1, &3 * &9, &15] ⊓
    Term.lt (L := Language.arithmetic) (&14) (&16) ⊓
    Term.lt (L := Language.arithmetic) (&10) (&15) ⊓
    (let child (want : Language.arithmetic.Term (Empty ⊕ Fin 19)) :=
      bdExLe (&7) (Term.lt (L := Language.arithmetic) (&18) (&7) ⊓
        tableEntryFormula.substBound
          ![&0, &1, &2, &3, &4, &5, &6, &18, &13, &9 + 1, &10 + &17 * &15, want])
     if isEx then
      ((&11 =' 1) ⊓ bdExLe (&14) (child 1)) ⊔ ((&11 =' 0) ⊓ bdAllLe (&14) (child 0))
     else
      ((&11 =' 1) ⊓ bdAllLe (&14) (child 1)) ⊔ ((&11 =' 0) ⊓ bdExLe (&14) (child 0))))))))

theorem bdQuantSatBranch_def (isEx : Bool) :
    bdQuantSatBranch isEx =
      bdExLe (&8) (bdExLe (&8) (bdExLe (&0) (bdExLe (&0) (bdExLe (&0) (
        (if isEx then isBdExCodeArithFormula else isBdAllCodeArithFormula).substBound
          ![&8, &9, &12, &13] ⊓
        bdTermEvalFormula.substBound ![&0, &1, &2, &9, &3, &10, &12, &14] ⊓
        Term.le (L := Language.arithmetic) (&3) (&2) ⊓
        Term.le (L := Language.arithmetic) (&3 * &9) (&2) ⊓
        betaRemFormula.substBound ![&0, &1, &3, &16] ⊓
        betaRemFormula.substBound ![&0, &1, &3 * &9, &15] ⊓
        Term.lt (L := Language.arithmetic) (&14) (&16) ⊓
        Term.lt (L := Language.arithmetic) (&10) (&15) ⊓
        (let child (want : Language.arithmetic.Term (Empty ⊕ Fin 19)) :=
          bdExLe (&7) (Term.lt (L := Language.arithmetic) (&18) (&7) ⊓
            tableEntryFormula.substBound
              ![&0, &1, &2, &3, &4, &5, &6, &18, &13, &9 + 1, &10 + &17 * &15, want])
         if isEx then
          ((&11 =' 1) ⊓ bdExLe (&14) (child 1)) ⊔ ((&11 =' 0) ⊓ bdAllLe (&14) (child 0))
         else
          ((&11 =' 1) ⊓ bdAllLe (&14) (child 1)) ⊔
            ((&11 =' 0) ⊓ bdExLe (&14) (child 0)))))))) :=
  rfl

/-- `bdQuantSatBranch isEx` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_bdQuantSatBranch (isEx : Bool) : (bdQuantSatBranch isEx).IsOrderDelta0 := by
  dsimp only [bdQuantSatBranch]
  refine .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _
    (IsOrderDelta0.inf (IsOrderDelta0.inf (IsOrderDelta0.inf (IsOrderDelta0.inf
      (IsOrderDelta0.inf (IsOrderDelta0.inf (IsOrderDelta0.inf (IsOrderDelta0.inf ?_
      (isOrderDelta0_bdTermEvalFormula.substBound _))
      (isOrderDelta0_term_le_M _ _)) (isOrderDelta0_term_le_M _ _))
      (isOrderDelta0_betaRemFormula.substBound _))
      (isOrderDelta0_betaRemFormula.substBound _))
      (isOrderDelta0_term_lt_M _ _)) (isOrderDelta0_term_lt_M _ _)) ?_)))))
  · cases isEx
    · exact isOrderDelta0_isBdAllCodeArithFormula.substBound _
    · exact isOrderDelta0_isBdExCodeArithFormula.substBound _
  · have hc : ∀ w : Language.arithmetic.Term (Empty ⊕ Fin 19),
        (bdExLe (&7) (Term.lt (L := Language.arithmetic) (&18) (&7) ⊓
          tableEntryFormula.substBound
            ![&0, &1, &2, &3, &4, &5, &6, &18, &13, &9 + 1, &10 + &17 * &15, w])).IsOrderDelta0 :=
      fun _ ↦ .bdExLe _ ((isOrderDelta0_term_lt_M _ _).inf
        (isOrderDelta0_tableEntryFormula.substBound _))
    cases isEx
    · exact ((isOrderDelta0_bdEqual_M _ _).inf (.bdAllLe _ (hc 1))).sup
        ((isOrderDelta0_bdEqual_M _ _).inf (.bdExLe _ (hc 0)))
    · exact ((isOrderDelta0_bdEqual_M _ _).inf (.bdExLe _ (hc 1))).sup
        ((isOrderDelta0_bdEqual_M _ _).inf (.bdAllLe _ (hc 0)))

/-- $\Delta_0$-formula `bdDelta0SatStepFormula` (`&0..&7 = c, d, E, m_env, m_s, L_s, code_s, j`)
checking that entry `j` of `code_s` is a valid `(c_j, k_j, env_j, v_j)` satisfaction tuple. -/
def bdDelta0SatStepFormula : Language.arithmetic.BoundedFormula Empty 8 :=
  bdExLe (&0) (bdExLe (&0) (bdExLe (&0) (bdExLe 1 (
    tableEntryFormula.substBound ![&0, &1, &2, &3, &4, &5, &6, &7, &8, &9, &10, &11] ⊓
    ((&11 =' 0) ⊔ (&11 =' 1)) ⊓
    (((&8 =' 0) ⊓ (&11 =' 0)) ⊔
     atomSatBranch false ⊔
     atomSatBranch true ⊔
     impSatBranch ⊔
     bdQuantSatBranch false ⊔
     bdQuantSatBranch true)))))

theorem bdDelta0SatStepFormula_def :
    bdDelta0SatStepFormula =
      bdExLe (&0) (bdExLe (&0) (bdExLe (&0) (bdExLe 1 (
        tableEntryFormula.substBound ![&0, &1, &2, &3, &4, &5, &6, &7, &8, &9, &10, &11] ⊓
        ((&11 =' 0) ⊔ (&11 =' 1)) ⊓
        (((&8 =' 0) ⊓ (&11 =' 0)) ⊔
         atomSatBranch false ⊔
         atomSatBranch true ⊔
         impSatBranch ⊔
         bdQuantSatBranch false ⊔
         bdQuantSatBranch true))))) :=
  rfl

/-- `bdDelta0SatStepFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_bdDelta0SatStepFormula : bdDelta0SatStepFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _
    (((isOrderDelta0_tableEntryFormula.substBound _).inf
      ((isOrderDelta0_bdEqual_M _ _).sup (isOrderDelta0_bdEqual_M _ _))).inf
    (((((((isOrderDelta0_bdEqual_M _ _).inf (isOrderDelta0_bdEqual_M _ _)).sup
      (isOrderDelta0_atomSatBranch false)).sup (isOrderDelta0_atomSatBranch true)).sup
      isOrderDelta0_impSatBranch).sup (isOrderDelta0_bdQuantSatBranch false)).sup
      (isOrderDelta0_bdQuantSatBranch true))))))

/-- $\Delta_0$-formula `bdDelta0SatTableFormula` (`&0..&6 = c, d, E, m_env, m_s, L_s, code_s`)
checking `bdDelta0SatStepFormula` for all `j < L_s`. -/
def bdDelta0SatTableFormula : Language.arithmetic.BoundedFormula Empty 7 :=
  bdAllLe (&5) (Term.lt (L := Language.arithmetic) (&7) (&5) ⟹ bdDelta0SatStepFormula)

theorem bdDelta0SatTableFormula_def :
    bdDelta0SatTableFormula =
      bdAllLe (&5) (Term.lt (L := Language.arithmetic) (&7) (&5) ⟹ bdDelta0SatStepFormula) :=
  rfl

/-- `bdDelta0SatTableFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_bdDelta0SatTableFormula : bdDelta0SatTableFormula.IsOrderDelta0 :=
  .bdAllLe _ ((isOrderDelta0_term_lt_M _ _).imp isOrderDelta0_bdDelta0SatStepFormula)

/-- $\Delta_0$-formula `bdDelta0SatFormula`
(`&0..&7 = c, d, E, m_env, c_φ, k_φ, code_env, val`) asserting existence of a bounded
$\Delta_0$-satisfaction table containing entry `(c_φ, k_φ, code_env, val)`. -/
def bdDelta0SatFormula : Language.arithmetic.BoundedFormula Empty 8 :=
  bdExLe (&2) (bdExLe (&2) (bdExLe (&0) (bdExLe (&9) (
    Term.lt (L := Language.arithmetic) (&11) (&9) ⊓
    bdDelta0SatTableFormula.substBound ![&0, &1, &2, &3, &8, &9, &10] ⊓
    tableEntryFormula.substBound ![&0, &1, &2, &3, &8, &9, &10, &11, &4, &5, &6, &7]))))

theorem bdDelta0SatFormula_def :
    bdDelta0SatFormula =
      bdExLe (&2) (bdExLe (&2) (bdExLe (&0) (bdExLe (&9) (
        Term.lt (L := Language.arithmetic) (&11) (&9) ⊓
        bdDelta0SatTableFormula.substBound ![&0, &1, &2, &3, &8, &9, &10] ⊓
        tableEntryFormula.substBound ![&0, &1, &2, &3, &8, &9, &10, &11, &4, &5, &6, &7])))) :=
  rfl

/-- `bdDelta0SatFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_bdDelta0SatFormula : bdDelta0SatFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (((isOrderDelta0_term_lt_M _ _).inf
    (isOrderDelta0_bdDelta0SatTableFormula.substBound _)).inf
    (isOrderDelta0_tableEntryFormula.substBound _)))))

end Delta0TableFormulas

section RealizationAndSoundness

/-! ### 2. Realization Equivalences and Table Soundness -/

lemma realize_quadPackFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c k env v entry : M) :
    quadPackFormula.Realize Empty.elim ![c, k, env, v, entry] ↔
      ∃ p₁ ≤ entry, ∃ p₂ ≤ entry,
        pairFormula.Realize Empty.elim ![c, k, p₁] ∧
        pairFormula.Realize Empty.elim ![env, v, p₂] ∧
        pairFormula.Realize Empty.elim ![p₁, p₂, entry] := by
  rw [quadPackFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
    realize_bvar_M, fin_snoc_5, fin_snoc_6]
  refine exists_congr fun p₁ ↦ and_congr_right fun _ ↦ exists_congr fun p₂ ↦
    and_congr_right fun _ ↦ ?_
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨⟨a, b⟩, c⟩⟩

lemma quadPack_le_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {c k env v entry : M}
    (h : quadPackFormula.Realize Empty.elim ![c, k, env, v, entry]) :
    c ≤ entry ∧ k ≤ entry ∧ env ≤ entry ∧ v ≤ entry := by
  obtain ⟨_, hp1, _, hp2, h1, h2, _⟩ := (realize_quadPackFormula_iff c k env v entry).mp h
  have l1 := pairFormula_le_M h1; have l2 := pairFormula_le_M h2
  exact ⟨l1.1.trans hp1, l1.2.trans hp1, l2.1.trans hp2, l2.2.trans hp2⟩

lemma quadPack_inj_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0Theory]
    {c₁ k₁ env₁ v₁ c₂ k₂ env₂ v₂ entry : M}
    (h₁ : quadPackFormula.Realize Empty.elim ![c₁, k₁, env₁, v₁, entry])
    (h₂ : quadPackFormula.Realize Empty.elim ![c₂, k₂, env₂, v₂, entry]) :
    c₁ = c₂ ∧ k₁ = k₂ ∧ env₁ = env₂ ∧ v₁ = v₂ := by
  obtain ⟨_, _, _, _, a1, a2, a3⟩ :=
    (realize_quadPackFormula_iff c₁ k₁ env₁ v₁ entry).mp h₁
  obtain ⟨_, _, _, _, b1, b2, b3⟩ :=
    (realize_quadPackFormula_iff c₂ k₂ env₂ v₂ entry).mp h₂
  obtain ⟨rfl, rfl⟩ := pairFormula_inj_M a3 b3
  obtain ⟨rfl, rfl⟩ := pairFormula_inj_M a1 b1
  obtain ⟨rfl, rfl⟩ := pairFormula_inj_M a2 b2
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma exists_quadPack_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] (c k env v : M) :
    ∃ entry : M, quadPackFormula.Realize Empty.elim ![c, k, env, v, entry] := by
  obtain ⟨p₁, hp₁⟩ := exists_pair_M c k
  obtain ⟨p₂, hp₂⟩ := exists_pair_M env v
  obtain ⟨entry, hent⟩ := exists_pair_M p₁ p₂
  have l3 := pairFormula_le_M hent
  exact ⟨entry, (realize_quadPackFormula_iff c k env v entry).mpr
    ⟨p₁, l3.1, p₂, l3.2, hp₁, hp₂, hent⟩⟩

lemma quadPack_lt_pow4_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] {c k env v entry B : M}
    (hq : quadPackFormula.Realize Empty.elim ![c, k, env, v, entry])
    (hc : c < pow2 B) (hk : k < pow2 B) (he : env < pow2 B) (hv : v < pow2 B) :
    entry < pow2 (4 * B) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨p₁, _, p₂, _, h1, h2, h3⟩ := (realize_quadPackFormula_iff c k env v entry).mp hq
  have hp1 : p₁ < pow2 (2 * B) := by rw [two_mul, pow2_add]; exact pair_lt_sq_M h1 hc hk
  have hp2 : p₂ < pow2 (2 * B) := by rw [two_mul, pow2_add]; exact pair_lt_sq_M h2 he hv
  rw [show (4 : M) * B = 2 * B + 2 * B by ring, pow2_add]
  exact pair_lt_sq_M h3 hp1 hp2

lemma realize_tableEntryFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L_s code_s j c' k' env' v' : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d]) :
    tableEntryFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j, c', k', env', v'] ↔
      ∃ entry ≤ c,
        (m_s ≤ E ∧ m_s * j ≤ E ∧ modM (divM code_s (pow2 (m_s * j))) (pow2 m_s) = entry) ∧
        quadPackFormula.Realize Empty.elim ![c', k', env', v', entry] := by
  rw [tableEntryFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_bvar_M, snoc_vecCons_M,
    snoc_vecEmpty_M]
  refine exists_congr fun entry ↦ and_congr_right fun _ ↦ ?_
  have h1 : (fun i : Fin 7 ↦ (![&0, &1, &2, &4, &6, &7, &12] i :
      Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j, c', k', env', v', entry])) =
      ![c, d, E, m_s, code_s, j, entry] := by ext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 5 ↦ (![&8, &9, &10, &11, &12] i :
      Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j, c', k', env', v', entry])) =
      ![c', k', env', v', entry] := by ext i; fin_cases i <;> rfl
  rw [realize_substBound, h1, realize_bdSeqAtFormula_iff hw, realize_substBound, h2]

lemma tableEntryFormula_of_lt_entry {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L_s code_s j c' k' env' v' entry : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (hmE : m_s ≤ E) (hmj : m_s * j ≤ E) (hmc : pow2 m_s ≤ c) (he_lt : entry < pow2 m_s)
    (hd : modM (divM code_s (pow2 (m_s * j))) (pow2 m_s) = entry)
    (hq : quadPackFormula.Realize Empty.elim ![c', k', env', v', entry]) :
    tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j, c', k', env', v'] :=
  (realize_tableEntryFormula_iff hw).mpr ⟨entry, he_lt.le.trans hmc, ⟨hmE, hmj, hd⟩, hq⟩

lemma tableEntryFormula_unique {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L_s code_s j c₁ k₁ env₁ v₁ c₂ k₂ env₂ v₂ : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (h₁ : tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j, c₁, k₁, env₁, v₁])
    (h₂ : tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j, c₂, k₂, env₂, v₂]) :
    c₁ = c₂ ∧ k₁ = k₂ ∧ env₁ = env₂ ∧ v₁ = v₂ := by
  obtain ⟨_, _, ⟨_, _, rfl⟩, hq₁⟩ := (realize_tableEntryFormula_iff hw).mp h₁
  obtain ⟨_, _, ⟨_, _, hmod₂⟩, hq₂⟩ := (realize_tableEntryFormula_iff hw).mp h₂
  rw [hmod₂] at hq₁
  exact quadPack_inj_M hq₁ hq₂

lemma realize_atomSatBranch_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (isLe : Bool)
    {c d E m_env m_s L_s code_s j c_j k_j env_j v_j : M} :
    (atomSatBranch isLe).Realize Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] ↔
      ∃ t₁ ≤ c_j, ∃ t₂ ≤ c_j, ∃ val₁ ≤ c, ∃ val₂ ≤ c,
        (if isLe then
          isLeCodeArithFormula.Realize Empty.elim ![c_j, t₁, t₂] ∧
            (v_j = 1 ↔ val₁ ≤ val₂)
         else
          isEqCodeArithFormula.Realize Empty.elim ![c_j, t₁, t₂] ∧
            (v_j = 1 ↔ val₁ = val₂)) ∧
        bdTermEvalFormula.Realize Empty.elim ![c, d, E, k_j, m_env, env_j, t₁, val₁] ∧
        bdTermEvalFormula.Realize Empty.elim ![c, d, E, k_j, m_env, env_j, t₂, val₂] := by
  rw [atomSatBranch_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_bvar_M, snoc_vecCons_M,
    snoc_vecEmpty_M]
  refine exists_congr fun t₁ ↦ and_congr_right fun _ ↦ exists_congr fun t₂ ↦
    and_congr_right fun _ ↦ exists_congr fun val₁ ↦ and_congr_right fun _ ↦
    exists_congr fun val₂ ↦ and_congr_right fun _ ↦ ?_
  have hc : (fun i : Fin 3 ↦ (![&8, &12, &13] i :
      Language.arithmetic.Term (Empty ⊕ Fin 16)).realize (Sum.elim Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j, t₁, t₂, val₁, val₂])) =
      ![c_j, t₁, t₂] := by ext i; fin_cases i <;> rfl
  have he1 : (fun i : Fin 8 ↦ (![&0, &1, &2, &9, &3, &10, &12, &14] i :
      Language.arithmetic.Term (Empty ⊕ Fin 16)).realize (Sum.elim Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j, t₁, t₂, val₁, val₂])) =
      ![c, d, E, k_j, m_env, env_j, t₁, val₁] := by ext i; fin_cases i <;> rfl
  have he2 : (fun i : Fin 8 ↦ (![&0, &1, &2, &9, &3, &10, &13, &15] i :
      Language.arithmetic.Term (Empty ⊕ Fin 16)).realize (Sum.elim Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j, t₁, t₂, val₁, val₂])) =
      ![c, d, E, k_j, m_env, env_j, t₂, val₂] := by ext i; fin_cases i <;> rfl
  rw [realize_substBound, he1, realize_substBound, he2, and_assoc]
  refine and_congr ?_ Iff.rfl
  cases isLe <;> simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_inf,
    realize_substBound, hc, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    Term.realize_le, realize_one, realize_bvar_M] <;> rfl

lemma realize_impSatBranch_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M]
    {c d E m_env m_s L_s code_s j c_j k_j env_j v_j : M} :
    impSatBranch.Realize Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] ↔
      ∃ c₁ ≤ c_j, ∃ c₂ ≤ c_j, ∃ j₁ < j, ∃ j₂ < j,
        ∃ v₁ ≤ (1 : M), ∃ v₂ ≤ (1 : M),
        isImpCodeArithFormula.Realize Empty.elim ![c_j, c₁, c₂] ∧
        tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j₁, c₁, k_j, env_j, v₁] ∧
        tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j₂, c₂, k_j, env_j, v₂] ∧
        (v_j = 1 ↔ (v₁ = 1 → v₂ = 1)) := by
  have hbody : ∀ c₁ c₂ j₁ j₂ v₁ v₂ : M,
      let v18 := ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
        c₁, c₂, j₁, j₂, v₁, v₂]
      (isImpCodeArithFormula.substBound ![&8, &12, &13]).Realize Empty.elim v18 ∧
      (tableEntryFormula.substBound
        ![&0, &1, &2, &3, &4, &5, &6, &14, &12, &9, &10, &16]).Realize Empty.elim v18 ∧
      (tableEntryFormula.substBound
        ![&0, &1, &2, &3, &4, &5, &6, &15, &13, &9, &10, &17]).Realize Empty.elim v18 ↔
        isImpCodeArithFormula.Realize Empty.elim ![c_j, c₁, c₂] ∧
        tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j₁, c₁, k_j, env_j, v₁] ∧
        tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j₂, c₂, k_j, env_j, v₂] := by
    intro c₁ c₂ j₁ j₂ v₁ v₂
    let v18 := ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
      c₁, c₂, j₁, j₂, v₁, v₂]
    have h1 : (fun i : Fin 3 ↦ (![&8, &12, &13] i :
        Language.arithmetic.Term (Empty ⊕ Fin 18)).realize (Sum.elim Empty.elim v18)) =
        ![c_j, c₁, c₂] := by ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 12 ↦ (![&0, &1, &2, &3, &4, &5, &6, &14, &12, &9, &10, &16] i :
        Language.arithmetic.Term (Empty ⊕ Fin 18)).realize (Sum.elim Empty.elim v18)) =
        ![c, d, E, m_env, m_s, L_s, code_s, j₁, c₁, k_j, env_j, v₁] := by
      ext i; fin_cases i <;> rfl
    have h3 : (fun i : Fin 12 ↦ (![&0, &1, &2, &3, &4, &5, &6, &15, &13, &9, &10, &17] i :
        Language.arithmetic.Term (Empty ⊕ Fin 18)).realize (Sum.elim Empty.elim v18)) =
        ![c, d, E, m_env, m_s, L_s, code_s, j₂, c₂, k_j, env_j, v₂] := by
      ext i; fin_cases i <;> rfl
    dsimp only; rw [realize_substBound, h1, realize_substBound, h2, realize_substBound, h3]
  rw [impSatBranch_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, Term.realize_lt,
    BoundedFormula.realize_iff, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    realize_one, realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  refine ⟨fun ⟨c₁, hc₁, c₂, hc₂, j₁, _, hj₁, j₂, _, hj₂,
      v₁, hv₁, v₂, hv₂, htail⟩ ↦ ?_,
    fun ⟨c₁, hc₁, c₂, hc₂, j₁, hj₁, j₂, hj₂,
      v₁, hv₁, v₂, hv₂, hi, ht1, ht2, hspec⟩ ↦ ?_⟩
  · obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := htail
    obtain ⟨hi, ht1, ht2⟩ := (hbody c₁ c₂ j₁ j₂ v₁ v₂).mp ⟨ha, hb, hc⟩
    exact ⟨c₁, hc₁, c₂, hc₂, j₁, hj₁, j₂, hj₂,
      v₁, hv₁, v₂, hv₂, hi, ht1, ht2, hd⟩
  · obtain ⟨ha, hb, hc⟩ := (hbody c₁ c₂ j₁ j₂ v₁ v₂).mpr ⟨hi, ht1, ht2⟩
    exact ⟨c₁, hc₁, c₂, hc₂, j₁, hj₁.le, hj₁, j₂, hj₂.le, hj₂,
      v₁, hv₁, v₂, hv₂, ⟨⟨⟨ha, hb⟩, hc⟩, hspec⟩⟩

lemma realize_bdQuantSatBranch_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] (isEx : Bool)
    {c d E m_env m_s L_s code_s j c_j k_j env_j v_j : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d]) :
    (bdQuantSatBranch isEx).Realize Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] ↔
      ∃ tc ≤ c_j, ∃ c₀ ≤ c_j, ∃ val_t ≤ c,
        (if isEx then isBdExCodeArithFormula.Realize Empty.elim ![c_j, k_j, tc, c₀]
         else isBdAllCodeArithFormula.Realize Empty.elim ![c_j, k_j, tc, c₀]) ∧
        bdTermEvalFormula.Realize Empty.elim ![c, d, E, k_j, m_env, env_j, tc, val_t] ∧
        m_env ≤ E ∧ m_env * k_j ≤ E ∧ val_t < pow2 m_env ∧ env_j < pow2 (m_env * k_j) ∧
        (let ok (want x : M) := ∃ j' < j, tableEntryFormula.Realize Empty.elim
           ![c, d, E, m_env, m_s, L_s, code_s, j', c₀, k_j + 1, env_j + x * pow2 (m_env * k_j),
             want]
         if isEx then
           (v_j = 1 ∧ ∃ x ≤ val_t, ok 1 x) ∨ (v_j = 0 ∧ ∀ x ≤ val_t, ok 0 x)
         else
           (v_j = 1 ∧ ∀ x ≤ val_t, ok 1 x) ∨ (v_j = 0 ∧ ∃ x ≤ val_t, ok 0 x)) := by
  have hhead : ∀ tc c₀ val_t p_k B_env : M,
      ((if isEx then isBdExCodeArithFormula else isBdAllCodeArithFormula).substBound
        ![&8, &9, &12, &13]).Realize Empty.elim ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j,
          env_j, v_j, tc, c₀, val_t, p_k, B_env] ∧
      (bdTermEvalFormula.substBound ![&0, &1, &2, &9, &3, &10, &12, &14]).Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
            tc, c₀, val_t, p_k, B_env] ∧
      (betaRemFormula.substBound ![&0, &1, &3, &16]).Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
            tc, c₀, val_t, p_k, B_env] ∧
      (betaRemFormula.substBound ![&0, &1, &3 * &9, &15]).Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
            tc, c₀, val_t, p_k, B_env] ↔
        (if isEx then isBdExCodeArithFormula.Realize Empty.elim ![c_j, k_j, tc, c₀]
         else isBdAllCodeArithFormula.Realize Empty.elim ![c_j, k_j, tc, c₀]) ∧
        bdTermEvalFormula.Realize Empty.elim ![c, d, E, k_j, m_env, env_j, tc, val_t] ∧
        betaRemFormula.Realize Empty.elim ![c, d, m_env, B_env] ∧
        betaRemFormula.Realize Empty.elim ![c, d, m_env * k_j, p_k] := by
    intro tc c₀ val_t p_k B_env
    have h1 : (fun i : Fin 4 ↦ (![&8, &9, &12, &13] i :
        Language.arithmetic.Term (Empty ⊕ Fin 17)).realize (Sum.elim Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
            tc, c₀, val_t, p_k, B_env])) =
        ![c_j, k_j, tc, c₀] := by ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 8 ↦ (![&0, &1, &2, &9, &3, &10, &12, &14] i :
        Language.arithmetic.Term (Empty ⊕ Fin 17)).realize (Sum.elim Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
            tc, c₀, val_t, p_k, B_env])) =
        ![c, d, E, k_j, m_env, env_j, tc, val_t] := by ext i; fin_cases i <;> rfl
    have h3 : (fun i : Fin 4 ↦ (![&0, &1, &3, &16] i :
        Language.arithmetic.Term (Empty ⊕ Fin 17)).realize (Sum.elim Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
            tc, c₀, val_t, p_k, B_env])) =
        ![c, d, m_env, B_env] := by ext i; fin_cases i <;> rfl
    have h4 : (fun i : Fin 4 ↦ (![&0, &1, &3 * &9, &15] i :
        Language.arithmetic.Term (Empty ⊕ Fin 17)).realize (Sum.elim Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
            tc, c₀, val_t, p_k, B_env])) =
        ![c, d, m_env * k_j, p_k] := by
      ext i; fin_cases i
      · rfl
      · rfl
      · dsimp; rw [realize_mul]; rfl
      · rfl
    cases isEx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [realize_substBound, h1, realize_substBound, h2, realize_substBound, h3,
        realize_substBound, h4]
    · simp only [↓reduceIte]
      rw [realize_substBound, h1, realize_substBound, h2, realize_substBound, h3,
        realize_substBound, h4]
  have hchild : ∀ tc c₀ val_t p_k B_env (want : Language.arithmetic.Term (Empty ⊕ Fin 19))
      (wVal : M) (hwVal : ∀ x j' : M,
        want.realize (Sum.elim Empty.elim ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j,
          env_j, v_j, tc, c₀, val_t, p_k, B_env, x, j']) = wVal) (x : M),
      (∃ j' ≤ j, j' < j ∧ (tableEntryFormula.substBound
        ![&0, &1, &2, &3, &4, &5, &6, &18, &13, &9 + 1, &10 + &17 * &15, want]).Realize
          Empty.elim ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
            tc, c₀, val_t, p_k, B_env, x, j']) ↔
        ∃ j' < j, tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j', c₀, k_j + 1, env_j + x * p_k, wVal] := by
    intro tc c₀ val_t p_k B_env want wVal hwVal x
    refine exists_congr fun j' ↦ ⟨fun ⟨_, hj', hte⟩ ↦ ⟨hj', ?_⟩,
      fun ⟨hj', hte⟩ ↦ ⟨hj'.le, hj', ?_⟩⟩
    all_goals
      have hs : (fun i : Fin 12 ↦ (![&0, &1, &2, &3, &4, &5, &6, &18, &13, &9 + 1,
          &10 + &17 * &15, want] i :
          Language.arithmetic.Term (Empty ⊕ Fin 19)).realize (Sum.elim Empty.elim
            ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j,
              tc, c₀, val_t, p_k, B_env, x, j'])) =
          ![c, d, E, m_env, m_s, L_s, code_s, j', c₀, k_j + 1, env_j + x * p_k, wVal] := by
        ext i; fin_cases i <;> first | rfl | exact hwVal x j' | simp
    · rwa [realize_substBound, hs] at hte
    · rwa [realize_substBound, hs]
  rw [bdQuantSatBranch_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, Term.realize_le, Term.realize_lt,
    realize_mul, realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M, Matrix.cons_val_zero]
  constructor
  · rintro ⟨tc, htc, c₀, hc0, val_t, hvt, p_k, _, B_env, _,
      ⟨⟨⟨⟨⟨⟨⟨⟨hc, hte⟩, hmE⟩, hmkE⟩, hbB⟩, hbp⟩, hvtB⟩, hej⟩, hq⟩⟩
    obtain ⟨hc', hte', hbB', hbp'⟩ := (hhead tc c₀ val_t p_k B_env).mp ⟨hc, hte, hbB, hbp⟩
    obtain rfl : B_env = pow2 m_env := betaRemFormula_unique hbB' (betaRem_of_expWitness_le hw hmE)
    obtain rfl : p_k = pow2 (m_env * k_j) :=
      betaRemFormula_unique hbp' (betaRem_of_expWitness_le hw hmkE)
    refine ⟨tc, htc, c₀, hc0, val_t, hvt, hc', hte', hmE, hmkE, hvtB, hej, ?_⟩
    cases isEx <;> simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_sup,
        BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_zero, realize_one,
        realize_bdAllLe, realize_bdExLe, Term.realize_lt, realize_bvar_M, snoc_vecCons_M,
        snoc_vecEmpty_M] at hq ⊢
    · rcases hq with ⟨hv1, hall⟩ | ⟨hv0, x, hx, hex⟩
      · exact Or.inl ⟨hv1, fun x hx ↦
          (hchild tc c₀ val_t (pow2 (m_env * k_j)) (pow2 m_env) 1 1
            (fun _ _ ↦ by simp) x).mp (hall x hx)⟩
      · exact Or.inr ⟨hv0, x, hx,
          (hchild tc c₀ val_t (pow2 (m_env * k_j)) (pow2 m_env) 0 0
            (fun _ _ ↦ by simp) x).mp hex⟩
    · rcases hq with ⟨hv1, x, hx, hex⟩ | ⟨hv0, hall⟩
      · exact Or.inl ⟨hv1, x, hx,
          (hchild tc c₀ val_t (pow2 (m_env * k_j)) (pow2 m_env) 1 1
            (fun _ _ ↦ by simp) x).mp hex⟩
      · exact Or.inr ⟨hv0, fun x hx ↦
          (hchild tc c₀ val_t (pow2 (m_env * k_j)) (pow2 m_env) 0 0
            (fun _ _ ↦ by simp) x).mp (hall x hx)⟩
  · rintro ⟨tc, htc, c₀, hc0, val_t, hvt, hc', hte', hmE, hmkE, hvtB, hej, hq⟩
    obtain ⟨hp_le, hbp⟩ := pow2_le_of_expWitness hw hmkE
    obtain ⟨hB_le, hbB⟩ := pow2_le_of_expWitness hw hmE
    obtain ⟨hc, hte, hbB', hbp'⟩ :=
      (hhead tc c₀ val_t (pow2 (m_env * k_j)) (pow2 m_env)).mpr ⟨hc', hte', hbB, hbp⟩
    refine ⟨tc, htc, c₀, hc0, val_t, hvt, pow2 (m_env * k_j), hp_le, pow2 m_env, hB_le,
      ⟨⟨⟨⟨⟨⟨⟨hc, hte⟩, hmE⟩, hmkE⟩, hbB'⟩, hbp'⟩, hvtB⟩, hej⟩, ?_⟩
    cases isEx <;> simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_sup,
        BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_zero, realize_one,
        realize_bdAllLe, realize_bdExLe, Term.realize_lt, realize_bvar_M, snoc_vecCons_M,
        snoc_vecEmpty_M] at hq ⊢
    · rcases hq with ⟨hv1, hall⟩ | ⟨hv0, x, hx, hex⟩
      · exact Or.inl ⟨hv1, fun x hx ↦
          (hchild tc c₀ val_t (pow2 (m_env * k_j)) (pow2 m_env) 1 1
            (fun _ _ ↦ by simp) x).mpr (hall x hx)⟩
      · exact Or.inr ⟨hv0, x, hx,
          (hchild tc c₀ val_t (pow2 (m_env * k_j)) (pow2 m_env) 0 0
            (fun _ _ ↦ by simp) x).mpr hex⟩
    · rcases hq with ⟨hv1, x, hx, hex⟩ | ⟨hv0, hall⟩
      · exact Or.inl ⟨hv1, x, hx,
          (hchild tc c₀ val_t (pow2 (m_env * k_j)) (pow2 m_env) 1 1
            (fun _ _ ↦ by simp) x).mpr hex⟩
      · exact Or.inr ⟨hv0, fun x hx ↦
          (hchild tc c₀ val_t (pow2 (m_env * k_j)) (pow2 m_env) 0 0
            (fun _ _ ↦ by simp) x).mpr (hall x hx)⟩

lemma realize_bdDelta0SatStepFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M]
    {c d E m_env m_s L_s code_s j : M} :
    bdDelta0SatStepFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j] ↔
      ∃ c_j ≤ c, ∃ k_j ≤ c, ∃ env_j ≤ c, ∃ v_j ≤ (1 : M),
        tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] ∧
        (v_j = 0 ∨ v_j = 1) ∧
        ((c_j = 0 ∧ v_j = 0) ∨
         (atomSatBranch false).Realize Empty.elim
            ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] ∨
         (atomSatBranch true).Realize Empty.elim
            ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] ∨
         impSatBranch.Realize Empty.elim
            ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] ∨
         (bdQuantSatBranch false).Realize Empty.elim
            ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] ∨
         (bdQuantSatBranch true).Realize Empty.elim
            ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j]) := by
  rw [bdDelta0SatStepFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_zero, realize_one, realize_bvar_M, snoc_vecCons_M,
    snoc_vecEmpty_M, Matrix.cons_val_zero]
  refine exists_congr fun c_j ↦ and_congr_right fun _ ↦
    exists_congr fun k_j ↦ and_congr_right fun _ ↦
    exists_congr fun env_j ↦ and_congr_right fun _ ↦
    exists_congr fun v_j ↦ and_congr_right fun _ ↦ ?_
  have ht : (tableEntryFormula.substBound
      ![&0, &1, &2, &3, &4, &5, &6, &7, &8, &9, &10, &11]).Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] ↔
      tableEntryFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] := by
    rw [realize_substBound]
    have h : (fun i : Fin 12 ↦ (![&0, &1, &2, &3, &4, &5, &6, &7, &8, &9, &10, &11] i :
        Language.arithmetic.Term (Empty ⊕ Fin 12)).realize (Sum.elim Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j])) =
        ![c, d, E, m_env, m_s, L_s, code_s, j, c_j, k_j, env_j, v_j] := by
      ext i; fin_cases i <;> rfl
    rw [h]
  rw [ht, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [or_assoc, or_assoc, or_assoc, or_assoc]; rfl

lemma realize_bdDelta0SatTableFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {c d E m_env m_s L_s code_s : M} :
    bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_s, code_s] ↔
      ∀ j < L_s, bdDelta0SatStepFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, j] := by
  simp only [bdDelta0SatTableFormula_def, realize_bdAllLe, BoundedFormula.realize_imp,
    Term.realize_lt, realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  exact ⟨fun h j hj ↦ h j hj.le hj, fun h j _ hj ↦ h j hj⟩

/-- An empty bounded $\Delta_0$-satisfaction table (`L_s = 0`) is vacuously valid. -/
@[simp]
theorem realize_bdDelta0SatTableFormula_zero {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] (c d E m_env m_s code_s : M) :
    bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, 0, code_s] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_bdDelta0SatTableFormula_iff]
  intro j hj
  exact absurd hj (not_lt_of_ge zero_le)

lemma realize_bdDelta0SatFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {c d E m_env c_φ k_φ code_env val : M} :
    bdDelta0SatFormula.Realize Empty.elim ![c, d, E, m_env, c_φ, k_φ, code_env, val] ↔
      ∃ m_s ≤ E, ∃ L_s ≤ E, ∃ code_s ≤ c, ∃ j < L_s,
        bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_s, code_s] ∧
        tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j, c_φ, k_φ, code_env, val] := by
  rw [bdDelta0SatFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, Term.realize_lt, realize_bvar_M,
    snoc_vecCons_M, snoc_vecEmpty_M]
  refine exists_congr fun m_s ↦ and_congr_right fun _ ↦ exists_congr fun L_s ↦
    and_congr_right fun _ ↦ exists_congr fun code_s ↦ and_congr_right fun _ ↦
    exists_congr fun j ↦ ?_
  have h1 : (fun i : Fin 7 ↦ (![&0, &1, &2, &3, &8, &9, &10] i :
      Language.arithmetic.Term (Empty ⊕ Fin 12)).realize (Sum.elim Empty.elim
        ![c, d, E, m_env, c_φ, k_φ, code_env, val, m_s, L_s, code_s, j])) =
      ![c, d, E, m_env, m_s, L_s, code_s] := by ext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 12 ↦ (![&0, &1, &2, &3, &8, &9, &10, &11, &4, &5, &6, &7] i :
      Language.arithmetic.Term (Empty ⊕ Fin 12)).realize (Sum.elim Empty.elim
        ![c, d, E, m_env, c_φ, k_φ, code_env, val, m_s, L_s, code_s, j])) =
      ![c, d, E, m_env, m_s, L_s, code_s, j, c_φ, k_φ, code_env, val] := by
    ext i; fin_cases i <;> rfl
  rw [realize_substBound, h1, realize_substBound, h2]
  exact ⟨fun ⟨_, ⟨hj, htab⟩, hte⟩ ↦ ⟨hj, htab, hte⟩, fun ⟨hj, htab, hte⟩ ↦ ⟨hj.le, ⟨hj, htab⟩, hte⟩⟩

private lemma bdTermEvalFormula_sound {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env : M} (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    {k : ℕ} (xs : Fin k → M) {env : M} (val : M)
    (henv : ∀ i : Fin k, modM (divM env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (hbe : bdTermEvalFormula.Realize Empty.elim
      ![c, d, E, (k : M), m_env, env, ((Language.encodeTerm t : ℕ) : M), val]) :
    val = t.realize (Sum.elim Empty.elim xs) := by
  rw [realize_bdTermEvalFormula_iff hw] at hbe
  obtain ⟨_, _, _, _, _, _, j, hj, _, _, htab, ⟨_, _, hmod⟩, hp⟩ := hbe
  exact bdTermTableFormula_sound hw xs henv htab t hj (hmod ▸ hp)

lemma modM_divM_snoc {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] {k : ℕ} {xs : Fin k → M}
    {m_env env x : M} (henvB : env < pow2 (m_env * (k : M))) (hx : x < pow2 m_env)
    (henv : ∀ i : Fin k, modM (divM env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i) :
    ∀ i : Fin (k + 1),
      modM (divM (env + x * pow2 (m_env * (k : M))) (pow2 (m_env * (i.val : M))))
        (pow2 m_env) = Fin.snoc (α := fun _ ↦ M) xs x i := fun i ↦ by
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [Fin.val_last, Fin.snoc_last]
    have hge := digit_concat_ge (m := m_env) (L₁ := (k : M)) (code₁ := env) (code₂ := x)
      (j := 0) henvB
    simpa [pow2_zero, divM_one_M, modM_of_lt hx] using hge
  · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
    exact (digit_concat_lt (natCast_strictMono_M r.isLt)).trans (henv r)

private lemma bdDelta0SatStep_of_entry {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L_s code_s j env v : M} {C k : ℕ}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (htab : bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_s, code_s])
    (hj : j < L_s)
    (hte : tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j, (C : M), (k : M), env, v]) :
    (C = 0 ∧ v = 0) ∨
    (C.unpair.1 = 1 ∧ (atomSatBranch false).Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j, (C : M), (k : M), env, v]) ∨
    (C.unpair.1 = 2 ∧ (atomSatBranch true).Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j, (C : M), (k : M), env, v]) ∨
    (C.unpair.1 = 3 ∧ impSatBranch.Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j, (C : M), (k : M), env, v]) ∨
    (C.unpair.1 = 4 ∧ (bdQuantSatBranch false).Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j, (C : M), (k : M), env, v]) ∨
    (C.unpair.1 = 3 ∧ (bdQuantSatBranch true).Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j, (C : M), (k : M), env, v]) := by
  have hstep := realize_bdDelta0SatTableFormula_iff.mp htab j hj
  rw [realize_bdDelta0SatStepFormula_iff] at hstep
  obtain ⟨c_j, _, k_j, _, env_j, _, v_j, _, hte', _, hbr⟩ := hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := tableEntryFormula_unique hw hte' hte
  rcases hbr with ⟨hz, hv⟩ | ha | ha | hi | hq | hq
  · exact Or.inl ⟨natCast_strictMono_M.injective (by simpa using hz), hv⟩
  · have ha' := ha
    rw [realize_atomSatBranch_iff false] at ha'
    obtain ⟨_, _, _, _, _, _, _, _, ⟨heq, _⟩, _⟩ := ha'
    obtain ⟨_, _, _, _, hC⟩ := isEqCodeArith_iff.mp heq
    exact Or.inr (Or.inl ⟨by rw [hC, Language.equalCode_def, Nat.unpair_pair], ha⟩)
  · have ha' := ha
    rw [realize_atomSatBranch_iff true] at ha'
    obtain ⟨_, _, _, _, _, _, _, _, ⟨hle, _⟩, _⟩ := ha'
    obtain ⟨_, _, _, _, hC⟩ := isLeCodeArith_iff.mp hle
    exact Or.inr (Or.inr (Or.inl ⟨by rw [hC, Language.relCode_def, Nat.unpair_pair], ha⟩))
  · have hi' := hi
    rw [realize_impSatBranch_iff] at hi'
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, himp, _⟩ := hi'
    obtain ⟨_, _, _, _, hC⟩ := isImpCodeArith_iff.mp himp
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [hC, Language.impCode_def, Nat.unpair_pair], hi⟩)))
  · have hq' := hq
    rw [realize_bdQuantSatBranch_iff false hw] at hq'
    obtain ⟨_, _, _, _, _, _, hall, _⟩ := hq'
    obtain ⟨_, _, _, _, _, _, hC⟩ := isBdAllCodeArith_inv hall
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [hC, Language.allCode_def, Nat.unpair_pair], hq⟩))))
  · have hq' := hq
    rw [realize_bdQuantSatBranch_iff true hw] at hq'
    obtain ⟨_, _, _, _, _, _, hex, _⟩ := hq'
    obtain ⟨_, _, _, _, _, _, hC⟩ := isBdExCodeArith_inv hex
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hq⟩))))
    rw [hC, Language.exCode_def, Language.negCode_def, Language.impCode_def, Nat.unpair_pair]

private lemma encode_leAtom_last_eq {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    Language.encodeBoundedFormula
      ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))) =
      Language.relCode 2 (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)
        (Encodable.encode [Language.varCode (2 * k + 1), Language.encodeTerm t]) :=
  encode_leAtom_last_M t

private lemma unpair2_impCode (a b : ℕ) : (Language.impCode a b).unpair.2.unpair = (a, b) := by
  rw [Language.impCode_def, Nat.unpair_pair, Nat.unpair_pair]

private lemma bdDelta0SatTableFormula_not_bdEx_inner {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L_s code_s j : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (htab : bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_s, code_s])
    (hj : j < L_s) {k : ℕ} {env v : M} {a b d' : ℕ}
    (hte : tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L_s, code_s, j,
        ((Language.allCode (Language.impCode (Language.impCode a b) d') : ℕ) : M),
        (k : M), env, v]) : False := by
  have hC1 : (Language.allCode (Language.impCode (Language.impCode a b) d')).unpair.1 = 4 := by
    rw [Language.allCode_def, Nat.unpair_pair]
  rcases bdDelta0SatStep_of_entry hw htab hj hte with
    ⟨hz, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hq⟩ | ⟨h1, _⟩
  · rw [hz] at hC1; simp at hC1
  · omega
  · omega
  · omega
  · rw [realize_bdQuantSatBranch_iff false hw] at hq
    obtain ⟨_, _, _, _, _, _, hall, _⟩ := hq
    obtain ⟨_, _, _, _, _, _, hC⟩ := isBdAllCodeArith_inv hall
    simp only [Language.allCode_def, Language.impCode_def, Language.relCode_def,
      Nat.pair_eq_pair] at hC
    omega
  · omega

private lemma isOrderDelta0_ne_all_imp_imp {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsOrderDelta0)
    {a b d' : ℕ} :
    Language.encodeBoundedFormula φ ≠
      Language.allCode (Language.impCode (Language.impCode a b) d') := by
  intro hC
  have hall1 : (Language.allCode (Language.impCode (Language.impCode a b) d')).unpair.1 = 4 := by
    rw [Language.allCode_def, Nat.unpair_pair]
  cases hφ with
  | falsum =>
    rw [Language.encodeBoundedFormula_falsum, Language.falsumCode_def] at hC
    rw [← hC, Nat.unpair_pair] at hall1; contradiction
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      rw [Language.encodeBoundedFormula_bdEqual, Language.equalCode_def] at hC
      rw [← hC, Nat.unpair_pair] at hall1; simp at hall1
    | rel R ts =>
      rw [Relations.boundedFormula, Language.encodeBoundedFormula_rel, Language.relCode_def] at hC
      rw [← hC, Nat.unpair_pair] at hall1; simp at hall1
  | imp _ _ =>
    rw [Language.encodeBoundedFormula_imp, Language.impCode_def] at hC
    rw [← hC, Nat.unpair_pair] at hall1; simp at hall1
  | bdExLe _ _ =>
    rw [bdExLe_def, Language.encodeBoundedFormula_ex, Language.exCode_def, Language.negCode_def,
      Language.impCode_def] at hC
    rw [← hC, Nat.unpair_pair] at hall1; simp at hall1
  | bdAllLe t ψ =>
    rw [bdAllLe_def, Language.encodeBoundedFormula_all, Language.encodeBoundedFormula_imp,
      encode_leAtom_last_eq] at hC
    simp only [Language.allCode_def, Language.impCode_def, Language.relCode_def,
      Nat.pair_eq_pair] at hC
    omega

/-- Soundness of `bdDelta0SatTableFormula`: every entry `(encodeBoundedFormula φ, k, env, v)` in a
valid bounded $\Delta_0$-satisfaction table satisfies `v = 1 ↔ φ.Realize Empty.elim xs`. -/
theorem bdDelta0SatTableFormula_sound {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L_s code_s : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (htab : bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_s, code_s]) :
    ∀ {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k},
      φ.IsOrderDelta0 →
      ∀ (xs : Fin k → M) {j env v : M},
        (∀ i : Fin k, modM (divM env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i) →
        j < L_s →
        tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L_s, code_s, j,
            ((Language.encodeBoundedFormula φ : ℕ) : M), (k : M), env, v] →
        (v = 1 ↔ φ.Realize Empty.elim xs) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  intro k φ hφ
  induction hφ with
  | @falsum k =>
    intro xs j env v _ hj hte
    have hC1 : (Language.encodeBoundedFormula
        (BoundedFormula.falsum : Language.arithmetic.BoundedFormula Empty k)).unpair.1 = 0 := by
      rw [Language.encodeBoundedFormula_falsum, Language.falsumCode_def, Nat.unpair_pair]
    rcases bdDelta0SatStep_of_entry hw htab hj hte with
      ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only [show (BoundedFormula.falsum : Language.arithmetic.BoundedFormula Empty k) = ⊥
        from rfl, BoundedFormula.realize_bot, iff_false]
      exact zero_ne_one
    all_goals omega
  | @of_isAtomic k φ ha =>
    intro xs j env v henv hj hte
    cases ha with
    | equal t₁ t₂ =>
      have hC1 : (Language.encodeBoundedFormula (t₁ =' t₂)).unpair.1 = 1 := by
        rw [Language.encodeBoundedFormula_bdEqual, Language.equalCode_def, Nat.unpair_pair]
      rcases bdDelta0SatStep_of_entry hw htab hj hte with
        ⟨hz, _⟩ | ⟨_, ha⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hz] at hC1; simp at hC1
      · rw [realize_atomSatBranch_iff false] at ha
        obtain ⟨_, _, _, _, val₁, _, val₂, _, ⟨heq, hiff⟩, ht1, ht2⟩ := ha
        obtain ⟨av, bv, rfl, rfl, hC⟩ := isEqCodeArith_iff.mp heq
        rw [Language.encodeBoundedFormula_bdEqual, Language.equalCode_def,
          Language.equalCode_def, Nat.pair_eq_pair] at hC
        obtain ⟨hav, hbv⟩ := Nat.pair_eq_pair.1 hC.2
        have hv1 := bdTermEvalFormula_sound hw xs val₁ henv t₁ (hav ▸ ht1)
        have hv2 := bdTermEvalFormula_sound hw xs val₂ henv t₂ (hbv ▸ ht2)
        rw [hiff, hv1, hv2]; rfl
      all_goals omega
    | @rel l R ts =>
      have hC1 : (Language.encodeBoundedFormula (R.boundedFormula ts)).unpair.1 = 2 := by
        rw [Relations.boundedFormula, Language.encodeBoundedFormula_rel, Language.relCode_def,
          Nat.unpair_pair]
      rcases bdDelta0SatStep_of_entry hw htab hj hte with
        ⟨hz, _⟩ | ⟨h1, _⟩ | ⟨_, ha⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hz] at hC1; simp at hC1
      · omega
      · rw [realize_atomSatBranch_iff true] at ha
        obtain ⟨_, _, _, _, val₁, _, val₂, _, ⟨hle, hiff⟩, ht1, ht2⟩ := ha
        obtain ⟨av, bv, rfl, rfl, hC⟩ := isLeCodeArith_iff.mp hle
        rw [Relations.boundedFormula, Language.encodeBoundedFormula_rel, Language.relCode_def,
          Language.relCode_def, Nat.pair_eq_pair] at hC
        obtain ⟨rfl, hR_args⟩ := Nat.pair_eq_pair.1 hC.2
        obtain ⟨hR, hargs⟩ := Nat.pair_eq_pair.1 hR_args
        obtain rfl : R = leSymb := ComputableLanguage.encodeRel_injective hR
        have hlist := Encodable.encode_injective hargs
        simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at hlist
        have hv1 := bdTermEvalFormula_sound hw xs val₁ henv (ts 0) (hlist.1 ▸ ht1)
        have hv2 := bdTermEvalFormula_sound hw xs val₂ henv (ts 1) (hlist.2 ▸ ht2)
        rw [hiff, hv1, hv2]
        change _ ↔ (leSymb.boundedFormula ts).Realize Empty.elim xs
        rw [BoundedFormula.realize_rel, relMap_leSymb]
      all_goals omega
  | @imp k φ₁ φ₂ h₁ _ ih₁ ih₂ =>
    intro xs j env v henv hj hte
    have hC1 : (Language.encodeBoundedFormula (φ₁.imp φ₂)).unpair.1 = 3 := by
      rw [Language.encodeBoundedFormula_imp, Language.impCode_def, Nat.unpair_pair]
    rcases bdDelta0SatStep_of_entry hw htab hj hte with
      ⟨hz, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hi⟩ | ⟨h1, _⟩ | ⟨_, hq⟩
    · rw [hz] at hC1; simp at hC1
    · omega
    · omega
    · rw [realize_impSatBranch_iff] at hi
      obtain ⟨_, _, _, _, j₁, hj₁, j₂, hj₂,
        v₁, _, v₂, _, himp, ht1, ht2, hiff⟩ := hi
      obtain ⟨av, bv, rfl, rfl, hC⟩ := isImpCodeArith_iff.mp himp
      rw [Language.encodeBoundedFormula_imp, Language.impCode_def, Language.impCode_def,
        Nat.pair_eq_pair] at hC
      obtain ⟨hav, hbv⟩ := Nat.pair_eq_pair.1 hC.2
      rw [hiff, ih₁ xs henv (hj₁.trans hj) (hav ▸ ht1),
        ih₂ xs henv (hj₂.trans hj) (hbv ▸ ht2), BoundedFormula.realize_imp]
    · omega
    · rw [realize_bdQuantSatBranch_iff true hw] at hq
      obtain ⟨_, _, _, _, _, _, hex, _⟩ := hq
      obtain ⟨_, _, _, _, _, _, hC⟩ := isBdExCodeArith_inv hex
      simp only [Language.encodeBoundedFormula_imp, Language.exCode_def, Language.andCode_def,
        Language.negCode_def, Language.impCode_def, Nat.pair_eq_pair] at hC
      exact absurd hC.2.1 (isOrderDelta0_ne_all_imp_imp h₁)
  | @bdAllLe k t ψ _ ih =>
    intro xs j env v henv hj hte
    have hC1 : (Language.encodeBoundedFormula (bdAllLe t ψ)).unpair.1 = 4 := by
      rw [bdAllLe_def, Language.encodeBoundedFormula_all, Language.allCode_def, Nat.unpair_pair]
    rcases bdDelta0SatStep_of_entry hw htab hj hte with
      ⟨hz, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hq⟩ | ⟨h1, _⟩
    · rw [hz] at hC1; simp at hC1
    · omega
    · omega
    · omega
    · rw [realize_bdQuantSatBranch_iff false hw] at hq
      obtain ⟨tc, _, c₀, _, val_t, _, hall, hte_t, _, _, hvtB, henvB, hq_body⟩ := hq
      obtain ⟨kv, tv, c0v, hkv, rfl, rfl, hC⟩ := isBdAllCodeArith_inv hall
      obtain rfl : kv = k := natCast_strictMono_M.injective hkv.symm
      rw [bdAllLe_def, Language.encodeBoundedFormula_all, Language.encodeBoundedFormula_imp,
        encode_leAtom_last_eq] at hC
      simp only [Language.allCode_def, Language.impCode_def, Language.relCode_def,
        Nat.pair_eq_pair] at hC
      have hc0_eq := hC.2.2.2
      have hlist := Encodable.encode_injective hC.2.2.1.2.2.2
      simp only [List.cons.injEq, and_true] at hlist
      have hval_t : val_t = t.realize (Sum.elim Empty.elim xs) :=
        bdTermEvalFormula_sound hw xs val_t henv t (hlist.2 ▸ hte_t)
      simp only [Bool.false_eq_true, ↓reduceIte] at hq_body
      rw [realize_bdAllLe, ← hval_t]
      rcases hq_body with ⟨rfl, hall_ok⟩ | ⟨rfl, x, hx, j', hj', hte_x⟩
      · refine ⟨fun _ x hx ↦ ?_, fun _ ↦ rfl⟩
        obtain ⟨j', hj', hte_x⟩ := hall_ok x hx
        have ih_x := ih (Fin.snoc xs x) (v := 1)
          (modM_divM_snoc henvB (hx.trans_lt hvtB) henv) (hj'.trans hj)
        rw [Nat.cast_add, Nat.cast_one, hc0_eq] at ih_x
        exact (ih_x hte_x).mp rfl
      · simp only [zero_ne_one, false_iff, not_forall]
        have ih_x := ih (Fin.snoc xs x) (v := 0)
          (modM_divM_snoc henvB (hx.trans_lt hvtB) henv) (hj'.trans hj)
        rw [Nat.cast_add, Nat.cast_one, hc0_eq] at ih_x
        exact ⟨x, hx, fun hr ↦ zero_ne_one ((ih_x hte_x).mpr hr)⟩
    · omega
  | @bdExLe k t ψ _ ih =>
    intro xs j env v henv hj hte
    have hC1 : (Language.encodeBoundedFormula (bdExLe t ψ)).unpair.1 = 3 := by
      rw [bdExLe_def, Language.encodeBoundedFormula_ex, Language.exCode_def, Language.negCode_def,
        Language.impCode_def, Nat.unpair_pair]
    rcases bdDelta0SatStep_of_entry hw htab hj hte with
      ⟨hz, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hi⟩ | ⟨h1, _⟩ | ⟨_, hq⟩
    · rw [hz] at hC1; simp at hC1
    · omega
    · omega
    · rw [realize_impSatBranch_iff] at hi
      obtain ⟨_, _, _, _, j₁, hj₁, _, _, _, _, _, _, himp, ht1, _⟩ := hi
      obtain ⟨av, bv, rfl, rfl, hC⟩ := isImpCodeArith_iff.mp himp
      rw [bdExLe_def, Language.encodeBoundedFormula_ex, Language.encodeBoundedFormula_inf] at hC
      simp only [Language.exCode_def, Language.andCode_def, Language.negCode_def,
        Language.impCode_def, Nat.pair_eq_pair] at hC
      have hav : av = Language.allCode (Language.impCode (Language.impCode
          (Language.impCode (Language.encodeBoundedFormula
            ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))))
            (Language.impCode (Language.encodeBoundedFormula ψ) Language.falsumCode))
          Language.falsumCode) Language.falsumCode) := by
        simpa [Language.impCode_def] using hC.2.1.symm
      rw [hav] at ht1
      exact absurd ht1 (bdDelta0SatTableFormula_not_bdEx_inner hw htab (hj₁.trans hj))
    · omega
    · rw [realize_bdQuantSatBranch_iff true hw] at hq
      obtain ⟨tc, _, c₀, _, val_t, _, hex, hte_t, _, _, hvtB, henvB, hq_body⟩ := hq
      obtain ⟨kv, tv, c0v, hkv, rfl, rfl, hC⟩ := isBdExCodeArith_inv hex
      obtain rfl : kv = k := natCast_strictMono_M.injective hkv.symm
      rw [bdExLe_def, Language.encodeBoundedFormula_ex, Language.encodeBoundedFormula_inf,
        encode_leAtom_last_eq] at hC
      simp only [Language.exCode_def, Language.negCode_def, Language.andCode_def] at hC
      have h1 := congrArg (fun n ↦ n.unpair.2.unpair.1) hC
      rw [unpair2_impCode, unpair2_impCode, Language.allCode_def, Language.allCode_def,
        Nat.pair_eq_pair] at h1
      have h2 := congrArg (fun n ↦ n.unpair.2.unpair.1) h1.2
      rw [unpair2_impCode, unpair2_impCode] at h2
      have h3 := congrArg (fun n ↦ n.unpair.2.unpair.1) h2
      rw [unpair2_impCode, unpair2_impCode] at h3
      have h4 := congrArg (fun n ↦ n.unpair.2.unpair) h3
      rw [unpair2_impCode, unpair2_impCode] at h4
      have hl_eq := congrArg Prod.fst h4
      have hc0_eq := congrArg (fun n ↦ n.unpair.2.unpair.1) (congrArg Prod.snd h4)
      rw [unpair2_impCode, unpair2_impCode] at hc0_eq
      dsimp only at hl_eq hc0_eq
      rw [Language.relCode_def, Language.relCode_def, Nat.pair_eq_pair] at hl_eq
      have hlist := Encodable.encode_injective (Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 hl_eq.2).2).2
      simp only [List.cons.injEq, and_true] at hlist
      have hval_t : val_t = t.realize (Sum.elim Empty.elim xs) :=
        bdTermEvalFormula_sound hw xs val_t henv t (hlist.2 ▸ hte_t)
      simp only [↓reduceIte] at hq_body
      rw [realize_bdExLe, ← hval_t]
      rcases hq_body with ⟨rfl, x, hx, j', hj', hte_x⟩ | ⟨rfl, hall_ok⟩
      · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
        have ih_x := ih (Fin.snoc xs x) (v := 1)
          (modM_divM_snoc henvB (hx.trans_lt hvtB) henv) (hj'.trans hj)
        rw [Nat.cast_add, Nat.cast_one, hc0_eq] at ih_x
        exact ⟨x, hx, (ih_x hte_x).mp rfl⟩
      · simp only [zero_ne_one, false_iff, not_exists, not_and]
        intro x hx hreal
        obtain ⟨j', hj', hte_x⟩ := hall_ok x hx
        have ih_x := ih (Fin.snoc xs x) (v := 0)
          (modM_divM_snoc henvB (hx.trans_lt hvtB) henv) (hj'.trans hj)
        rw [Nat.cast_add, Nat.cast_one, hc0_eq] at ih_x
        exact zero_ne_one ((ih_x hte_x).mpr hreal)

end RealizationAndSoundness

section TableCombinators

/-! ### 3. Table Concatenation, Padding, and Entry Appending -/

lemma tableEntryFormula_congr_len {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L₁ L₂ code_s j c' k' env' v' : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (hte : tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L₁, code_s, j, c', k', env', v']) :
    tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L₂, code_s, j, c', k', env', v'] := by
  rw [realize_tableEntryFormula_iff hw] at hte ⊢; exact hte

lemma tableEntryFormula_concat_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L₁ L₂ code₁ code₂ L_off j c' k' env' v' : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d]) (hj : j < L_off)
    (hte : tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L₁, code₁, j, c', k', env', v']) :
    tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L₂,
        code₁ + code₂ * pow2 (m_s * L_off), j, c', k', env', v'] := by
  rw [realize_tableEntryFormula_iff hw] at hte ⊢
  obtain ⟨entry, hent, ⟨hm, hmj, hd⟩, hq⟩ := hte
  exact ⟨entry, hent, ⟨hm, hmj, (digit_concat_lt hj).trans hd⟩, hq⟩

lemma tableEntryFormula_concat_ge {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L₁ L₂ code₁ code₂ L_off j' c' k' env' v' : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (hc₁ : code₁ < pow2 (m_s * L_off)) (hmE : m_s * (L_off + j') ≤ E)
    (hte : tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L₁, code₂, j', c', k', env', v']) :
    tableEntryFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L₂,
        code₁ + code₂ * pow2 (m_s * L_off), L_off + j', c', k', env', v'] := by
  rw [realize_tableEntryFormula_iff hw] at hte ⊢
  obtain ⟨entry, hent, ⟨hm, _, hd⟩, hq⟩ := hte
  exact ⟨entry, hent, ⟨hm, hmE, (digit_concat_ge hc₁).trans hd⟩, hq⟩

lemma bdDelta0SatStepFormula_map {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L₁ L₂ code₁ code₂ j₁ j₂ : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (h_top : ∀ {c' k' env' v'},
      tableEntryFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L₁, code₁, j₁, c', k', env', v'] →
      tableEntryFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L₂, code₂, j₂, c', k', env', v'])
    (h_lt : ∀ {j' c' k' env' v'}, j' < j₁ →
      tableEntryFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L₁, code₁, j', c', k', env', v'] →
      ∃ j'' < j₂, tableEntryFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L₂, code₂, j'', c', k', env', v'])
    (hs : bdDelta0SatStepFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L₁, code₁, j₁]) :
    bdDelta0SatStepFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L₂, code₂, j₂] := by
  rw [realize_bdDelta0SatStepFormula_iff] at hs ⊢
  obtain ⟨c_j, hc_j, k_j, hk_j, env_j, henv_j, v_j, hv_j, hte, hv01, hbr⟩ := hs
  refine ⟨c_j, hc_j, k_j, hk_j, env_j, henv_j, v_j, hv_j, h_top hte, hv01, ?_⟩
  have shift_atom : ∀ isLe,
      (atomSatBranch isLe).Realize Empty.elim
        ![c, d, E, m_env, m_s, L₁, code₁, j₁, c_j, k_j, env_j, v_j] →
      (atomSatBranch isLe).Realize Empty.elim
        ![c, d, E, m_env, m_s, L₂, code₂, j₂, c_j, k_j, env_j, v_j] := fun isLe ha ↦ by
    rw [realize_atomSatBranch_iff isLe] at ha ⊢; exact ha
  have shift_quant : ∀ isEx,
      (bdQuantSatBranch isEx).Realize Empty.elim
        ![c, d, E, m_env, m_s, L₁, code₁, j₁, c_j, k_j, env_j, v_j] →
      (bdQuantSatBranch isEx).Realize Empty.elim
        ![c, d, E, m_env, m_s, L₂, code₂, j₂, c_j, k_j, env_j, v_j] := fun isEx hq ↦ by
    rw [realize_bdQuantSatBranch_iff isEx hw] at hq ⊢
    obtain ⟨tc, htc, c₀, hc0, val_t, hvt, hc', hte_t, hmE, hmkE, hvtB, henvB, hq_body⟩ := hq
    refine ⟨tc, htc, c₀, hc0, val_t, hvt, hc', hte_t, hmE, hmkE, hvtB, henvB, ?_⟩
    have hsh : ∀ want x : M,
        (∃ j' < j₁, tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L₁, code₁, j', c₀, k_j + 1, env_j + x * pow2 (m_env * k_j),
            want]) →
        (∃ j'' < j₂, tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L₂, code₂, j'', c₀, k_j + 1, env_j + x * pow2 (m_env * k_j),
            want]) :=
      fun _ _ ⟨j', hj', hte'⟩ ↦ h_lt hj' hte'
    cases isEx <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq_body ⊢
    · rcases hq_body with ⟨h1, hall⟩ | ⟨h0, x, hx, hex⟩
      · exact Or.inl ⟨h1, fun x hx ↦ hsh 1 x (hall x hx)⟩
      · exact Or.inr ⟨h0, x, hx, hsh 0 x hex⟩
    · rcases hq_body with ⟨h1, x, hx, hex⟩ | ⟨h0, hall⟩
      · exact Or.inl ⟨h1, x, hx, hsh 1 x hex⟩
      · exact Or.inr ⟨h0, fun x hx ↦ hsh 0 x (hall x hx)⟩
  rcases hbr with h | h | h | hi | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (shift_atom false h))
  · exact Or.inr (Or.inr (Or.inl (shift_atom true h)))
  · rw [realize_impSatBranch_iff] at hi
    obtain ⟨c₁, hc₁, c₂, hc₂, ja, hja, jb, hjb,
      v₁, hv₁, v₂, hv₂, himp, ht1, ht2, hiff⟩ := hi
    obtain ⟨ja', hja', ht1'⟩ := h_lt hja ht1
    obtain ⟨jb', hjb', ht2'⟩ := h_lt hjb ht2
    exact Or.inr (Or.inr (Or.inr (Or.inl (realize_impSatBranch_iff.mpr
      ⟨c₁, hc₁, c₂, hc₂, ja', hja', jb', hjb',
        v₁, hv₁, v₂, hv₂, himp, ht1', ht2', hiff⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (shift_quant false h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (shift_quant true h)))))

lemma bdDelta0SatStepFormula_concat_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L₁ L₂ code₁ code₂ L_off j : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d]) (hj : j < L_off)
    (hs : bdDelta0SatStepFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L₁, code₁, j]) :
    bdDelta0SatStepFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L₂, code₁ + code₂ * pow2 (m_s * L_off), j] :=
  bdDelta0SatStepFormula_map hw (tableEntryFormula_concat_lt hw hj)
    (fun hj' hte ↦ ⟨_, hj', tableEntryFormula_concat_lt hw (hj'.trans hj) hte⟩) hs

/-- Concatenates two valid bounded $\Delta_0$-satisfaction tables of lengths `L₁` and `L₂`. -/
theorem bdDelta0SatTableFormula_concat {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L₁ L₂ code₁ code₂ : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (hc₁ : code₁ < pow2 (m_s * L₁)) (hmE : m_s * (L₁ + L₂) ≤ E)
    (ht₁ : bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L₁, code₁])
    (ht₂ : bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L₂, code₂]) :
    bdDelta0SatTableFormula.Realize Empty.elim
      ![c, d, E, m_env, m_s, L₁ + L₂, code₁ + code₂ * pow2 (m_s * L₁)] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_bdDelta0SatTableFormula_iff] at ht₁ ht₂ ⊢
  intro j hj
  by_cases hj1 : j < L₁
  · exact bdDelta0SatStepFormula_concat_lt hw hj1 (ht₁ j hj1)
  · obtain ⟨j', rfl⟩ := exists_add_of_le (not_lt.mp hj1)
    have hm_top : m_s * (L₁ + j') ≤ E :=
      (mul_le_mul_of_nonneg_left hj.le zero_le).trans hmE
    exact bdDelta0SatStepFormula_map hw (tableEntryFormula_concat_ge hw hc₁ hm_top)
      (fun hj0 hte ↦ ⟨L₁ + _, add_lt_add_right hj0 L₁, tableEntryFormula_concat_ge hw hc₁
        ((mul_le_mul_of_nonneg_left (add_le_add_right hj0.le L₁) zero_le).trans hm_top) hte⟩)
      (ht₂ j' ((add_lt_add_iff_left L₁).mp hj))

/-- Zero-pads a valid bounded $\Delta_0$-satisfaction table from length `L₁` to `L₂ ≥ L₁`
using falsum `(0, 0, 0, 0)` entries. -/
theorem bdDelta0SatTableFormula_pad {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L₁ L₂ code_s : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (hmE : m_s * L₂ ≤ E) (hcode : code_s < pow2 (m_s * L₁))
    (ht : bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L₁, code_s]) :
    bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L₂, code_s] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_bdDelta0SatTableFormula_iff] at ht ⊢
  intro j hj
  by_cases hj1 : j < L₁
  · exact bdDelta0SatStepFormula_map hw (tableEntryFormula_congr_len hw)
      (fun hj' hte ↦ ⟨_, hj', tableEntryFormula_congr_len hw hte⟩) (ht j hj1)
  · have hL1j : L₁ ≤ j := not_lt.mp hj1
    have hmj : m_s * j ≤ E := (mul_le_mul_of_nonneg_left hj.le zero_le).trans hmE
    have hm0 : m_s ≤ E := by
      have h1j : (1 : M) ≤ L₂ := one_le_of_pos_M (lt_of_le_of_lt zero_le hj)
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left h1j zero_le).trans hmE
    have hc_lt : code_s < pow2 (m_s * j) :=
      hcode.trans_le (pow2_mono (mul_le_mul_of_nonneg_left hL1j zero_le))
    have hdig : modM (divM code_s (pow2 (m_s * j))) (pow2 m_s) = 0 := by
      rw [divM_of_lt hc_lt, modM_of_lt (pow2_pos m_s)]
    have hp0 : pairFormula.Realize Empty.elim ![(0 : M), 0, 0] := by
      simpa [Nat.pair] using pairFormula_natCast_M (M := M) 0 0
    have hq0 : quadPackFormula.Realize Empty.elim ![(0 : M), 0, 0, 0, 0] :=
      (realize_quadPackFormula_iff 0 0 0 0 0).mpr ⟨0, le_rfl, 0, le_rfl, hp0, hp0, hp0⟩
    rw [realize_bdDelta0SatStepFormula_iff]
    refine ⟨0, zero_le, 0, zero_le, 0, zero_le, 0, zero_le_one,
      (realize_tableEntryFormula_iff hw).mpr ⟨0, zero_le, ⟨hm0, hmj, hdig⟩, hq0⟩,
      Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩

end TableCombinators

end FirstOrder.Arithmetic
