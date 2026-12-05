module

public import PaperLib.ModelTheory.SequentialTheory.ExpCoding

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import TauCeti.ModelTheory.Semantics

/-!
# Arithmetic Syntax Coding and Environment Tuples in $\mathrm{I}\Delta_0 + \mathsf{Exp}$

This module provides $\Delta_0$-definable syntactic predicates for `FirstOrder.Language.arithmetic`
term and formula Gödel codes, bounded base-$2^m$ sequence extraction (`bdSeqAtFormula`), and
canonical base-$2^m$ environment coding (`IsArithEnv`, `arithExtendEnvFormula`) inside compatible
models of `FirstOrder.Arithmetic.iDelta0ExpTheory`.

## Main declarations

- `FirstOrder.Arithmetic.isVarCodeArithFormula`, `FirstOrder.Arithmetic.isZeroCodeArithFormula`,
  `FirstOrder.Arithmetic.isOneCodeArithFormula`, `FirstOrder.Arithmetic.isAddCodeArithFormula`,
  `FirstOrder.Arithmetic.isMulCodeArithFormula`, `FirstOrder.Arithmetic.isLeCodeArithFormula`,
  `FirstOrder.Arithmetic.isEqCodeArithFormula`, `FirstOrder.Arithmetic.isImpCodeArithFormula`,
  `FirstOrder.Arithmetic.isAllCodeArithFormula`, `FirstOrder.Arithmetic.isBdAllCodeArithFormula`,
  `FirstOrder.Arithmetic.isBdExCodeArithFormula`: $\Delta_0$ syntax-code predicates.
- `FirstOrder.Arithmetic.bdSeqAtFormula`, `FirstOrder.Arithmetic.realize_bdSeqAtFormula_iff`:
  bounded base-$2^m$ digit extraction relative to an `expWitnessFormula` witness.
- `FirstOrder.Arithmetic.IsArithEnv`, `FirstOrder.Arithmetic.arithExtendEnvFormula`,
  `FirstOrder.Arithmetic.realize_arithExtendEnvFormula_iff`,
  `FirstOrder.Arithmetic.exists_arithExtendEnvFormula`: canonical environment coding.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language Structure BoundedFormula

/-! ### 1. Realization Helpers and $\Delta_0$ Syntax Predicates -/

section SyntaxCoding

lemma realize_bvar_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

lemma snoc_vecEmpty_M {α : Type*} (x : α) :
    Fin.snoc (Matrix.vecEmpty : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

lemma snoc_vecCons_M {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (x : α) :
    Fin.snoc (Matrix.vecCons a v) x = Matrix.vecCons a (Fin.snoc v x) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.last]
  · refine Fin.cases rfl (fun k ↦ ?_) j
    simp [Fin.snoc_castSucc]

lemma fin_snoc_0 {α : Type*} (x : α) : Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

lemma fin_snoc_1 {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

lemma fin_snoc_2 {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

lemma fin_snoc_3 {α : Type*} (a b c d : α) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

lemma fin_snoc_4 {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl

lemma fin_snoc_5 {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by ext i; fin_cases i <;> rfl

lemma fin_snoc_6 {α : Type*} (a b c d e f g : α) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by ext i; fin_cases i <;> rfl

lemma realize_subst1_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 1)
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k; rfl))

lemma realize_subst2_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

lemma realize_subst3_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

lemma realize_subst4_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

lemma isOrderDelta0_bdEqual_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁ =' t₂).IsOrderDelta0 := (BoundedFormula.IsAtomic.equal t₁ t₂).isOrderDelta0

lemma isOrderDelta0_term_le_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.le t₂).IsOrderDelta0 := (BoundedFormula.IsAtomic.rel leSymb ![t₁, t₂]).isOrderDelta0

lemma isOrderDelta0_term_lt_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.lt t₂).IsOrderDelta0 :=
  (isOrderDelta0_term_le_M t₁ t₂).inf (isOrderDelta0_term_le_M t₂ t₁).not

/-- Explicit $\Delta_0$-formula `isVarCodeArithFormula` (`&0 = tc, &1 = i`) asserting
`tc = varCode (2 * i + 1)`. -/
def isVarCodeArithFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  pairFormula.substBound ![0, ((2 : ℕ) : Language.arithmetic.Term _) * &1 + 1, &0]

theorem isVarCodeArithFormula_def :
    isVarCodeArithFormula =
      pairFormula.substBound ![0, ((2 : ℕ) : Language.arithmetic.Term _) * &1 + 1, &0] := rfl

theorem isOrderDelta0_isVarCodeArithFormula : isVarCodeArithFormula.IsOrderDelta0 :=
  isOrderDelta0_pairFormula.substBound _

/-- Explicit $\Delta_0$-formula `isZeroCodeArithFormula` (`&0 = tc`) asserting
`tc = encodeTerm (0 : Language.arithmetic.Term _)`. -/
def isZeroCodeArithFormula : Language.arithmetic.BoundedFormula Empty 1 :=
  &0 =' ((Language.encodeTerm (0 : Language.arithmetic.Term (Empty ⊕ Fin 0)) : ℕ) :
    Language.arithmetic.Term _)

theorem isOrderDelta0_isZeroCodeArithFormula : isZeroCodeArithFormula.IsOrderDelta0 :=
  isOrderDelta0_bdEqual_M _ _

@[simp]
lemma realize_isZeroCodeArithFormula_iff {M : Type*} [Language.arithmetic.Structure M] (tc : M) :
    isZeroCodeArithFormula.Realize Empty.elim ![tc] ↔
      tc = evalNumeral M (Language.encodeTerm (0 : Language.arithmetic.Term (Empty ⊕ Fin 0))) := by
  simp [isZeroCodeArithFormula]

/-- Explicit $\Delta_0$-formula `isOneCodeArithFormula` (`&0 = tc`) asserting
`tc = encodeTerm (1 : Language.arithmetic.Term _)`. -/
def isOneCodeArithFormula : Language.arithmetic.BoundedFormula Empty 1 :=
  &0 =' ((Language.encodeTerm (1 : Language.arithmetic.Term (Empty ⊕ Fin 0)) : ℕ) :
    Language.arithmetic.Term _)

theorem isOrderDelta0_isOneCodeArithFormula : isOneCodeArithFormula.IsOrderDelta0 :=
  isOrderDelta0_bdEqual_M _ _

@[simp]
lemma realize_isOneCodeArithFormula_iff {M : Type*} [Language.arithmetic.Structure M] (tc : M) :
    isOneCodeArithFormula.Realize Empty.elim ![tc] ↔
      tc = evalNumeral M (Language.encodeTerm (1 : Language.arithmetic.Term (Empty ⊕ Fin 0))) := by
  simp [isOneCodeArithFormula]

/-- Explicit $\Delta_0$-formula `isBinTaggedListCodeFormula t1 t2 tag` (`&0 = c, &1 = a, &2 = b`)
asserting `c = Nat.pair t1 (Nat.pair t2 (Nat.pair tag (Encodable.encode [a, b])))`. -/
def isBinTaggedListCodeFormula (t1 t2 tag : ℕ) : Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&0) (bdExLe (&0) (bdExLe (&0) (bdExLe (&0)
    (pairFormula.substBound ![&2, 0, &3] ⊓
     pairFormula.substBound ![&1, &3 + 1, &4] ⊓
     pairFormula.substBound ![(tag : Language.arithmetic.Term _), &4 + 1, &5] ⊓
     pairFormula.substBound ![(t2 : Language.arithmetic.Term _), &5, &6] ⊓
     pairFormula.substBound ![(t1 : Language.arithmetic.Term _), &6, &0]))))

theorem isOrderDelta0_isBinTaggedListCodeFormula (t1 t2 tag : ℕ) :
    (isBinTaggedListCodeFormula t1 t2 tag).IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _
    (((((isOrderDelta0_pairFormula.substBound _).inf
      (isOrderDelta0_pairFormula.substBound _)).inf
      (isOrderDelta0_pairFormula.substBound _)).inf
      (isOrderDelta0_pairFormula.substBound _)).inf
      (isOrderDelta0_pairFormula.substBound _)))))

/-- Explicit $\Delta_0$-formula `isAddCodeArithFormula` (`&0 = tc, &1 = a, &2 = b`) asserting
`tc` is the Gödel code of the addition term with argument codes `a` and `b`. -/
def isAddCodeArithFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  isBinTaggedListCodeFormula 1 2
    (ComputableLanguage.encodeFunc (L := Language.arithmetic) addFunc)

theorem isOrderDelta0_isAddCodeArithFormula : isAddCodeArithFormula.IsOrderDelta0 :=
  isOrderDelta0_isBinTaggedListCodeFormula _ _ _

/-- Explicit $\Delta_0$-formula `isMulCodeArithFormula` (`&0 = tc, &1 = a, &2 = b`) asserting
`tc` is the Gödel code of the multiplication term with argument codes `a` and `b`. -/
def isMulCodeArithFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  isBinTaggedListCodeFormula 1 2
    (ComputableLanguage.encodeFunc (L := Language.arithmetic) mulFunc)

theorem isOrderDelta0_isMulCodeArithFormula : isMulCodeArithFormula.IsOrderDelta0 :=
  isOrderDelta0_isBinTaggedListCodeFormula _ _ _

/-- Explicit $\Delta_0$-formula `isLeCodeArithFormula` (`&0 = c, &1 = t₁, &2 = t₂`) asserting
`c` is the Gödel code of the atomic `≤` formula with term codes `t₁` and `t₂`. -/
def isLeCodeArithFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  isBinTaggedListCodeFormula 2 2
    (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)

theorem isOrderDelta0_isLeCodeArithFormula : isLeCodeArithFormula.IsOrderDelta0 :=
  isOrderDelta0_isBinTaggedListCodeFormula _ _ _

/-- Explicit $\Delta_0$-formula `isPairTagCodeFormula tag` (`&0 = c, &1 = a, &2 = b`) asserting
`c = Nat.pair tag (Nat.pair a b)`. -/
def isPairTagCodeFormula (tag : ℕ) : Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&0) (pairFormula.substBound ![&1, &2, &3] ⊓
    pairFormula.substBound ![(tag : Language.arithmetic.Term _), &3, &0])

theorem isOrderDelta0_isPairTagCodeFormula (tag : ℕ) :
    (isPairTagCodeFormula tag).IsOrderDelta0 :=
  .bdExLe _ ((isOrderDelta0_pairFormula.substBound _).inf
    (isOrderDelta0_pairFormula.substBound _))

/-- Explicit $\Delta_0$-formula `isEqCodeArithFormula` (`&0 = c, &1 = t₁, &2 = t₂`) asserting
`c` is the Gödel code of the equality formula with term codes `t₁` and `t₂`. -/
def isEqCodeArithFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  isPairTagCodeFormula 1

theorem isOrderDelta0_isEqCodeArithFormula : isEqCodeArithFormula.IsOrderDelta0 :=
  isOrderDelta0_isPairTagCodeFormula 1

/-- Explicit $\Delta_0$-formula `isImpCodeArithFormula` (`&0 = c, &1 = c₁, &2 = c₂`) asserting
`c` is the Gödel code of the implication formula `c₁ ⟹ c₂`. -/
def isImpCodeArithFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  isPairTagCodeFormula 3

theorem isOrderDelta0_isImpCodeArithFormula : isImpCodeArithFormula.IsOrderDelta0 :=
  isOrderDelta0_isPairTagCodeFormula 3

/-- Explicit $\Delta_0$-formula `isAllCodeArithFormula` (`&0 = c, &1 = c₀`) asserting
`c` is the Gödel code of the universal quantification of `c₀`. -/
def isAllCodeArithFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  pairFormula.substBound ![((4 : ℕ) : Language.arithmetic.Term _), &1, &0]

theorem isOrderDelta0_isAllCodeArithFormula : isAllCodeArithFormula.IsOrderDelta0 :=
  isOrderDelta0_pairFormula.substBound _

/-- Explicit $\Delta_0$-formula `isBdAllCodeArithFormula` (`&0 = c, &1 = k, &2 = t, &3 = c₀`)
asserting `c` is the Gödel code of a bounded universal formula with bound `t` and body `c₀`. -/
def isBdAllCodeArithFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  bdExLe (&0) (bdExLe (&0) (bdExLe (&0)
    (isVarCodeArithFormula.substBound ![&4, &1] ⊓
     isLeCodeArithFormula.substBound ![&5, &4, &2] ⊓
     isImpCodeArithFormula.substBound ![&6, &5, &3] ⊓
     isAllCodeArithFormula.substBound ![&0, &6])))

theorem isOrderDelta0_isBdAllCodeArithFormula : isBdAllCodeArithFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _
    (((isOrderDelta0_isVarCodeArithFormula.substBound _).inf
      (isOrderDelta0_isLeCodeArithFormula.substBound _)).inf
      (isOrderDelta0_isImpCodeArithFormula.substBound _) |>.inf
      (isOrderDelta0_isAllCodeArithFormula.substBound _))))

/-- Explicit $\Delta_0$-formula `isBdExCodeArithFormula` (`&0 = c, &1 = k, &2 = t, &3 = c₀`)
asserting `c` is the Gödel code of a bounded existential formula with bound `t` and body `c₀`. -/
def isBdExCodeArithFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  bdExLe (&0) (bdExLe (&0) (bdExLe (&0) (bdExLe (&0) (bdExLe (&0) (bdExLe (&0) (bdExLe (&0)
    (isVarCodeArithFormula.substBound ![&4, &1] ⊓
     isLeCodeArithFormula.substBound ![&5, &4, &2] ⊓
     isImpCodeArithFormula.substBound ![&6, &3, 0] ⊓
     isImpCodeArithFormula.substBound ![&7, &5, &6] ⊓
     isImpCodeArithFormula.substBound ![&8, &7, 0] ⊓
     isImpCodeArithFormula.substBound ![&9, &8, 0] ⊓
     isAllCodeArithFormula.substBound ![&10, &9] ⊓
     isImpCodeArithFormula.substBound ![&0, &10, 0])))))))

theorem isOrderDelta0_isBdExCodeArithFormula : isBdExCodeArithFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _
    ((((((((isOrderDelta0_isVarCodeArithFormula.substBound _).inf
      (isOrderDelta0_isLeCodeArithFormula.substBound _)).inf
      (isOrderDelta0_isImpCodeArithFormula.substBound _)).inf
      (isOrderDelta0_isImpCodeArithFormula.substBound _)).inf
      (isOrderDelta0_isImpCodeArithFormula.substBound _)).inf
      (isOrderDelta0_isImpCodeArithFormula.substBound _)).inf
      (isOrderDelta0_isAllCodeArithFormula.substBound _)).inf
      (isOrderDelta0_isImpCodeArithFormula.substBound _))))))))

section SyntaxPredRealize

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]

lemma one_le_of_pos_M [M ⊨ paMinusTheory] {x : M} (hx : 0 < x) : (1 : M) ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [zero_add] using Order.add_one_le_iff.mpr hx

lemma pairFormula_le_M [M ⊨ paMinusTheory] {a b p : M}
    (h : pairFormula.Realize Empty.elim ![a, b, p]) : a ≤ p ∧ b ≤ p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases (realize_pairFormula_iff_of_models_peanoTheory a b p).mp h with
    ⟨hlt, rfl⟩ | ⟨_, rfl⟩
  · have hb1 : (1 : M) ≤ b := one_le_of_pos_M (lt_of_le_of_lt zero_le hlt)
    exact ⟨le_add_self, (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hb1 zero_le : b ≤ b * b).trans le_self_add⟩
  · exact ⟨le_add_self.trans le_self_add, le_add_self⟩

lemma pairFormula_inj_M [M ⊨ iDelta0Theory] {a₁ b₁ a₂ b₂ p : M}
    (h₁ : pairFormula.Realize Empty.elim ![a₁, b₁, p])
    (h₂ : pairFormula.Realize Empty.elim ![a₂, b₂, p]) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hl₁ := pairFormula_le_M h₁; have hl₂ := pairFormula_le_M h₂
  exact Prod.mk.inj ((existsUnique_unpair_of_models_iDelta0 p).unique
    ⟨h₁, hl₁.1, hl₁.2⟩ ⟨h₂, hl₂.1, hl₂.2⟩)

lemma natCast_strictMono_M [M ⊨ paMinusTheory] : StrictMono (Nat.cast : ℕ → M) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact strictMono_nat_of_lt_succ fun n ↦ by
    rw [Nat.cast_succ]; exact lt_add_of_pos_right _ zero_lt_one

lemma pairFormula_natCast_M [M ⊨ paMinusTheory] (a b : ℕ) :
    pairFormula.Realize Empty.elim ![(a : M), (b : M), ((Nat.pair a b : ℕ) : M)] := by
  rw [realize_pairFormula_iff_of_models_peanoTheory, Nat.pair]
  split_ifs with h
  · left; exact ⟨natCast_strictMono_M h, by push_cast; rfl⟩
  · right; exact ⟨natCast_strictMono_M.monotone (Nat.le_of_not_lt h), by push_cast; rfl⟩

lemma pairFormula_natCast_inv_M [M ⊨ iDelta0Theory] {a b : M} {C : ℕ}
    (h : pairFormula.Realize Empty.elim ![a, b, (C : M)]) :
    a = (C.unpair.1 : M) ∧ b = (C.unpair.2 : M) :=
  pairFormula_inj_M h (by simpa [Nat.pair_unpair] using pairFormula_natCast_M C.unpair.1 C.unpair.2)

lemma le_natCast_iff_M [M ⊨ paMinusTheory] {n : ℕ} {x : M} :
    x ≤ (n : M) ↔ ∃ m ≤ n, x = (m : M) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  induction n with
  | zero =>
    exact ⟨fun hx ↦ ⟨0, le_rfl, le_antisymm (by simpa using hx) (by simp)⟩,
      fun ⟨m, hm, hx⟩ ↦ by rw [Nat.le_zero.mp hm, Nat.cast_zero] at hx; simp [hx]⟩
  | succ n ih =>
    refine ⟨fun hx ↦ ?_, fun ⟨m, hm, hx⟩ ↦ hx ▸ natCast_strictMono_M.monotone hm⟩
    rw [Nat.cast_succ] at hx
    rcases lt_or_eq_of_le hx with hlt | rfl
    · obtain ⟨m, hm, hm_eq⟩ := ih.mp (Order.lt_add_one_iff.mp hlt)
      exact ⟨m, hm.trans n.le_succ, hm_eq⟩
    · exact ⟨n + 1, le_rfl, by push_cast; rfl⟩

lemma lt_natCast_iff_M [M ⊨ paMinusTheory] {k : ℕ} {x : M} :
    x < (k : M) ↔ ∃ i : Fin k, x = (i.val : M) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases k with _ | k
  · simp only [Nat.cast_zero, not_lt_of_ge zero_le, false_iff]
    rintro ⟨i, _⟩; exact Fin.elim0 i
  · rw [Nat.cast_succ, Order.lt_add_one_iff, le_natCast_iff_M]
    exact ⟨fun ⟨m, hm, hx⟩ ↦ ⟨⟨m, Nat.lt_succ_of_le hm⟩, hx⟩,
      fun ⟨i, hx⟩ ↦ ⟨i.val, Nat.le_of_lt_succ i.isLt, hx⟩⟩

lemma pairFormula_natCast_add_one_inv_M [M ⊨ iDelta0Theory] {x y : M} {N : ℕ}
    (h : pairFormula.Realize Empty.elim ![x, y + 1, (N : M)]) :
    x = (N.unpair.1 : M) ∧ 1 ≤ N.unpair.2 ∧ y = ((N.unpair.2 - 1 : ℕ) : M) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨hx, hy⟩ := pairFormula_natCast_inv_M h
  have hpos : 1 ≤ N.unpair.2 := by
    by_contra h0; simp only [Nat.not_le, Nat.lt_one_iff] at h0
    rw [h0, Nat.cast_zero] at hy
    exact absurd (lt_add_of_le_of_pos zero_le zero_lt_one) (not_lt_of_ge hy.le)
  have hy' : y = ((N.unpair.2 - 1 : ℕ) : M) := by
    apply add_right_cancel (b := (1 : M))
    rw [hy, ← (show ((N.unpair.2 - 1 + 1 : ℕ) : M) = (N.unpair.2 : M) by
      rw [Nat.sub_add_cancel hpos]), Nat.cast_add, Nat.cast_one]
  exact ⟨hx, hpos, hy'⟩

lemma isVarCodeArith_iff [M ⊨ iDelta0Theory] {i : M} {TC : ℕ} :
    isVarCodeArithFormula.Realize Empty.elim ![(TC : M), i] ↔
      ∃ iv : ℕ, i = (iv : M) ∧ TC = Language.varCode (2 * iv + 1) := by
  rw [isVarCodeArithFormula_def, realize_subst3_M]
  simp only [realize_zero, realize_add, realize_mul, realize_natCast_eq_evalNumeral,
    evalNumeral_eq_natCast, realize_one, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨h0, h2i⟩ := pairFormula_natCast_inv_M h
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    have hle : i ≤ (TC.unpair.2 : M) := by
      rw [← h2i, show ((2 : ℕ) : M) = 2 by norm_num, two_mul]
      exact le_self_add.trans le_self_add
    obtain ⟨iv, _, rfl⟩ := le_natCast_iff_M.mp hle
    have hdiv : 2 * iv + 1 = TC.unpair.2 :=
      natCast_strictMono_M.injective (by push_cast; exact h2i)
    have h0' : TC.unpair.1 = 0 :=
      natCast_strictMono_M.injective (by rw [← h0, Nat.cast_zero])
    exact ⟨iv, rfl, by rw [Language.varCode_def, ← h0', hdiv, Nat.pair_unpair]⟩
  · rintro ⟨iv, rfl, rfl⟩
    simpa [Language.varCode_def] using pairFormula_natCast_M (M := M) 0 (2 * iv + 1)

lemma isZeroCodeArith_iff [M ⊨ iDelta0Theory] {k TC : ℕ} :
    isZeroCodeArithFormula.Realize Empty.elim ![(TC : M)] ↔
      TC = Language.encodeTerm (0 : Language.arithmetic.Term (Empty ⊕ Fin k)) := by
  have hc : Language.encodeTerm (0 : Language.arithmetic.Term (Empty ⊕ Fin k)) =
      Language.encodeTerm (0 : Language.arithmetic.Term (Empty ⊕ Fin 0)) := by
    change Language.encodeTerm (Term.func zeroFunc Fin.elim0) =
      Language.encodeTerm (Term.func zeroFunc Fin.elim0)
    simp only [Language.encodeTerm_func, List.ofFn_zero]
  rw [isZeroCodeArithFormula, BoundedFormula.realize_bdEqual, realize_bvar_M,
    realize_natCast_eq_evalNumeral, evalNumeral_eq_natCast, Matrix.cons_val_zero,
    natCast_strictMono_M.injective.eq_iff, hc]

lemma isOneCodeArith_iff [M ⊨ iDelta0Theory] {k TC : ℕ} :
    isOneCodeArithFormula.Realize Empty.elim ![(TC : M)] ↔
      TC = Language.encodeTerm (1 : Language.arithmetic.Term (Empty ⊕ Fin k)) := by
  have hc : Language.encodeTerm (1 : Language.arithmetic.Term (Empty ⊕ Fin k)) =
      Language.encodeTerm (1 : Language.arithmetic.Term (Empty ⊕ Fin 0)) := by
    change Language.encodeTerm (Term.func oneFunc Fin.elim0) =
      Language.encodeTerm (Term.func oneFunc Fin.elim0)
    simp only [Language.encodeTerm_func, List.ofFn_zero]
  rw [isOneCodeArithFormula, BoundedFormula.realize_bdEqual, realize_bvar_M,
    realize_natCast_eq_evalNumeral, evalNumeral_eq_natCast, Matrix.cons_val_zero,
    natCast_strictMono_M.injective.eq_iff, hc]

lemma isBinTaggedListCode_iff [M ⊨ iDelta0Theory] {t1 t2 tag : ℕ} {a b : M} {C : ℕ} :
    (isBinTaggedListCodeFormula t1 t2 tag).Realize Empty.elim ![(C : M), a, b] ↔
      ∃ av bv : ℕ, a = (av : M) ∧ b = (bv : M) ∧
        C = Nat.pair t1 (Nat.pair t2 (Nat.pair tag (Encodable.encode [av, bv]))) := by
  rw [isBinTaggedListCodeFormula]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M, realize_zero,
    realize_one, realize_add, realize_natCast_eq_evalNumeral, evalNumeral_eq_natCast,
    realize_bvar_M, fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6]
  constructor
  · rintro ⟨p1, _, p2, _, p3, _, p4, _, ⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hp5⟩⟩
    obtain ⟨ht1, hp4_eq⟩ := pairFormula_natCast_inv_M (by simpa using hp5)
    rw [hp4_eq] at hp4
    obtain ⟨ht2, hp3_eq⟩ := pairFormula_natCast_inv_M (by simpa using hp4)
    rw [hp3_eq] at hp3
    obtain ⟨htag, hpos3, hp2_eq⟩ := pairFormula_natCast_add_one_inv_M (by simpa using hp3)
    rw [hp2_eq] at hp2
    obtain ⟨ha, hpos2, hp1_eq⟩ := pairFormula_natCast_add_one_inv_M (by simpa using hp2)
    rw [hp1_eq] at hp1
    obtain ⟨hb, hb0'⟩ := pairFormula_natCast_inv_M (by simpa using hp1)
    set n4 := C.unpair.2; set n3 := n4.unpair.2
    set n2 := n3.unpair.2 - 1; set n1 := n2.unpair.2 - 1
    refine ⟨n2.unpair.1, n1.unpair.1, ha, hb, ?_⟩
    have hn3 : n3 = Nat.pair n3.unpair.1 (n2 + 1) := by
      rw [Nat.sub_add_cancel hpos3, Nat.pair_unpair]
    have hn2 : n2 = Nat.pair n2.unpair.1 (n1 + 1) := by
      rw [Nat.sub_add_cancel hpos2, Nat.pair_unpair]
    have hb0 : n1.unpair.2 = 0 := natCast_strictMono_M.injective (by simpa using hb0'.symm)
    have hn1 : n1 = Nat.pair n1.unpair.1 0 := by conv_lhs => rw [← Nat.pair_unpair n1, hb0]
    have henc : Encodable.encode [n2.unpair.1, n1.unpair.1] = n2 + 1 := by
      change Nat.pair n2.unpair.1 (Nat.pair n1.unpair.1 0 + 1) + 1 = _; rw [← hn1, ← hn2]
    rw [← Nat.pair_unpair C, ← natCast_strictMono_M.injective ht1,
      show C.unpair.2 = n4 from rfl, ← Nat.pair_unpair n4,
      ← natCast_strictMono_M.injective ht2, show n4.unpair.2 = n3 from rfl, hn3,
      ← natCast_strictMono_M.injective htag, henc]
  · rintro ⟨av, bv, rfl, rfl, rfl⟩
    set l1 := Nat.pair bv 0; set l2 := Nat.pair av (l1 + 1)
    set p3 := Nat.pair tag (l2 + 1); set p4 := Nat.pair t2 p3
    have hl1_lt : l1 + 1 ≤ l2 := Nat.right_le_pair av (l1 + 1)
    have hl2_lt : l2 + 1 ≤ p3 := Nat.right_le_pair tag (l2 + 1)
    have hp3_le : p3 ≤ p4 := Nat.right_le_pair t2 p3
    have hp4_le : p4 ≤ Nat.pair t1 p4 := Nat.right_le_pair t1 p4
    have hl2_end : l2 ≤ Nat.pair t1 p4 :=
      (Nat.le_succ l2).trans (hl2_lt.trans (hp3_le.trans hp4_le))
    refine ⟨(l1 : M), natCast_strictMono_M.monotone ((Nat.le_succ l1).trans (hl1_lt.trans hl2_end)),
      (l2 : M), natCast_strictMono_M.monotone hl2_end,
      (p3 : M), natCast_strictMono_M.monotone (hp3_le.trans hp4_le),
      (p4 : M), natCast_strictMono_M.monotone hp4_le, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · simpa using pairFormula_natCast_M (M := M) bv 0
    · simpa [Nat.cast_add, Nat.cast_one] using pairFormula_natCast_M (M := M) av (l1 + 1)
    · simpa [Nat.cast_add, Nat.cast_one] using pairFormula_natCast_M (M := M) tag (l2 + 1)
    · simpa using pairFormula_natCast_M (M := M) t2 p3
    · simpa using pairFormula_natCast_M (M := M) t1 p4

lemma isAddCodeArith_iff [M ⊨ iDelta0Theory] {a b : M} {TC : ℕ} :
    isAddCodeArithFormula.Realize Empty.elim ![(TC : M), a, b] ↔
      ∃ av bv : ℕ, a = (av : M) ∧ b = (bv : M) ∧
        TC = Language.funcCode 2 (ComputableLanguage.encodeFunc (L := Language.arithmetic) addFunc)
          (Encodable.encode [av, bv]) := by
  simpa [isAddCodeArithFormula, Language.funcCode_def] using
    (isBinTaggedListCode_iff (M := M) (t1 := 1) (t2 := 2)
      (tag := ComputableLanguage.encodeFunc (L := Language.arithmetic) addFunc))

lemma isMulCodeArith_iff [M ⊨ iDelta0Theory] {a b : M} {TC : ℕ} :
    isMulCodeArithFormula.Realize Empty.elim ![(TC : M), a, b] ↔
      ∃ av bv : ℕ, a = (av : M) ∧ b = (bv : M) ∧
        TC = Language.funcCode 2 (ComputableLanguage.encodeFunc (L := Language.arithmetic) mulFunc)
          (Encodable.encode [av, bv]) := by
  simpa [isMulCodeArithFormula, Language.funcCode_def] using
    (isBinTaggedListCode_iff (M := M) (t1 := 1) (t2 := 2)
      (tag := ComputableLanguage.encodeFunc (L := Language.arithmetic) mulFunc))

lemma isLeCodeArith_iff [M ⊨ iDelta0Theory] {a b : M} {C : ℕ} :
    isLeCodeArithFormula.Realize Empty.elim ![(C : M), a, b] ↔
      ∃ av bv : ℕ, a = (av : M) ∧ b = (bv : M) ∧
        C = Language.relCode 2 (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)
          (Encodable.encode [av, bv]) := by
  simpa [isLeCodeArithFormula, Language.relCode_def] using
    (isBinTaggedListCode_iff (M := M) (t1 := 2) (t2 := 2)
      (tag := ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb))

lemma isPairTagCode_iff [M ⊨ iDelta0Theory] {tag : ℕ} {a b : M} {C : ℕ} :
    (isPairTagCodeFormula tag).Realize Empty.elim ![(C : M), a, b] ↔
      ∃ av bv : ℕ, a = (av : M) ∧ b = (bv : M) ∧ C = Nat.pair tag (Nat.pair av bv) := by
  rw [isPairTagCodeFormula]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
    realize_natCast_eq_evalNumeral, evalNumeral_eq_natCast, realize_bvar_M, fin_snoc_3]
  constructor
  · rintro ⟨p, _, hp1, hp2⟩
    obtain ⟨htag, hp_eq⟩ := pairFormula_natCast_inv_M hp2
    rw [hp_eq] at hp1; obtain ⟨ha, hb⟩ := pairFormula_natCast_inv_M hp1
    refine ⟨C.unpair.2.unpair.1, C.unpair.2.unpair.2, ha, hb, ?_⟩
    conv_lhs =>
      rw [← Nat.pair_unpair C, ← natCast_strictMono_M.injective htag, ← Nat.pair_unpair C.unpair.2]
  · rintro ⟨av, bv, rfl, rfl, rfl⟩
    exact ⟨((Nat.pair av bv : ℕ) : M),
      natCast_strictMono_M.monotone (Nat.right_le_pair tag (Nat.pair av bv)),
      pairFormula_natCast_M av bv, pairFormula_natCast_M tag (Nat.pair av bv)⟩

lemma isEqCodeArith_iff [M ⊨ iDelta0Theory] {a b : M} {C : ℕ} :
    isEqCodeArithFormula.Realize Empty.elim ![(C : M), a, b] ↔
      ∃ av bv : ℕ, a = (av : M) ∧ b = (bv : M) ∧ C = Language.equalCode av bv := by
  simpa [isEqCodeArithFormula, Language.equalCode_def] using
    (isPairTagCode_iff (M := M) (tag := 1) (a := a) (b := b) (C := C))

lemma isImpCodeArith_iff [M ⊨ iDelta0Theory] {a b : M} {C : ℕ} :
    isImpCodeArithFormula.Realize Empty.elim ![(C : M), a, b] ↔
      ∃ av bv : ℕ, a = (av : M) ∧ b = (bv : M) ∧ C = Language.impCode av bv := by
  simpa [isImpCodeArithFormula, Language.impCode_def] using
    (isPairTagCode_iff (M := M) (tag := 3) (a := a) (b := b) (C := C))

lemma isAllCodeArith_iff [M ⊨ iDelta0Theory] {a : M} {C : ℕ} :
    isAllCodeArithFormula.Realize Empty.elim ![(C : M), a] ↔
      ∃ av : ℕ, a = (av : M) ∧ C = Language.allCode av := by
  rw [isAllCodeArithFormula, realize_subst3_M]
  simp only [realize_natCast_eq_evalNumeral, evalNumeral_eq_natCast, realize_bvar_M]
  constructor
  · intro h; obtain ⟨h4, ha⟩ := pairFormula_natCast_inv_M h
    refine ⟨C.unpair.2, ha, ?_⟩
    rw [Language.allCode_def]
    conv_lhs => rw [← Nat.pair_unpair C, ← natCast_strictMono_M.injective h4]
  · rintro ⟨av, rfl, rfl⟩; exact pairFormula_natCast_M 4 av

lemma encode_leAtom_last_M {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    Language.encodeBoundedFormula (Term.le
      (&(Fin.last k) : Language.arithmetic.Term (Empty ⊕ Fin (k + 1)))
      (t.relabel (Sum.map id Fin.castSucc))) =
      Language.relCode 2 (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)
        (Encodable.encode [Language.varCode (2 * k + 1), Language.encodeTerm t]) := by
  have h1 : Language.encodeTerm (t.relabel (Sum.map id Fin.castSucc)) = Language.encodeTerm t :=
    Language.encodeTerm_relabel_castLE (Nat.le_succ k) t
  rw [Term.le, Relations.boundedFormula₂, Relations.boundedFormula,
    Language.encodeBoundedFormula_rel]
  have hlist : List.ofFn (fun i : Fin 2 ↦ Language.encodeTerm
      (![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] i)) =
      [Language.varCode (2 * k + 1), Language.encodeTerm t] := by
    simp [h1]; rfl
  rw [hlist]

lemma isBdAllCodeArith_inv [M ⊨ iDelta0Theory] {k t c₀ : M} {C : ℕ}
    (h : isBdAllCodeArithFormula.Realize Empty.elim ![(C : M), k, t, c₀]) :
    ∃ kv tv c0v : ℕ, k = (kv : M) ∧ t = (tv : M) ∧ c₀ = (c0v : M) ∧
      C = Language.allCode (Language.impCode
        (Language.relCode 2 (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)
          (Encodable.encode [Language.varCode (2 * kv + 1), tv])) c0v) := by
  rw [isBdAllCodeArithFormula] at h
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
    realize_subst2_M, realize_bvar_M, fin_snoc_4, fin_snoc_5, fin_snoc_6] at h
  obtain ⟨v, _, l, _, b, _, ⟨⟨hv, hl⟩, hb⟩, ha⟩ := h
  obtain ⟨bv, hbv, hCall⟩ := isAllCodeArith_iff.mp ha; rw [hbv] at hb
  obtain ⟨lv, c0v, hlv, hc0v, hCb⟩ := isImpCodeArith_iff.mp hb; rw [hlv] at hl
  obtain ⟨vv, tv, hvv, htv, hCl⟩ := isLeCodeArith_iff.mp hl; rw [hvv] at hv
  obtain ⟨kv, hkv, hCv⟩ := isVarCodeArith_iff.mp hv
  exact ⟨kv, tv, c0v, hkv, htv, hc0v, by rw [hCall, hCb, hCl, hCv]⟩

lemma isBdAllCodeArith_fwd [M ⊨ iDelta0Theory] {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    isBdAllCodeArithFormula.Realize Empty.elim
      ![(Language.encodeBoundedFormula (bdAllLe t ψ) : M), (k : M),
        (Language.encodeTerm t : M), (Language.encodeBoundedFormula ψ : M)] := by
  set vv := Language.varCode (2 * k + 1)
  set lv := Language.relCode 2 (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)
    (Encodable.encode [vv, Language.encodeTerm t])
  set c0v := Language.encodeBoundedFormula ψ
  set bv := Language.impCode lv c0v; set C := Language.allCode bv
  have hC : Language.encodeBoundedFormula (bdAllLe t ψ) = C := by
    rw [bdAllLe_def, Language.encodeBoundedFormula_all, Language.encodeBoundedFormula_imp]
    congr 2; exact encode_leAtom_last_M t
  have hbv_lt : bv < C := Language.lt_allCode bv
  have hlv_lt : lv < C := (Language.lt_impCode_left lv c0v).trans hbv_lt
  have hvv_lt : vv < C :=
    (Language.lt_relCode_of_mem (x := vv) (l := [vv, Language.encodeTerm t]) (by simp)).trans hlv_lt
  rw [hC, isBdAllCodeArithFormula]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
    realize_subst2_M, realize_bvar_M, fin_snoc_4, fin_snoc_5, fin_snoc_6]
  refine ⟨(vv : M), natCast_strictMono_M.monotone hvv_lt.le,
    (lv : M), natCast_strictMono_M.monotone hlv_lt.le,
    (bv : M), natCast_strictMono_M.monotone hbv_lt.le,
    ⟨⟨isVarCodeArith_iff.mpr ⟨k, rfl, rfl⟩,
      isLeCodeArith_iff.mpr ⟨vv, _, rfl, rfl, rfl⟩⟩,
     isImpCodeArith_iff.mpr ⟨lv, c0v, rfl, rfl, rfl⟩⟩,
    isAllCodeArith_iff.mpr ⟨bv, rfl, rfl⟩⟩

lemma isBdExCodeArith_inv [M ⊨ iDelta0Theory] {k t c₀ : M} {C : ℕ}
    (h : isBdExCodeArithFormula.Realize Empty.elim ![(C : M), k, t, c₀]) :
    ∃ kv tv c0v : ℕ, k = (kv : M) ∧ t = (tv : M) ∧ c₀ = (c0v : M) ∧
      C = Language.exCode (Language.andCode
        (Language.relCode 2 (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)
          (Encodable.encode [Language.varCode (2 * kv + 1), tv])) c0v) := by
  rw [isBdExCodeArithFormula] at h
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M, realize_subst2_M,
    realize_zero, realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M] at h
  rcases h with ⟨v, _, l, _, nc0, _, imp1, _, n1, _, andc, _, allc, _,
    ⟨⟨⟨⟨⟨⟨⟨hv, hl⟩, hnc0⟩, himp1⟩, hn1⟩, handc⟩, hallc⟩, htop⟩⟩
  obtain ⟨allcv, z0, hallcv, hz0, hCall⟩ := isImpCodeArith_iff.mp htop
  obtain rfl : z0 = 0 := natCast_strictMono_M.injective (by simpa using hz0.symm)
  rw [hallcv] at hallc; obtain ⟨andcv, handcv, hCand⟩ := isAllCodeArith_iff.mp hallc
  rw [handcv] at handc; obtain ⟨n1v, z1, hn1v, hz1, hCn1⟩ := isImpCodeArith_iff.mp handc
  obtain rfl : z1 = 0 := natCast_strictMono_M.injective (by simpa using hz1.symm)
  rw [hn1v] at hn1; obtain ⟨imp1v, z2, himp1v, hz2, hCimp1⟩ := isImpCodeArith_iff.mp hn1
  obtain rfl : z2 = 0 := natCast_strictMono_M.injective (by simpa using hz2.symm)
  rw [himp1v] at himp1; obtain ⟨lv, nc0v, hlv, hnc0v, hClv⟩ := isImpCodeArith_iff.mp himp1
  rw [hnc0v] at hnc0; obtain ⟨c0v, z3, hc0v, hz3, hCc0⟩ := isImpCodeArith_iff.mp hnc0
  obtain rfl : z3 = 0 := natCast_strictMono_M.injective (by simpa using hz3.symm)
  rw [hlv] at hl; obtain ⟨vv, tv, hvv, htv, hCv⟩ := isLeCodeArith_iff.mp hl
  rw [hvv] at hv; obtain ⟨kv, hkv, hKv⟩ := isVarCodeArith_iff.mp hv
  exact ⟨kv, tv, c0v, hkv, htv, hc0v,
    by rw [hCall, hCand, hCn1, hCimp1, hClv, hCc0, hCv, hKv]; rfl⟩

lemma isBdExCodeArith_fwd [M ⊨ iDelta0Theory] {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    isBdExCodeArithFormula.Realize Empty.elim
      ![(Language.encodeBoundedFormula (bdExLe t ψ) : M), (k : M),
        (Language.encodeTerm t : M), (Language.encodeBoundedFormula ψ : M)] := by
  set vv := Language.varCode (2 * k + 1)
  set lv := Language.relCode 2 (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)
    (Encodable.encode [vv, Language.encodeTerm t])
  set c0v := Language.encodeBoundedFormula ψ
  set nc0v := Language.negCode c0v; set imp1v := Language.impCode lv nc0v
  set n1v := Language.negCode imp1v; set andcv := Language.negCode n1v
  set allcv := Language.allCode andcv; set C := Language.negCode allcv
  have hC : Language.encodeBoundedFormula (bdExLe t ψ) = C := by
    rw [bdExLe_def, Language.encodeBoundedFormula_ex, Language.encodeBoundedFormula_inf]
    congr 2; exact encode_leAtom_last_M t
  have hall_lt : allcv < C := Language.lt_impCode_left allcv 0
  have hand_lt : andcv < C := (Language.lt_allCode andcv).trans hall_lt
  have hn1_lt : n1v < C := (Language.lt_impCode_left n1v 0).trans hand_lt
  have himp1_lt : imp1v < C := (Language.lt_impCode_left imp1v 0).trans hn1_lt
  have hnc0_lt : nc0v < C := (Language.lt_impCode_right lv nc0v).trans himp1_lt
  have hlv_lt : lv < C := (Language.lt_impCode_left lv nc0v).trans himp1_lt
  have hvv_lt : vv < C :=
    (Language.lt_relCode_of_mem (x := vv) (l := [vv, Language.encodeTerm t]) (by simp)).trans hlv_lt
  rw [hC, isBdExCodeArithFormula]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M, realize_subst2_M,
    realize_zero, realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  refine ⟨(vv : M), natCast_strictMono_M.monotone hvv_lt.le,
    (lv : M), natCast_strictMono_M.monotone hlv_lt.le,
    (nc0v : M), natCast_strictMono_M.monotone hnc0_lt.le,
    (imp1v : M), natCast_strictMono_M.monotone himp1_lt.le,
    (n1v : M), natCast_strictMono_M.monotone hn1_lt.le,
    (andcv : M), natCast_strictMono_M.monotone hand_lt.le,
    (allcv : M), natCast_strictMono_M.monotone hall_lt.le, ?_, ?_⟩
  · refine ⟨⟨⟨⟨⟨⟨isVarCodeArith_iff.mpr ⟨k, rfl, rfl⟩,
      isLeCodeArith_iff.mpr ⟨vv, _, rfl, rfl, rfl⟩⟩,
      isImpCodeArith_iff.mpr ⟨c0v, 0, rfl, by simp, rfl⟩⟩,
      isImpCodeArith_iff.mpr ⟨lv, nc0v, rfl, rfl, rfl⟩⟩,
      isImpCodeArith_iff.mpr ⟨imp1v, 0, rfl, by simp, rfl⟩⟩,
      isImpCodeArith_iff.mpr ⟨n1v, 0, rfl, by simp, rfl⟩⟩,
      isAllCodeArith_iff.mpr ⟨andcv, rfl, rfl⟩⟩
  · exact isImpCodeArith_iff.mpr ⟨allcv, 0, rfl, by simp, rfl⟩

end SyntaxPredRealize

end SyntaxCoding

/-! ### 2. Bounded Sequence Extraction and Canonical Environment Coding -/

section EnvCoding

lemma two_pos_M {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] : (0 : M) < 2 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [← one_add_one_eq_two]; exact add_pos zero_lt_one zero_lt_one

lemma exists_pair_M {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    (a b : M) : ∃ p : M, pairFormula.Realize Empty.elim ![a, b, p] := by
  by_cases h : a < b
  · exact ⟨b * b + a,
      (realize_pairFormula_iff_of_models_peanoTheory a b _).mpr (Or.inl ⟨h, rfl⟩)⟩
  · exact ⟨a * a + a + b,
      (realize_pairFormula_iff_of_models_peanoTheory a b _).mpr (Or.inr ⟨not_lt.mp h, rfl⟩)⟩

lemma pair_lt_sq_M {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] {a b p B : M}
    (hp : pairFormula.Realize Empty.elim ![a, b, p]) (ha : a < B) (hb : b < B) : p < B * B := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hle : a + 1 ≤ B ∧ b + 1 ≤ B :=
    ⟨Order.add_one_le_iff.mpr ha, Order.add_one_le_iff.mpr hb⟩
  rcases (realize_pairFormula_iff_of_models_peanoTheory a b p).mp hp with
    ⟨hlt, rfl⟩ | ⟨hleba, rfl⟩
  · calc b * b + a < b * b + (b + b + 1) := add_lt_add_of_le_of_lt le_rfl (hlt.trans (by
          rw [add_assoc]
          exact lt_add_of_pos_right b (add_pos_of_nonneg_of_pos zero_le zero_lt_one)))
      _ = (b + 1) * (b + 1) := by ring
      _ ≤ B * B := mul_le_mul hle.2 hle.2 zero_le zero_le
  · calc a * a + a + b < a * a + a + (a + 1) :=
        add_lt_add_of_le_of_lt le_rfl (Order.lt_add_one_iff.mpr hleba)
      _ = (a + 1) * (a + 1) := by ring
      _ ≤ B * B := mul_le_mul hle.1 hle.1 zero_le zero_le

lemma base2mSeqFormula_le {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] {y i w : M}
    (h : base2mSeqFormula.Realize Empty.elim ![y, i, w]) : y ≤ w := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨m, code, hp, rfl⟩ := (realize_base2mSeqFormula_iff y i w).mp h
  have hdiv : divM code (pow2 (m * i)) ≤ code := by
    obtain ⟨_, h1⟩ := divMod_spec (a := code) (pow2_pos (m * i))
    have hmul : divM code (pow2 (m * i)) ≤ pow2 (m * i) * divM code (pow2 (m * i)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (one_le_of_pos_M (pow2_pos (m * i))) zero_le
    exact hmul.trans (le_self_add.trans h1.symm.le)
  have hmod : modM (divM code (pow2 (m * i))) (pow2 m) ≤ divM code (pow2 (m * i)) := by
    obtain ⟨_, h2⟩ := divMod_spec (a := divM code (pow2 (m * i))) (pow2_pos m)
    exact le_add_self.trans h2.symm.le
  exact hmod.trans (hdiv.trans (pairFormula_le_M hp).2)

lemma divM_one_M {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ iDelta0Theory] (x : M) : divM x 1 = x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact divM_eq zero_lt_one (by ring)

lemma divM_shift_mul {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ iDelta0Theory] {a b c d : M} (hb : 0 < b) (hd : 0 < d) (hab : a < b) :
    divM (a + b * c) (b * d) = divM c d := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨hrd, hcd⟩ := divMod_spec (a := c) hd
  have hlt : a + b * modM c d < b * d := calc
    a + b * modM c d < b + b * modM c d := add_lt_add_of_lt_of_le hab le_rfl
    _ = b * (modM c d + 1) := by ring
    _ ≤ b * d := mul_le_mul_of_nonneg_left (Order.add_one_le_iff.mpr hrd) hb.le
  exact divM_eq hlt (by calc a + b * c = a + b * (d * divM c d + modM c d) := by rw [← hcd]
    _ = b * d * divM c d + (a + b * modM c d) := by ring)

lemma digit_concat_lt {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ iDelta0ExpTheory] {m L₁ code₁ code₂ j : M} (hj : j < L₁) :
    modM (divM (code₁ + code₂ * pow2 (m * L₁)) (pow2 (m * j))) (pow2 m) =
      modM (divM code₁ (pow2 (m * j))) (pow2 m) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨d, hd⟩ := exists_add_of_le (Order.add_one_le_iff.mpr hj)
  have hpow : code₂ * pow2 (m * L₁) = pow2 (m * j) * (pow2 m * (code₂ * pow2 (m * d))) := by
    rw [hd, show m * (j + 1 + d) = m * j + (m + m * d) by ring, pow2_add, pow2_add]; ring
  rw [hpow, divM_add_mul (pow2_pos _), modM_add_mul (pow2_pos _)]

lemma digit_concat_ge {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ iDelta0ExpTheory] {m L₁ code₁ code₂ j : M} (hc₁ : code₁ < pow2 (m * L₁)) :
    modM (divM (code₁ + code₂ * pow2 (m * L₁)) (pow2 (m * (L₁ + j)))) (pow2 m) =
      modM (divM code₂ (pow2 (m * j))) (pow2 m) := by
  rw [mul_add, pow2_add, mul_comm code₂ (pow2 (m * L₁)),
    divM_shift_mul (pow2_pos _) (pow2_pos _) hc₁]

lemma concat_lt_pow2 {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ iDelta0ExpTheory] {m L₁ L₂ code₁ code₂ : M}
    (hc₁ : code₁ < pow2 (m * L₁)) (hc₂ : code₂ < pow2 (m * L₂)) :
    code₁ + code₂ * pow2 (m * L₁) < pow2 (m * (L₁ + L₂)) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  calc code₁ + code₂ * pow2 (m * L₁)
      < pow2 (m * L₁) + code₂ * pow2 (m * L₁) := add_lt_add_of_lt_of_le hc₁ le_rfl
    _ = (code₂ + 1) * pow2 (m * L₁) := by ring
    _ ≤ pow2 (m * L₂) * pow2 (m * L₁) :=
        mul_le_mul_of_nonneg_right (Order.add_one_le_iff.mpr hc₂) (pow2_pos _).le
    _ = pow2 (m * (L₁ + L₂)) := by rw [← pow2_add, add_comm (m * L₂), ← mul_add]

/-- $\Delta_0$-formula `bdSeqAtFormula` (`&0 = c_exp, &1 = d_exp, &2 = E, &3 = m, &4 = code,
&5 = idx, &6 = val`) asserting `m ≤ E`, `m * idx ≤ E`, and `modM (divM code (pow2 (m * idx)))
(pow2 m) = val` relative to an exponential witness `(c_exp, d_exp)` for `E`. -/
def bdSeqAtFormula : Language.arithmetic.BoundedFormula Empty 7 :=
  Term.le (L := Language.arithmetic) (&3) (&2) ⊓
    Term.le (L := Language.arithmetic) (&3 * &5) (&2) ⊓
    bdExLe (&0) (bdExLe (&0) (
      betaRemFormula.substBound ![&0, &1, &3 * &5, &7] ⊓
      betaRemFormula.substBound ![&0, &1, &3, &8] ⊓
      digitAtFormula.substBound ![&4, &7, &8, &6]))

theorem isOrderDelta0_bdSeqAtFormula : bdSeqAtFormula.IsOrderDelta0 :=
  ((isOrderDelta0_term_le_M _ _).inf (isOrderDelta0_term_le_M _ _)).inf
    (.bdExLe _ (.bdExLe _ (((isOrderDelta0_betaRemFormula.substBound _).inf
      (isOrderDelta0_betaRemFormula.substBound _)).inf
      (isOrderDelta0_digitAtFormula.substBound _))))

theorem realize_bdSeqAtFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] {c d E m code idx val : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d]) :
    bdSeqAtFormula.Realize Empty.elim ![c, d, E, m, code, idx, val] ↔
      m ≤ E ∧ m * idx ≤ E ∧ modM (divM code (pow2 (m * idx))) (pow2 m) = val := by
  simp only [bdSeqAtFormula, BoundedFormula.realize_inf, Term.realize_le, realize_bdExLe,
    realize_subst4_M, realize_mul, realize_bvar_M]
  refine ⟨fun ⟨⟨hmE, hmiE⟩, p, _, B, _, ⟨hbp, hbB⟩, hdig⟩ ↦ ?_,
    fun ⟨hmE, hmiE, hmod⟩ ↦ ?_⟩
  · rw [betaRemFormula_unique hbp (betaRem_of_expWitness_le hw hmiE),
      betaRemFormula_unique hbB (betaRem_of_expWitness_le hw hmE),
      realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)] at hdig
    exact ⟨hmE, hmiE, hdig⟩
  · obtain ⟨hp, hbp⟩ := pow2_le_of_expWitness hw hmiE
    obtain ⟨hB, hbB⟩ := pow2_le_of_expWitness hw hmE
    exact ⟨⟨hmE, hmiE⟩, pow2 (m * idx), hp, pow2 m, hB, ⟨hbp, hbB⟩,
      (realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)).mpr hmod⟩

/-- Environment predicate `IsArithEnv xs e` asserting that `e = pair k w` where `w` encodes
`xs : Fin k → M` via `base2mSeqFormula`. -/
def IsArithEnv {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    {k : ℕ} (xs : Fin k → M) (e : M) : Prop :=
  ∃ w : M, pairFormula.Realize Empty.elim ![(k : M), w, e] ∧
    ∀ i : Fin k, base2mSeqFormula.Realize Empty.elim ![xs i, (i.val : M), w]

theorem isArithEnv_default {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] : IsArithEnv (default : Fin 0 → M) (0 : M) :=
  ⟨0, by simpa [Nat.pair] using pairFormula_natCast_M (M := M) 0 0, fun i ↦ Fin.elim0 i⟩

theorem isArithEnv_unique {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ iDelta0ExpTheory] {k : ℕ} {xs₁ xs₂ : Fin k → M} {e : M}
    (h₁ : IsArithEnv xs₁ e) (h₂ : IsArithEnv xs₂ e) : xs₁ = xs₂ := by
  obtain ⟨w₁, hp₁, hw₁⟩ := h₁; obtain ⟨w₂, hp₂, hw₂⟩ := h₂
  obtain ⟨_, rfl⟩ := pairFormula_inj_M hp₁ hp₂
  ext i; exact base2mSeqFormula_unique (hw₁ i) (hw₂ i)

/-- Formula `arithExtendEnvFormula` (`&0 = e, &1 = x, &2 = e'`) extending environment `e`
with `x` into `e'`. -/
def arithExtendEnvFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' ∃' ∃' (
    pairFormula.substBound ![&3, &4, &0] ⊓
    pairFormula.substBound ![&3 + 1, &5, &2] ⊓
    bdAllLe (&3) (Term.lt (L := Language.arithmetic) (&6) (&3) ⟹ bdExLe (&4) (
      base2mSeqFormula.substBound ![&7, &6, &4] ⊓
      base2mSeqFormula.substBound ![&7, &6, &5])) ⊓
    base2mSeqFormula.substBound ![&1, &3, &5])

theorem realize_arithExtendEnvFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] {k : ℕ} {xs : Fin k → M} {e x e' : M}
    (he : IsArithEnv xs e) :
    arithExtendEnvFormula.Realize Empty.elim ![e, x, e'] ↔ IsArithEnv (Fin.snoc xs x) e' := by
  obtain ⟨w, hpw, hw⟩ := he
  simp only [arithExtendEnvFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllLe, BoundedFormula.realize_imp, Term.realize_lt, realize_bdExLe,
    realize_subst3_M, realize_add, realize_one, realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  refine ⟨fun ⟨k', w', w'', ⟨⟨⟨hp1, hp2⟩, hall⟩, hlast⟩⟩ ↦ ?_,
    fun ⟨w'', hpw'', hw''⟩ ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := pairFormula_inj_M hp1 hpw
    refine ⟨w'', by simpa [Nat.cast_add, Nat.cast_one] using hp2, fun j ↦ ?_⟩
    refine Fin.lastCases (by simpa using hlast) (fun i ↦ ?_) j
    have hik : (i.val : M) < (k : M) := natCast_strictMono_M i.isLt
    obtain ⟨y, _, hyw, hyw''⟩ := hall (i.val : M) hik.le hik
    obtain rfl : y = xs i := base2mSeqFormula_unique hyw (hw i)
    simpa using hyw''
  · refine ⟨(k : M), w, w'', ⟨⟨⟨hpw, ?_⟩, fun i _ hi ↦ ?_⟩, ?_⟩⟩
    · simpa [Nat.cast_add, Nat.cast_one] using hpw''
    · obtain ⟨j, rfl⟩ := lt_natCast_iff_M.mp hi
      exact ⟨xs j, base2mSeqFormula_le (hw j), hw j, by simpa using hw'' j.castSucc⟩
    · simpa using hw'' (Fin.last k)

theorem exists_arithExtendEnvFormula {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] {k : ℕ} {xs : Fin k → M} {e : M}
    (he : IsArithEnv xs e) (x : M) :
    ∃ e' : M, arithExtendEnvFormula.Realize Empty.elim ![e, x, e'] := by
  obtain ⟨w, hpw, hw⟩ := he
  obtain ⟨w', hw'⟩ := exists_base2mSeqFormula_extend w x (k : M)
  obtain ⟨e', he'⟩ := exists_pair_M ((k + 1 : ℕ) : M) w'
  refine ⟨e',
    (realize_arithExtendEnvFormula_iff ⟨w, hpw, hw⟩).mpr ⟨w', he', fun j ↦ ?_⟩⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [Fin.snoc_last, Fin.val_last]
    exact (hw' (k : M) le_rfl x).mpr (Or.inr ⟨rfl, rfl⟩)
  · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    exact (hw' (i.val : M) (natCast_strictMono_M i.isLt).le (xs i)).mpr
      (Or.inl ⟨natCast_strictMono_M i.isLt, hw i⟩)

lemma exists_clean_env_code {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] :
    ∀ {k : ℕ} (xs : Fin k → M) (m_env : M), (∀ i : Fin k, xs i < pow2 m_env) →
      ∃ code_env < pow2 (m_env * (k : M)), ∀ i : Fin k,
        modM (divM code_env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i
  | 0, _, _, _ => by
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    exact ⟨0, by simp [pow2_zero], fun i ↦ Fin.elim0 i⟩
  | k + 1, xs, m_env, hlt => by
    obtain ⟨c₀, hc₀, hdig⟩ := exists_clean_env_code (M := M)
      (fun i : Fin k ↦ xs i.castSucc) m_env fun i ↦ hlt i.castSucc
    refine ⟨c₀ + xs (Fin.last k) * pow2 (m_env * (k : M)), ?_, fun j ↦ ?_⟩
    · rw [Nat.cast_succ]; exact concat_lt_pow2 hc₀ (by simpa using hlt (Fin.last k))
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.val_last]
        rw [divM_eq hc₀ (show c₀ + xs (Fin.last k) * pow2 (m_env * (k : M)) =
          pow2 (m_env * (k : M)) * xs (Fin.last k) + c₀ by ring),
          modM_of_lt (hlt (Fin.last k))]
      · simp only [Fin.val_castSucc]
        rw [digit_concat_lt (natCast_strictMono_M i.isLt), hdig i]

/-- Maximum of a finite tuple `xs : Fin k → M` inside an ordered semiring. -/
def maxFin {M : Type*} [CommSemiring M] [LinearOrder M] : ∀ {k : ℕ}, (Fin k → M) → M
  | 0, _ => 0
  | _ + 1, xs => max (maxFin fun i ↦ xs i.castSucc) (xs (Fin.last _))

lemma le_maxFin {M : Type*} [CommSemiring M] [LinearOrder M] :
    ∀ {k : ℕ} (xs : Fin k → M) (i : Fin k), xs i ≤ maxFin xs
  | 0, _, i => Fin.elim0 i
  | _ + 1, xs, i => Fin.lastCases (le_max_right _ _)
      (fun j ↦ (le_maxFin (fun r ↦ xs r.castSucc) j).trans (le_max_left _ _)) i

end EnvCoding

end FirstOrder.Arithmetic

