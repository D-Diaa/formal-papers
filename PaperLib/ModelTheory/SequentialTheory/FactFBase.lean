module

public import PaperLib.ModelTheory.SequentialTheory.FactFCut
public import PaperLib.ModelTheory.SequentialTheory.HierarchyCoding
public import PaperLib.ModelTheory.SequentialTheory.Sequential
public import PaperLib.ModelTheory.SequentialTheory.TarskiRosser

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import TauCeti.ModelTheory.Semantics

/-!
# Arithmetic Code Formulas, Cut Intersection, and Tuple Coding Helpers

This module provides reusable building blocks for partial satisfaction in sequential theories:

1. **Arithmetic syntax-code formulas (`FirstOrder.Arithmetic`)**: bounded arithmetic formulas
   `varCodeF`, `falsumCodeF`, `equalCodeF`, `impCodeF`, `allCodeF`, `funcCodeF`, `relCodeF`,
   `maxF`, `isOneF`, `succF`, `max1F`, `max1SuccF`, together with uniqueness,
   disjointness, and strict subcode descent inequalities over `paMinusTheory`.
2. **Cut intersection and truth-predicate lifting**:
   `FirstOrder.Language.SyntacticInterpretation.IsDefinableCut.inf`,
   `FirstOrder.Language.SyntacticInterpretation.IsDefinableCut.evalNumeral_mem`, and
   `FirstOrder.Language.Theory.HasTruthPredicateFor.of_restrictCut`.
3. **Bounded quantifier, substitution, tuple, and environment-extension combinators**:
   `exsN`, `allsN`, `conjFin`, `disjFin`, `subst1`..`subst4`, `domTerm`, `eqTerms`,
   `transArith1`..`transArith4`, `seqEntryAt`, `isEnvExtendF`, `isTuple2F`, `isTuple4F`,
   together with complete realization characterizations and sequential existence theorems.
-/

@[expose] public section

/-! ### 1. Arithmetic Syntax-Code Formulas over `paMinusTheory` -/

namespace FirstOrder.Arithmetic

open FirstOrder Language Structure BoundedFormula

section ArithCodeFormulas

/-- Arithmetic formula asserting `c = pair(0, v)` (`![v, c]`). -/
def varCodeF : Language.arithmetic.BoundedFormula Empty 2 :=
  pairFormula.substBound ![0, &0, &1]

/-- Arithmetic formula asserting `c = 0` (`![c]`). -/
def falsumCodeF : Language.arithmetic.BoundedFormula Empty 1 :=
  (&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' 0

/-- Arithmetic formula asserting `c = pair(k, pair(a, b))` (`![a, b, c]`). -/
def pair2CodeF (k : ℕ) : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' (pairFormula.substBound ![&0, &1, &3] ⊓
    pairFormula.substBound ![((k : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 4)), &3, &2])

/-- Arithmetic formula asserting `c = pair(1, pair(t₁, t₂))` (`![t₁, t₂, c]`). -/
def equalCodeF : Language.arithmetic.BoundedFormula Empty 3 := pair2CodeF 1

/-- Arithmetic formula asserting `c = pair(3, pair(a, b))` (`![a, b, c]`). -/
def impCodeF : Language.arithmetic.BoundedFormula Empty 3 := pair2CodeF 3

/-- Arithmetic formula asserting `c = pair(4, a)` (`![a, c]`). -/
def allCodeF : Language.arithmetic.BoundedFormula Empty 2 :=
  pairFormula.substBound ![((4 : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 2)), &0, &1]

/-- Arithmetic formula asserting `c = pair(tag, pair(n, pair(s, args)))` (`![n, s, args, c]`). -/
def taggedTripleCodeF (tag : ℕ) : Language.arithmetic.BoundedFormula Empty 4 :=
  ∃' ∃' (pairFormula.substBound ![&1, &2, &4] ⊓
    pairFormula.substBound ![&0, &4, &5] ⊓
    pairFormula.substBound ![((tag : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 6)), &5, &3])

/-- Arithmetic formula asserting `c = funcCode n f args` (`![n, f, args, c]`). -/
def funcCodeF : Language.arithmetic.BoundedFormula Empty 4 := taggedTripleCodeF 1

/-- Arithmetic formula asserting `c = relCode n r args` (`![n, r, args, c]`). -/
def relCodeF : Language.arithmetic.BoundedFormula Empty 4 := taggedTripleCodeF 2

/-- Arithmetic formula asserting `m = max a b` (`![a, b, m]`). -/
def maxF : Language.arithmetic.BoundedFormula Empty 3 :=
  (Term.le (L := Language.arithmetic) (&0) (&1) ⊓
    ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' &1)) ⊔
  (Term.le (L := Language.arithmetic) (&1) (&0) ⊓
    ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' &0))

/-- Arithmetic formula asserting `&0 = 1` (`![x]`). -/
def isOneF : Language.arithmetic.BoundedFormula Empty 1 :=
  (&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' 1

/-- Arithmetic formula asserting `&1 = &0 + 1` (`![x, y]`). -/
def succF : Language.arithmetic.BoundedFormula Empty 2 :=
  (&1 : Language.arithmetic.Term (Empty ⊕ Fin 2)) =' (&0 + 1)

/-- Arithmetic formula asserting `&1 = max 1 &0` (`![x, m]`). -/
def max1F : Language.arithmetic.BoundedFormula Empty 2 :=
  maxF.substBound ![1, &0, &1]

/-- Arithmetic formula asserting `&1 = max 1 &0 + 1` (`![x, m]`). -/
def max1SuccF : Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' (maxF.substBound ![1, &0, &2] ⊓
    ((&1 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&2 + 1)))

private lemma realize_subst3_arith {M : Type*} [Language.arithmetic.Structure M] {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

theorem realize_varCodeF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (v c : M) :
    varCodeF.Realize Empty.elim ![v, c] ↔ pairFormula.Realize Empty.elim ![0, v, c] := by
  rw [varCodeF, realize_subst3_arith]
  simp only [realize_zero, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  exact iff_of_eq (congrArg (pairFormula.Realize Empty.elim) (by ext j; fin_cases j <;> rfl))

theorem realize_falsumCodeF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c : M) :
    falsumCodeF.Realize Empty.elim ![c] ↔ c = 0 := by
  simp [falsumCodeF]

theorem realize_pair2CodeF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k : ℕ) (a b c : M) :
    (pair2CodeF k).Realize Empty.elim ![a, b, c] ↔
      ∃ q : M, pairFormula.Realize Empty.elim ![a, b, q] ∧
        pairFormula.Realize Empty.elim ![(k : M), q, c] := by
  rw [pair2CodeF]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst3_arith,
    realize_natCast_eq_evalNumeral, evalNumeral_eq_natCast]
  rfl

theorem realize_equalCodeF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (t₁ t₂ c : M) :
    equalCodeF.Realize Empty.elim ![t₁, t₂, c] ↔
      ∃ q : M, pairFormula.Realize Empty.elim ![t₁, t₂, q] ∧
        pairFormula.Realize Empty.elim ![(1 : M), q, c] := by
  rw [equalCodeF]; simpa only [Nat.cast_one] using realize_pair2CodeF_iff 1 t₁ t₂ c

theorem realize_impCodeF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a b c : M) :
    impCodeF.Realize Empty.elim ![a, b, c] ↔
      ∃ q : M, pairFormula.Realize Empty.elim ![a, b, q] ∧
        pairFormula.Realize Empty.elim ![((3 : ℕ) : M), q, c] :=
  realize_pair2CodeF_iff 3 a b c

theorem realize_allCodeF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a c : M) :
    allCodeF.Realize Empty.elim ![a, c] ↔
      pairFormula.Realize Empty.elim ![((4 : ℕ) : M), a, c] := by
  rw [allCodeF, realize_subst3_arith]
  simp only [realize_natCast_eq_evalNumeral, evalNumeral_eq_natCast]
  exact iff_of_eq (congrArg (pairFormula.Realize Empty.elim) (by ext j; fin_cases j <;> rfl))

theorem realize_taggedTripleCodeF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (tag : ℕ) (n s args c : M) :
    (taggedTripleCodeF tag).Realize Empty.elim ![n, s, args, c] ↔
      ∃ q₁ q₂ : M, pairFormula.Realize Empty.elim ![s, args, q₁] ∧
        pairFormula.Realize Empty.elim ![n, q₁, q₂] ∧
        pairFormula.Realize Empty.elim ![(tag : M), q₂, c] := by
  rw [taggedTripleCodeF]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst3_arith,
    realize_natCast_eq_evalNumeral, evalNumeral_eq_natCast, and_assoc]
  rfl

theorem realize_funcCodeF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (n f args c : M) :
    funcCodeF.Realize Empty.elim ![n, f, args, c] ↔
      ∃ q₁ q₂ : M, pairFormula.Realize Empty.elim ![f, args, q₁] ∧
        pairFormula.Realize Empty.elim ![n, q₁, q₂] ∧
        pairFormula.Realize Empty.elim ![(1 : M), q₂, c] := by
  rw [funcCodeF]; simpa only [Nat.cast_one] using realize_taggedTripleCodeF_iff 1 n f args c

theorem realize_relCodeF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (n r args c : M) :
    relCodeF.Realize Empty.elim ![n, r, args, c] ↔
      ∃ q₁ q₂ : M, pairFormula.Realize Empty.elim ![r, args, q₁] ∧
        pairFormula.Realize Empty.elim ![n, q₁, q₂] ∧
        pairFormula.Realize Empty.elim ![((2 : ℕ) : M), q₂, c] :=
  realize_taggedTripleCodeF_iff 2 n r args c

theorem realize_maxF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a b m : M) :
    maxF.Realize Empty.elim ![a, b, m] ↔ m = max a b := by
  rw [maxF]
  simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, Term.realize_le,
    BoundedFormula.realize_bdEqual]
  change (a ≤ b ∧ m = b) ∨ (b ≤ a ∧ m = a) ↔ m = max a b
  rcases le_total a b with hab | hba
  · constructor
    · rintro (⟨_, rfl⟩ | ⟨hba, rfl⟩)
      · exact (max_eq_right hab).symm
      · exact (max_eq_left hba).symm
    · intro h; exact Or.inl ⟨hab, h.trans (max_eq_right hab)⟩
  · constructor
    · rintro (⟨hab, rfl⟩ | ⟨_, rfl⟩)
      · exact (max_eq_right hab).symm
      · exact (max_eq_left hba).symm
    · intro h; exact Or.inr ⟨hba, h.trans (max_eq_left hba)⟩

theorem realize_isOneF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (x : M) :
    isOneF.Realize Empty.elim ![x] ↔ x = 1 := by
  simp [isOneF]

theorem realize_succF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (x y : M) :
    succF.Realize Empty.elim ![x, y] ↔ y = x + 1 := by
  simp [succF]

theorem realize_max1F_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (x m : M) :
    max1F.Realize Empty.elim ![x, m] ↔ m = max 1 x := by
  rw [max1F, realize_subst3_arith]
  simp only [realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  simpa using realize_maxF_iff (1 : M) x m

theorem realize_max1SuccF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (x m : M) :
    max1SuccF.Realize Empty.elim ![x, m] ↔ m = max 1 x + 1 := by
  rw [max1SuccF]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst3_arith,
    BoundedFormula.realize_bdEqual, realize_one, realize_add]
  have hsub : ∀ a : M,
      maxF.Realize Empty.elim
        ![1, (Fin.snoc (α := fun _ ↦ M) ![x, m] a 0),
          (Fin.snoc (α := fun _ ↦ M) ![x, m] a 2)] ↔ a = max 1 x := fun a ↦ by
    have h0 : Fin.snoc (α := fun _ ↦ M) ![x, m] a 0 = x := by simp [Fin.snoc]
    have h2 : Fin.snoc (α := fun _ ↦ M) ![x, m] a 2 = a := by simp [Fin.snoc]
    rw [h0, h2, realize_maxF_iff]
  constructor
  · rintro ⟨a, ha1, ha2⟩
    have h1 := (hsub a).mp ha1
    have h1' : Fin.snoc (α := fun _ ↦ M) ![x, m] a 1 = m := by simp [Fin.snoc]
    have h2' : Fin.snoc (α := fun _ ↦ M) ![x, m] a 2 = a := by simp [Fin.snoc]
    simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, h1', h2'] at ha2
    rw [ha2, h1]
  · intro hm
    refine ⟨max 1 x, (hsub _).mpr rfl, ?_⟩
    subst hm
    simp

@[simp]
theorem realize_varCodeF_nat (v c : ℕ) :
    varCodeF.Realize Empty.elim ![v, c] ↔ c = varCode v := by
  rw [realize_varCodeF_iff, realize_pairFormula_iff, eq_comm]; rfl

@[simp]
theorem realize_falsumCodeF_nat (c : ℕ) :
    falsumCodeF.Realize Empty.elim ![c] ↔ c = falsumCode := by
  rw [realize_falsumCodeF_iff]; rfl

@[simp]
theorem realize_equalCodeF_nat (t₁ t₂ c : ℕ) :
    equalCodeF.Realize Empty.elim ![t₁, t₂, c] ↔ c = equalCode t₁ t₂ := by
  rw [realize_equalCodeF_iff]
  simp only [realize_pairFormula_iff, exists_eq_left']
  exact eq_comm

@[simp]
theorem realize_impCodeF_nat (a b c : ℕ) :
    impCodeF.Realize Empty.elim ![a, b, c] ↔ c = impCode a b := by
  rw [realize_impCodeF_iff]
  simp only [realize_pairFormula_iff, exists_eq_left']
  exact eq_comm

@[simp]
theorem realize_allCodeF_nat (a c : ℕ) :
    allCodeF.Realize Empty.elim ![a, c] ↔ c = allCode a := by
  rw [realize_allCodeF_iff, realize_pairFormula_iff, eq_comm]; rfl

@[simp]
theorem realize_funcCodeF_nat (n f args c : ℕ) :
    funcCodeF.Realize Empty.elim ![n, f, args, c] ↔ c = funcCode n f args := by
  rw [realize_funcCodeF_iff]
  simp only [realize_pairFormula_iff]
  exact ⟨fun ⟨_, _, h1, h2, h3⟩ ↦ (by subst h1 h2; exact h3.symm),
    fun h ↦ ⟨_, _, rfl, rfl, h.symm⟩⟩

@[simp]
theorem realize_relCodeF_nat (n r args c : ℕ) :
    relCodeF.Realize Empty.elim ![n, r, args, c] ↔ c = relCode n r args := by
  rw [realize_relCodeF_iff]
  simp only [realize_pairFormula_iff]
  exact ⟨fun ⟨_, _, h1, h2, h3⟩ ↦ (by subst h1 h2; exact h3.symm),
    fun h ↦ ⟨_, _, rfl, rfl, h.symm⟩⟩

section PaMinusCodeProps

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ paMinusTheory]

private lemma natCast_injective_paMinus {a b : ℕ} (h : (a : M) = (b : M)) : a = b := by
  have _ : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
  have _ : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
  exact evalNumeral_injective (M := M) (by simpa [evalNumeral_eq_natCast] using h)

private lemma natCast_ne_paMinus {a b : ℕ} (hne : a ≠ b) : (a : M) ≠ (b : M) :=
  fun h ↦ hne (natCast_injective_paMinus h)

theorem two_mul_add_one_inj_paMinus {j₁ j₂ : M}
    (h : j₁ + j₁ + 1 = j₂ + j₂ + 1) : j₁ = j₂ := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hj := add_right_cancel h
  exact (lt_trichotomy j₁ j₂).elim (fun hlt ↦ absurd hj (ne_of_lt (add_lt_add hlt hlt)))
    (fun h' ↦ h'.elim id fun hgt ↦ absurd hj.symm (ne_of_lt (add_lt_add hgt hgt)))

omit [M ⊨ paMinusTheory] in
theorem existsUnique_pair2CodeF_of_paMinus (k : ℕ) (a b : M) :
    ∃! c : M, (pair2CodeF k).Realize Empty.elim ![a, b, c] := by
  obtain ⟨q, hq, hqu⟩ := existsUnique_pairFormula_of_paMinus a b
  obtain ⟨c, hc, hcu⟩ := existsUnique_pairFormula_of_paMinus (k : M) q
  refine ⟨c, (realize_pair2CodeF_iff k a b c).mpr ⟨q, hq, hc⟩, fun c' hc' ↦ ?_⟩
  obtain ⟨q', hq', hc''⟩ := (realize_pair2CodeF_iff k a b c').mp hc'
  have hqq : q' = q := hqu q' hq'
  subst hqq; exact hcu c' hc''

omit [M ⊨ paMinusTheory] in
theorem existsUnique_taggedTripleCodeF_of_paMinus (tag : ℕ) (n s args : M) :
    ∃! c : M, (taggedTripleCodeF tag).Realize Empty.elim ![n, s, args, c] := by
  obtain ⟨q₁, hq₁, hqu₁⟩ := existsUnique_pairFormula_of_paMinus s args
  obtain ⟨q₂, hq₂, hqu₂⟩ := existsUnique_pairFormula_of_paMinus n q₁
  obtain ⟨c, hc, hcu⟩ := existsUnique_pairFormula_of_paMinus (tag : M) q₂
  refine ⟨c, (realize_taggedTripleCodeF_iff tag n s args c).mpr ⟨q₁, q₂, hq₁, hq₂, hc⟩,
    fun c' hc' ↦ ?_⟩
  obtain ⟨q₁', q₂', hq₁', hq₂', hc''⟩ := (realize_taggedTripleCodeF_iff tag n s args c').mp hc'
  obtain rfl := hqu₁ q₁' hq₁'
  obtain rfl := hqu₂ q₂' hq₂'
  exact hcu c' hc''

theorem pair2CodeF_inj_of_paMinus {k₁ k₂ : ℕ} {a₁ b₁ a₂ b₂ c : M}
    (h₁ : (pair2CodeF k₁).Realize Empty.elim ![a₁, b₁, c])
    (h₂ : (pair2CodeF k₂).Realize Empty.elim ![a₂, b₂, c]) :
    k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨q₁, hq₁, hc₁⟩ := (realize_pair2CodeF_iff k₁ a₁ b₁ c).mp h₁
  obtain ⟨q₂, hq₂, hc₂⟩ := (realize_pair2CodeF_iff k₂ a₂ b₂ c).mp h₂
  obtain ⟨hk, hqq⟩ := pairFormula_inj_of_paMinus hc₁ hc₂
  subst hqq
  obtain ⟨ha, hb⟩ := pairFormula_inj_of_paMinus hq₁ hq₂
  exact ⟨natCast_injective_paMinus hk, ha, hb⟩

theorem taggedTripleCodeF_inj_of_paMinus {t₁ t₂ : ℕ} {n₁ s₁ args₁ n₂ s₂ args₂ c : M}
    (h₁ : (taggedTripleCodeF t₁).Realize Empty.elim ![n₁, s₁, args₁, c])
    (h₂ : (taggedTripleCodeF t₂).Realize Empty.elim ![n₂, s₂, args₂, c]) :
    t₁ = t₂ ∧ n₁ = n₂ ∧ s₁ = s₂ ∧ args₁ = args₂ := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hc₁⟩ := (realize_taggedTripleCodeF_iff t₁ n₁ s₁ args₁ c).mp h₁
  obtain ⟨p₂, q₂, hp₂, hq₂, hc₂⟩ := (realize_taggedTripleCodeF_iff t₂ n₂ s₂ args₂ c).mp h₂
  obtain ⟨ht, hqq⟩ := pairFormula_inj_of_paMinus hc₁ hc₂
  subst hqq
  obtain ⟨hn, hpp⟩ := pairFormula_inj_of_paMinus hq₁ hq₂
  subst hpp
  obtain ⟨hs, hargs⟩ := pairFormula_inj_of_paMinus hp₁ hp₂
  exact ⟨natCast_injective_paMinus ht, hn, hs, hargs⟩

theorem equalCodeF_lt_of_paMinus {t₁ t₂ c : M}
    (h : equalCodeF.Realize Empty.elim ![t₁, t₂, c]) : t₁ < c ∧ t₂ < c := by
  obtain ⟨q, hq, hc⟩ := (realize_equalCodeF_iff t₁ t₂ c).mp h
  have hle := pairFormula_le_of_paMinus hq
  have hlt := lt_pairFormula_of_one_le (le_rfl : (1 : M) ≤ 1) hc
  exact ⟨hle.1.trans_lt hlt, hle.2.1.trans_lt hlt⟩

theorem impCodeF_lt_of_paMinus {a b c : M}
    (h : impCodeF.Realize Empty.elim ![a, b, c]) :
    a + (1 + 1) < c ∧ b + (1 + 1) < c ∧ a < c ∧ b < c := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨q, hq, hc⟩ := (realize_impCodeF_iff a b c).mp h
  have hle := pairFormula_le_of_paMinus hq
  have h3 : (1 + 1 + 1 : M) ≤ ((3 : ℕ) : M) := by
    rw [show ((3 : ℕ) : M) = 1 + 1 + 1 by norm_num]
  have hlt := add_two_lt_pairFormula_of_three_le h3 hc
  have ha2 : a + (1 + 1) < c :=
    lt_of_le_of_lt (add_le_add hle.1 le_rfl) hlt
  have hb2 : b + (1 + 1) < c :=
    lt_of_le_of_lt (add_le_add hle.2.1 le_rfl) hlt
  exact ⟨ha2, hb2, lt_of_le_of_lt le_self_add ha2, lt_of_le_of_lt le_self_add hb2⟩

theorem allCodeF_lt_of_paMinus {a c : M}
    (h : allCodeF.Realize Empty.elim ![a, c]) : a + (1 + 1) < c ∧ a < c := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_allCodeF_iff] at h
  have h4 : (1 + 1 + 1 : M) ≤ ((4 : ℕ) : M) := by
    rw [show ((4 : ℕ) : M) = 1 + 1 + 1 + 1 by norm_num]
    exact le_self_add
  have ha2 := add_two_lt_pairFormula_of_three_le h4 h
  exact ⟨ha2, lt_of_le_of_lt le_self_add ha2⟩

theorem allCodeF_inj_of_paMinus {a₁ a₂ c : M}
    (h₁ : allCodeF.Realize Empty.elim ![a₁, c])
    (h₂ : allCodeF.Realize Empty.elim ![a₂, c]) : a₁ = a₂ := by
  rw [realize_allCodeF_iff] at h₁ h₂
  exact (pairFormula_inj_of_paMinus h₁ h₂).2

theorem funcCodeF_lt_of_paMinus {n f args c : M}
    (h : funcCodeF.Realize Empty.elim ![n, f, args, c]) : args < c := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hc⟩ := (realize_funcCodeF_iff n f args c).mp h
  have h1 := (pairFormula_le_of_paMinus hq₁).2.1
  have h2 := (pairFormula_le_of_paMinus hq₂).2.1
  exact (h1.trans h2).trans_lt (lt_pairFormula_of_one_le (le_rfl : (1 : M) ≤ 1) hc)

theorem relCodeF_lt_of_paMinus {n r args c : M}
    (h : relCodeF.Realize Empty.elim ![n, r, args, c]) : args < c := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨q₁, q₂, hq₁, hq₂, hc⟩ := (realize_relCodeF_iff n r args c).mp h
  have h1 := (pairFormula_le_of_paMinus hq₁).2.1
  have h2 := (pairFormula_le_of_paMinus hq₂).2.1
  have h12 : (1 : M) ≤ ((2 : ℕ) : M) := by
    rw [show ((2 : ℕ) : M) = 1 + 1 by norm_num]
    exact le_self_add
  exact (h1.trans h2).trans_lt (lt_pairFormula_of_one_le h12 hc)

theorem varCode_ne_funcCode_of_paMinus {v n f args c : M}
    (h₁ : varCodeF.Realize Empty.elim ![v, c])
    (h₂ : funcCodeF.Realize Empty.elim ![n, f, args, c]) : False := by
  rw [realize_varCodeF_iff] at h₁
  obtain ⟨_, _, _, _, hc⟩ := (realize_funcCodeF_iff n f args c).mp h₂
  exact natCast_ne_paMinus (by decide : 0 ≠ 1) (by simpa using (pairFormula_inj_of_paMinus h₁ hc).1)

theorem falsumCode_ne_equalCode_of_paMinus {t₁ t₂ c : M}
    (h₁ : falsumCodeF.Realize Empty.elim ![c])
    (h₂ : equalCodeF.Realize Empty.elim ![t₁, t₂, c]) : False := by
  rw [realize_falsumCodeF_iff] at h₁
  have hlt := (equalCodeF_lt_of_paMinus h₂).1
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [h₁] at hlt; exact not_le_of_gt hlt zero_le

theorem falsumCode_ne_relCode_of_paMinus {n r args c : M}
    (h₁ : falsumCodeF.Realize Empty.elim ![c])
    (h₂ : relCodeF.Realize Empty.elim ![n, r, args, c]) : False := by
  rw [realize_falsumCodeF_iff] at h₁
  have hlt := relCodeF_lt_of_paMinus h₂
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [h₁] at hlt; exact not_le_of_gt hlt zero_le

theorem falsumCode_ne_impCode_of_paMinus {a b c : M}
    (h₁ : falsumCodeF.Realize Empty.elim ![c])
    (h₂ : impCodeF.Realize Empty.elim ![a, b, c]) : False := by
  rw [realize_falsumCodeF_iff] at h₁
  have hlt := (impCodeF_lt_of_paMinus h₂).2.2.1
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [h₁] at hlt; exact not_le_of_gt hlt zero_le

theorem falsumCode_ne_allCode_of_paMinus {a c : M}
    (h₁ : falsumCodeF.Realize Empty.elim ![c])
    (h₂ : allCodeF.Realize Empty.elim ![a, c]) : False := by
  rw [realize_falsumCodeF_iff] at h₁
  have hlt := (allCodeF_lt_of_paMinus h₂).2
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [h₁] at hlt; exact not_le_of_gt hlt zero_le

theorem equalCode_ne_relCode_of_paMinus {t₁ t₂ n r args c : M}
    (h₁ : equalCodeF.Realize Empty.elim ![t₁, t₂, c])
    (h₂ : relCodeF.Realize Empty.elim ![n, r, args, c]) : False := by
  obtain ⟨_, _, hc₁⟩ := (realize_equalCodeF_iff t₁ t₂ c).mp h₁
  obtain ⟨_, _, _, _, hc₂⟩ := (realize_relCodeF_iff n r args c).mp h₂
  exact natCast_ne_paMinus (by decide : 1 ≠ 2)
    (by simpa using (pairFormula_inj_of_paMinus hc₁ hc₂).1)

theorem equalCode_ne_impCode_of_paMinus {t₁ t₂ a b c : M}
    (h₁ : equalCodeF.Realize Empty.elim ![t₁, t₂, c])
    (h₂ : impCodeF.Realize Empty.elim ![a, b, c]) : False :=
  absurd (pair2CodeF_inj_of_paMinus h₁ h₂).1 (by decide)

theorem equalCode_ne_allCode_of_paMinus {t₁ t₂ a c : M}
    (h₁ : equalCodeF.Realize Empty.elim ![t₁, t₂, c])
    (h₂ : allCodeF.Realize Empty.elim ![a, c]) : False := by
  obtain ⟨_, _, hc₁⟩ := (realize_equalCodeF_iff t₁ t₂ c).mp h₁
  rw [realize_allCodeF_iff] at h₂
  exact natCast_ne_paMinus (by decide : 1 ≠ 4)
    (by simpa using (pairFormula_inj_of_paMinus hc₁ h₂).1)

theorem relCode_ne_impCode_of_paMinus {n r args a b c : M}
    (h₁ : relCodeF.Realize Empty.elim ![n, r, args, c])
    (h₂ : impCodeF.Realize Empty.elim ![a, b, c]) : False := by
  obtain ⟨_, _, _, _, hc₁⟩ := (realize_relCodeF_iff n r args c).mp h₁
  obtain ⟨_, _, hc₂⟩ := (realize_impCodeF_iff a b c).mp h₂
  exact natCast_ne_paMinus (by decide : 2 ≠ 3) (pairFormula_inj_of_paMinus hc₁ hc₂).1

theorem relCode_ne_allCode_of_paMinus {n r args a c : M}
    (h₁ : relCodeF.Realize Empty.elim ![n, r, args, c])
    (h₂ : allCodeF.Realize Empty.elim ![a, c]) : False := by
  obtain ⟨_, _, _, _, hc₁⟩ := (realize_relCodeF_iff n r args c).mp h₁
  rw [realize_allCodeF_iff] at h₂
  exact natCast_ne_paMinus (by decide : 2 ≠ 4) (pairFormula_inj_of_paMinus hc₁ h₂).1

theorem impCode_ne_allCode_of_paMinus {a b d c : M}
    (h₁ : impCodeF.Realize Empty.elim ![a, b, c])
    (h₂ : allCodeF.Realize Empty.elim ![d, c]) : False := by
  obtain ⟨_, _, hc₁⟩ := (realize_impCodeF_iff a b c).mp h₁
  rw [realize_allCodeF_iff] at h₂
  exact natCast_ne_paMinus (by decide : 3 ≠ 4) (pairFormula_inj_of_paMinus hc₁ h₂).1

theorem natCast_le_natCast_iff_paMinus (a b : ℕ) : (a : M) ≤ (b : M) ↔ a ≤ b := by
  have _ : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
  have _ : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
  rw [← evalNumeral_eq_natCast (M := M) a, ← evalNumeral_eq_natCast (M := M) b]
  simpa only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (evalNumeral_le_evalNumeral_iff (M := M) a b)

theorem natCast_lt_natCast_iff_paMinus (a b : ℕ) : (a : M) < (b : M) ↔ a < b := by
  simp only [lt_iff_le_not_ge, natCast_le_natCast_iff_paMinus]

theorem pairFormula_natCast_paMinus (a b : ℕ) :
    pairFormula.Realize Empty.elim ![(a : M), (b : M), ((Nat.pair a b : ℕ) : M)] := by
  rw [realize_pairFormula_iff_of_models_peanoTheory]
  by_cases h : a < b
  · refine Or.inl ⟨(natCast_lt_natCast_iff_paMinus a b).mpr h, ?_⟩
    rw [Nat.pair, ite_eq_left h]; push_cast; rfl
  · refine Or.inr ⟨(natCast_le_natCast_iff_paMinus b a).mpr (Nat.le_of_not_lt h), ?_⟩
    rw [Nat.pair, ite_eq_right h]; push_cast; rfl

theorem varCodeF_natCast_paMinus (v : ℕ) :
    varCodeF.Realize Empty.elim ![(v : M), ((Language.varCode v : ℕ) : M)] := by
  rw [realize_varCodeF_iff, Language.varCode_def]
  simpa only [Nat.cast_zero] using pairFormula_natCast_paMinus (M := M) 0 v

theorem equalCodeF_natCast_paMinus (a b : ℕ) :
    equalCodeF.Realize Empty.elim ![(a : M), (b : M), ((Language.equalCode a b : ℕ) : M)] := by
  rw [realize_equalCodeF_iff, Language.equalCode_def]
  refine ⟨((Nat.pair a b : ℕ) : M), pairFormula_natCast_paMinus a b, ?_⟩
  simpa only [Nat.cast_one] using pairFormula_natCast_paMinus (M := M) 1 (Nat.pair a b)

theorem impCodeF_natCast_paMinus (a b : ℕ) :
    impCodeF.Realize Empty.elim ![(a : M), (b : M), ((Language.impCode a b : ℕ) : M)] := by
  rw [realize_impCodeF_iff, Language.impCode_def]
  exact ⟨((Nat.pair a b : ℕ) : M), pairFormula_natCast_paMinus a b,
    pairFormula_natCast_paMinus 3 (Nat.pair a b)⟩

theorem allCodeF_natCast_paMinus (a : ℕ) :
    allCodeF.Realize Empty.elim ![(a : M), ((Language.allCode a : ℕ) : M)] := by
  rw [realize_allCodeF_iff, Language.allCode_def]
  exact pairFormula_natCast_paMinus 4 a

theorem funcCodeF_natCast_paMinus (n f args : ℕ) :
    funcCodeF.Realize Empty.elim
      ![(n : M), (f : M), (args : M), ((Language.funcCode n f args : ℕ) : M)] := by
  rw [realize_funcCodeF_iff, Language.funcCode_def]
  refine ⟨((Nat.pair f args : ℕ) : M), ((Nat.pair n (Nat.pair f args) : ℕ) : M),
    pairFormula_natCast_paMinus f args, pairFormula_natCast_paMinus n (Nat.pair f args), ?_⟩
  simpa only [Nat.cast_one] using
    pairFormula_natCast_paMinus (M := M) 1 (Nat.pair n (Nat.pair f args))

theorem relCodeF_natCast_paMinus (n r args : ℕ) :
    relCodeF.Realize Empty.elim
      ![(n : M), (r : M), (args : M), ((Language.relCode n r args : ℕ) : M)] := by
  rw [realize_relCodeF_iff, Language.relCode_def]
  exact ⟨((Nat.pair r args : ℕ) : M), ((Nat.pair n (Nat.pair r args) : ℕ) : M),
    pairFormula_natCast_paMinus r args, pairFormula_natCast_paMinus n (Nat.pair r args),
    pairFormula_natCast_paMinus 2 (Nat.pair n (Nat.pair r args))⟩

theorem listCodeFormula_natCast_paMinus :
    ∀ {n : ℕ} (xs : Fin n → ℕ),
      (listCodeFormula n).Realize Empty.elim
        (Fin.cons ((Encodable.encode (List.ofFn xs) : ℕ) : M) (fun i ↦ (xs i : M)))
  | 0, xs => by
    rw [listCodeFormula, BoundedFormula.realize_bdEqual, realize_zero]
    simp [Encodable.encode_list_nil]
  | n + 1, xs => by
    simp only [listCodeFormula, BoundedFormula.realize_ex]
    refine ⟨((Encodable.encode (List.ofFn fun i : Fin n ↦ xs i.succ) : ℕ) : M),
      ((Nat.pair (xs 0) (Encodable.encode (List.ofFn fun i : Fin n ↦ xs i.succ)) : ℕ) : M), ?_⟩
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_add, realize_one,
      realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr]
    have hs0 : ∀ a b : M,
        Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
          (Fin.cons ((Encodable.encode (List.ofFn xs) : ℕ) : M) (fun i ↦ (xs i : M))) a) b 0 =
          ((Encodable.encode (List.ofFn xs) : ℕ) : M) := fun _ _ ↦ by
      simp [Fin.snoc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Fin.snoc_last]
      rw [hs0, List.ofFn_succ, show Encodable.encode (xs 0 :: List.ofFn fun i ↦ xs i.succ) =
        Nat.pair (xs 0) (Encodable.encode (List.ofFn fun i ↦ xs i.succ)) + 1 from rfl]
      push_cast; rfl
    · have hp := pairFormula_natCast_paMinus (M := M) (xs 0)
        (Encodable.encode (List.ofFn fun i : Fin n ↦ xs i.succ))
      refine (congrArg (pairFormula.Realize Empty.elim) ?_).mp hp
      ext j; fin_cases j
      · dsimp [Fin.snoc]
        exact (congrArg (Fin.cons ((Encodable.encode (List.ofFn xs) : ℕ) : M)
          (fun i ↦ (xs i : M))) (Fin.ext rfl : ((Fin.castLT 1 _).castLT _ : Fin (n + 2)) = 1)).symm
      · simp [Fin.snoc_castSucc, Fin.snoc_last]
      · simp [Fin.snoc_last]
    · have ih := listCodeFormula_natCast_paMinus (fun i : Fin n ↦ xs i.succ)
      refine (congrArg ((listCodeFormula n).Realize Empty.elim) ?_).mp ih
      ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [Fin.cases_zero, Fin.snoc_castSucc, Fin.snoc_last]
      · simp only [Fin.cases_succ, Fin.cons_succ, Term.realize_var, Sum.elim_inr]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

end PaMinusCodeProps

end ArithCodeFormulas

end FirstOrder.Arithmetic

/-! ### 2. Cut Intersection, Truth-Predicate Lifting, and Tuple/Sequence Helpers -/

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

section CutAndTruthHelpers

universe u v w w'

private lemma realize_domAt {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {k : ℕ} (I : L.SyntacticInterpretation Language.arithmetic)
    (i : Fin k) (xs : Fin k → M) :
    (relabelVars (fun _ ↦ Sum.inr i) I.domFormula).Realize Empty.elim xs ↔ xs i ∈ I.domSet M := by
  rw [realize_relabelVars, SyntacticInterpretation.mem_domSet_iff]; rfl

private lemma realize_eqAt {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {k : ℕ} (I : L.SyntacticInterpretation Language.arithmetic)
    (i j : Fin k) (xs : Fin k → M) :
    (relabelVars (Fin.cases (Sum.inr i) fun _ ↦ Sum.inr j) I.eqFormula).Realize Empty.elim xs ↔
      I.eqFormula.Realize (Fin.cases (xs i) fun _ ↦ xs j) default :=
  (realize_relabelVars _ _ _ _).trans <| iff_of_eq <|
    congrArg (I.eqFormula.Realize · default) (funext fun u ↦ Fin.cases rfl (fun _ ↦ rfl) u)

private lemma realize_translate2 {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N]
    {I : L.SyntacticInterpretation Language.arithmetic}
    {π : M → N} (hI : I.Interprets M N π) (ψ : Language.arithmetic.BoundedFormula Empty 2)
    {a b : M} (ha : a ∈ I.domSet M) (hb : b ∈ I.domSet M) :
    (I.translateFormula false ψ).Realize Empty.elim ![a, b] ↔
      ψ.Realize Empty.elim ![π a, π b] := by
  rw [I.realize_translateFormula_iff hI ψ false (v := Empty.elim) (fun e ↦ e.elim)
    (xs := ![a, b]) (fun j ↦ by fin_cases j <;> assumption),
    Subsingleton.elim (π ∘ Empty.elim) Empty.elim,
    show π ∘ ![a, b] = ![π a, π b] by ext j; fin_cases j <;> rfl]

/-- Intersection of two `T`-provable definable cuts of `I` is a `T`-provable definable cut of
`I`. -/
theorem SyntacticInterpretation.IsDefinableCut.inf {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hV : ∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) {J₁ J₂ : L.BoundedFormula Empty 1}
    (h₁ : I.IsDefinableCut T J₁) (h₂ : I.IsDefinableCut T J₂) :
    I.IsDefinableCut T (J₁ ⊓ J₂) := by
  refine (I.isDefinableCut_iff_forall_model hV (J₁ ⊓ J₂)).mpr fun M _ _ _ ↦ ?_
  have p₁ := (I.isDefinableCut_iff_forall_model hV J₁).mp h₁ M
  have p₂ := (I.isDefinableCut_iff_forall_model hV J₂).mp h₂ M
  let hVM := (I.models_validityTheory_iff M).mp <|
    (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (hV σ hσ).realize_sentence M
  let _ := hVM.quotientStructure
  simp only [BoundedFormula.realize_inf]
  refine ⟨fun x y hx hy hπ ↦ and_congr (p₁.1 x y hx hy hπ) (p₂.1 x y hx hy hπ),
    fun x hx ↦ p₁.2.1 x hx.1, ?_,
    fun x y hx hy hJ hπ ↦ ⟨p₁.2.2.2.1 x y hx hy hJ.1 hπ, p₂.2.2.2.1 x y hx hy hJ.2 hπ⟩,
    fun x y z hx hy hz hJx hJy hπ ↦
      ⟨p₁.2.2.2.2.1 x y z hx hy hz hJx.1 hJy.1 hπ, p₂.2.2.2.2.1 x y z hx hy hz hJx.2 hJy.2 hπ⟩,
    fun x y z hx hy hz hJx hJy hπ ↦
      ⟨p₁.2.2.2.2.2.1 x y z hx hy hz hJx.1 hJy.1 hπ,
       p₂.2.2.2.2.2.1 x y z hx hy hz hJx.2 hJy.2 hπ⟩,
    fun x y hx hy hJx hle ↦
      ⟨p₁.2.2.2.2.2.2 x y hx hy hJx.1 hle, p₂.2.2.2.2.2.2 x y hx hy hJx.2 hle⟩⟩
  obtain ⟨x₁, hx₁, hπ₁, hJ₁⟩ := p₁.2.2.1
  obtain ⟨x₂, hx₂, hπ₂, hJ₂⟩ := p₂.2.2.1
  exact ⟨x₁, hx₁, hπ₁, hJ₁, (p₂.1 x₁ x₂ hx₁ hx₂ (hπ₁.trans hπ₂.symm)).mpr hJ₂⟩

/-- Every standard numeral has a witness inside any `T`-provable definable cut `J` of `I`. -/
theorem SyntacticInterpretation.IsDefinableCut.evalNumeral_mem {L : Language.{u, v}}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) {J : L.BoundedFormula Empty 1}
    (hJ : I.IsDefinableCut T J) (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] :
    ∀ n : ℕ, ∃ x ∈ I.domSet M,
      (hI.validIn_of_models M).proj x =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure n ∧
      J.Realize Empty.elim ![x] := by
  let hV := hI.validIn_of_models M
  let Q := I.InterpretedQuotient M hV.equivalence
  let _ : Language.arithmetic.Structure Q := hV.quotientStructure
  have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  intro n
  induction n with
  | zero =>
    exact (I.realize_atNumeral_iff hV.interprets_quotient J 0).mp (hJ.2.2.1.realize_sentence M)
  | succ n ih =>
    obtain ⟨x, hx, hπx, hJx⟩ := ih
    obtain ⟨y, hy, hπy⟩ := hV.interprets_quotient.surjOn_dom (evalNumeral Q (n + 1))
    refine ⟨y, hy, hπy, ((I.realize_cutClosedSuccSentence_iff hV.interprets_quotient J).mp
      (hJ.2.2.2.1.realize_sentence M)) x y hx hy hJx ?_⟩
    dsimp only [Q] at hπy ⊢
    rw [hπy, evalNumeral_succ, hπx]

private lemma restrictCut_evalNumeral_iff {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia robinsonQ I) {J : L.BoundedFormula Empty 1}
    (_hJ : I.IsDefinableCut T J)
    (hIJ_valid : ∀ σ ∈ (I.restrictCut J).validityTheory, T ⊨ᵇ σ)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] :
    let hV := hI.validIn_of_models M
    let hVcut : (I.restrictCut J).ValidIn M :=
      (SyntacticInterpretation.models_validityTheory_iff _ M).mp <|
        (Theory.model_iff _).mpr fun σ hσ ↦ (hIJ_valid σ hσ).realize_sentence M
    ∀ (k : ℕ) (x : M), x ∈ (I.restrictCut J).domSet M →
      (hVcut.proj x = @evalNumeral _ hVcut.quotientStructure k ↔
        hV.proj x = @evalNumeral _ hV.quotientStructure k) := by
  intro hV hVcut k
  let _ := hV.quotientStructure
  let _ := hVcut.quotientStructure
  have h1S : ∃ z1 : M, z1 ∈ (I.restrictCut J).domSet M ∧
      hVcut.proj z1 = Structure.funMap oneFunc ![] :=
    hVcut.interprets_quotient.surjOn_dom (Structure.funMap oneFunc ![])
  have hfun_iff : ∀ {n : ℕ} (f : Language.arithmetic.Functions n)
      (zs : Fin n → M) (y : M),
      (∀ i, zs i ∈ (I.restrictCut J).domSet M) → y ∈ (I.restrictCut J).domSet M →
      (Structure.funMap f (hVcut.proj ∘ zs) = hVcut.proj y ↔
        Structure.funMap f (hV.proj ∘ zs) = hV.proj y) := by
    intro n f zs y hzs hy
    have hzsI : ∀ i, zs i ∈ I.domSet M :=
      fun i ↦ ((I.mem_domSet_restrictCut_iff J M (zs i)).mp (hzs i)).1
    have hyI : y ∈ I.domSet M := ((I.mem_domSet_restrictCut_iff J M y).mp hy).1
    rw [← hVcut.interprets_quotient.funFormula_iff f zs y hzs hy,
      ← hV.interprets_quotient.funFormula_iff f zs y hzsI hyI]
    rfl
  have h_one : ∀ x ∈ (I.restrictCut J).domSet M,
      hVcut.proj x = Structure.funMap oneFunc ![] ↔ hV.proj x = Structure.funMap oneFunc ![] := by
    intro x hx
    have hc1 := hfun_iff oneFunc default x (fun i ↦ i.elim0) hx
    rw [Subsingleton.elim (hVcut.proj ∘ (default : Fin 0 → M)) ![],
      Subsingleton.elim (hV.proj ∘ (default : Fin 0 → M)) ![] ] at hc1
    rw [eq_comm (a := hVcut.proj x), eq_comm (a := hV.proj x)]
    exact hc1
  induction k with
  | zero =>
    intro x hx
    have hc0 := hfun_iff zeroFunc default x (fun i ↦ i.elim0) hx
    rw [Subsingleton.elim (hVcut.proj ∘ (default : Fin 0 → M)) ![],
      Subsingleton.elim (hV.proj ∘ (default : Fin 0 → M)) ![] ] at hc0
    rw [evalNumeral_zero, evalNumeral_zero, eq_comm (a := hVcut.proj x),
      eq_comm (a := hV.proj x)]
    exact hc0
  | succ k ih =>
    intro x hx
    obtain ⟨z1, hz1, hz1_cut⟩ := h1S
    have hz1_Q : hV.proj z1 = Structure.funMap oneFunc ![] := (h_one z1 hz1).mp hz1_cut
    have hzk : ∃ y : M, y ∈ (I.restrictCut J).domSet M ∧
        hVcut.proj y = evalNumeral _ k := hVcut.interprets_quotient.surjOn_dom (evalNumeral _ k)
    obtain ⟨y, hy, hy_cut⟩ := hzk
    have hy_Q : hV.proj y = evalNumeral _ k := (ih y hy).mp hy_cut
    have hcadd := hfun_iff addFunc ![y, z1] x (fun i ↦ by fin_cases i <;> assumption) hx
    have hp1 : hVcut.proj ∘ ![y, z1] = ![evalNumeral _ k, Structure.funMap oneFunc ![] ] := by
      ext i; fin_cases i <;> assumption
    have hp2 : hV.proj ∘ ![y, z1] = ![evalNumeral _ k, Structure.funMap oneFunc ![] ] := by
      ext i; fin_cases i <;> assumption
    rw [hp1, hp2] at hcadd
    rw [evalNumeral_succ, evalNumeral_succ, eq_comm (a := hVcut.proj x),
      eq_comm (a := hV.proj x)]
    exact hcadd

/-- A truth predicate for `Γ` over `I.restrictCut J` lifts to a truth predicate for `Γ` over `I`
by conjoining with `J`, whenever `J` is a `T`-provable definable cut of `I`. -/
theorem Theory.HasTruthPredicateFor.of_restrictCut {L : Language.{0, 0}} [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia robinsonQ I) {J : L.BoundedFormula Empty 1}
    (hJ : I.IsDefinableCut T J)
    (hIJ_valid : ∀ σ ∈ (I.restrictCut J).validityTheory, T ⊨ᵇ σ)
    {Γ : Set L.Sentence} {τ : L.BoundedFormula Empty 1}
    (hτ : T.HasTruthPredicateFor (I.restrictCut J) Γ τ) :
    T.HasTruthPredicateFor I Γ (J ⊓ τ) := by
  refine (Theory.hasTruthPredicateFor_iff_forall_model T I Γ (J ⊓ τ)).mpr fun M _ _ _ ↦ ?_
  have hτM := (Theory.hasTruthPredicateFor_iff_forall_model T (I.restrictCut J) Γ τ).mp hτ M
  have hJM := (I.isDefinableCut_iff_forall_model hI.1 J).mp hJ M
  let hV := hI.validIn_of_models M
  let _ := hV.quotientStructure
  let hVcut : (I.restrictCut J).ValidIn M :=
    (SyntacticInterpretation.models_validityTheory_iff _ M).mp <|
      (Theory.model_iff _).mpr fun σ hσ ↦ (hIJ_valid σ hσ).realize_sentence M
  let _ := hVcut.quotientStructure
  refine ⟨?_, fun σ hσ ↦ ?_⟩
  · rw [I.realize_extensionalitySentence_iff]
    intro x y hx hy heq
    have hπ : hV.proj x = hV.proj y := (hV.interprets_quotient.eqFormula_iff hx hy).mp heq
    simp only [BoundedFormula.realize_inf]
    constructor <;> rintro ⟨hJ1, hτ1⟩
    · have hJ2 := (hJM.1 x y hx hy hπ).mp hJ1
      have hxS := (I.mem_domSet_restrictCut_iff J M x).mpr ⟨hx, hJ1⟩
      have hyS := (I.mem_domSet_restrictCut_iff J M y).mpr ⟨hy, hJ2⟩
      have heqS : (I.restrictCut J).eqFormula.Realize (Fin.cases x fun _ ↦ y) default := heq
      exact ⟨hJ2, (((I.restrictCut J).realize_extensionalitySentence_iff M τ).mp
        hτM.1 x y hxS hyS heqS).mp hτ1⟩
    · have hJ2 := (hJM.1 x y hx hy hπ).mpr hJ1
      have hxS := (I.mem_domSet_restrictCut_iff J M x).mpr ⟨hx, hJ2⟩
      have hyS := (I.mem_domSet_restrictCut_iff J M y).mpr ⟨hy, hJ1⟩
      have heqS : (I.restrictCut J).eqFormula.Realize (Fin.cases x fun _ ↦ y) default := heq
      exact ⟨hJ2, (((I.restrictCut J).realize_extensionalitySentence_iff M τ).mp
        hτM.1 x y hxS hyS heqS).mpr hτ1⟩
  · rw [hτM.2 σ hσ, (I.restrictCut J).realize_atNumeral_iff hVcut.interprets_quotient τ,
      I.realize_atNumeral_iff hV.interprets_quotient (J ⊓ τ)]
    constructor
    · rintro ⟨x, hxS, hπx, hτx⟩
      obtain ⟨hxI, hJx⟩ := (I.mem_domSet_restrictCut_iff J M x).mp hxS
      exact ⟨x, hxI, (restrictCut_evalNumeral_iff hI hJ hIJ_valid M _ x hxS).mp hπx,
        by simp [hJx, hτx]⟩
    · rintro ⟨x, hxI, hπx, hJτ⟩
      simp only [BoundedFormula.realize_inf] at hJτ
      have hxS := (I.mem_domSet_restrictCut_iff J M x).mpr ⟨hxI, hJτ.1⟩
      exact ⟨x, hxS, (restrictCut_evalNumeral_iff hI hJ hIJ_valid M _ x hxS).mpr hπx, hJτ.2⟩

end CutAndTruthHelpers

section VecAndSeqHelpers

universe u v w w'

/-- Existential quantification over `n` appended bounded variables (`exsN n φ`). -/
def exsN {L : Language.{u, v}} {α : Type*} :
    ∀ {m : ℕ} (n : ℕ), L.BoundedFormula α (m + n) → L.BoundedFormula α m
  | _, 0, φ => φ
  | _, _ + 1, φ => exsN _ (∃' φ)

/-- Universal quantification over `n` appended bounded variables (`allsN n φ`). -/
def allsN {L : Language.{u, v}} {α : Type*} :
    ∀ {m : ℕ} (n : ℕ), L.BoundedFormula α (m + n) → L.BoundedFormula α m
  | _, 0, φ => φ
  | _, _ + 1, φ => allsN _ (∀' φ)

private lemma addCases_zero {α : Type*} {m : ℕ} (xs : Fin m → α) (ys : Fin 0 → α) :
    Fin.addCases (motive := fun _ ↦ α) xs ys = xs := by
  ext i
  have h1 : i = Fin.castAdd 0 ⟨i.1, i.2⟩ := Fin.ext rfl
  rw [h1, Fin.addCases_left]
  exact congrArg xs (Fin.ext rfl)

private lemma addCases_snoc {α : Type*} {m n : ℕ} (xs : Fin m → α) (ys : Fin n → α) (y : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.addCases (motive := fun _ ↦ α) xs ys) y =
      Fin.addCases (motive := fun _ ↦ α) xs (Fin.snoc (α := fun _ ↦ α) ys y) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hl : Fin.last (m + n) = Fin.natAdd m (Fin.last n) := Fin.ext (by simp)
    rw [Fin.snoc_last, hl, Fin.addCases_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    have hjlt : j.1 < m + n := j.2
    rcases Nat.lt_or_ge j.1 m with h | h
    · have h1 : j = Fin.castAdd n ⟨j.1, h⟩ := Fin.ext rfl
      have h2 : (Fin.castAdd n ⟨j.1, h⟩).castSucc = Fin.castAdd (n + 1) ⟨j.1, h⟩ := Fin.ext rfl
      rw [h1, Fin.addCases_left, h2, Fin.addCases_left]
    · have h1 : j = Fin.natAdd m (⟨j.1 - m, by omega⟩ : Fin n) := Fin.ext (by simp; omega)
      have h2 : (Fin.natAdd m (⟨j.1 - m, by omega⟩ : Fin n)).castSucc =
          Fin.natAdd m (Fin.castSucc (⟨j.1 - m, by omega⟩ : Fin n)) := Fin.ext (by simp)
      rw [h1, Fin.addCases_right, h2, Fin.addCases_right, Fin.snoc_castSucc]

private lemma snoc_cast_last {α : Type*} {n : ℕ} (ys : Fin (n + 1) → α) :
    Fin.snoc (fun i : Fin n ↦ ys i.castSucc) (ys (Fin.last n)) = ys := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact Fin.snoc_last _ _
  · exact Fin.snoc_castSucc _ _ _

theorem realize_exsN_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} (v : α → M) : ∀ {m n : ℕ} (φ : L.BoundedFormula α (m + n)) (xs : Fin m → M),
    (exsN n φ).Realize v xs ↔
      ∃ ys : Fin n → M, φ.Realize v (Fin.addCases (motive := fun _ ↦ M) xs ys)
  | m, 0, φ, xs => by
    refine ⟨fun h ↦ ⟨Fin.elim0, ?_⟩, fun ⟨ys, h⟩ ↦ ?_⟩
    · rw [addCases_zero]; exact h
    · rw [addCases_zero] at h; exact h
  | m, n + 1, φ, xs => by
    change (exsN n (∃' φ)).Realize v xs ↔ _
    rw [realize_exsN_iff v (∃' φ) xs]
    simp only [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨ys, y, hy⟩
      exact ⟨Fin.snoc ys y, (congrArg (φ.Realize v) (addCases_snoc xs ys y)).mp hy⟩
    · rintro ⟨ys, hys⟩
      refine ⟨fun i ↦ ys i.castSucc, ys (Fin.last n), ?_⟩
      refine (congrArg (φ.Realize v) ?_).mp hys
      rw [addCases_snoc, snoc_cast_last]

theorem realize_allsN_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} (v : α → M) : ∀ {m n : ℕ} (φ : L.BoundedFormula α (m + n)) (xs : Fin m → M),
    (allsN n φ).Realize v xs ↔
      ∀ ys : Fin n → M, φ.Realize v (Fin.addCases (motive := fun _ ↦ M) xs ys)
  | m, 0, φ, xs => by
    refine ⟨fun h ys ↦ ?_, fun h ↦ ?_⟩
    · rw [addCases_zero]; exact h
    · have := h Fin.elim0; rw [addCases_zero] at this; exact this
  | m, n + 1, φ, xs => by
    change (allsN n (∀' φ)).Realize v xs ↔ _
    rw [realize_allsN_iff v (∀' φ) xs]
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h ys
      have h' := h (fun i ↦ ys i.castSucc) (ys (Fin.last n))
      rw [addCases_snoc, snoc_cast_last] at h'
      exact h'
    · intro h ys y
      rw [addCases_snoc]
      exact h (Fin.snoc ys y)

/-- Finite conjunction over `Fin n → L.BoundedFormula α m`. -/
def conjFin {L : Language.{u, v}} {α : Type*} {m : ℕ} :
    ∀ (n : ℕ), (Fin n → L.BoundedFormula α m) → L.BoundedFormula α m
  | 0, _ => ⊤
  | _ + 1, f => f 0 ⊓ conjFin _ (fun i ↦ f i.succ)

theorem realize_conjFin_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} {m : ℕ} (v : α → M) (xs : Fin m → M) :
    ∀ {n : ℕ} (f : Fin n → L.BoundedFormula α m),
      (conjFin n f).Realize v xs ↔ ∀ i : Fin n, (f i).Realize v xs
  | 0, _ => by simp [conjFin]
  | _ + 1, f => by
    simp only [conjFin, BoundedFormula.realize_inf, realize_conjFin_iff]
    exact ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i, fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩

/-- Finite disjunction over `Fin n → L.BoundedFormula α m`. -/
def disjFin {L : Language.{u, v}} {α : Type*} {m : ℕ} :
    ∀ (n : ℕ), (Fin n → L.BoundedFormula α m) → L.BoundedFormula α m
  | 0, _ => ⊥
  | _ + 1, f => f 0 ⊔ disjFin _ (fun i ↦ f i.succ)

theorem realize_disjFin_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} {m : ℕ} (v : α → M) (xs : Fin m → M) :
    ∀ {n : ℕ} (f : Fin n → L.BoundedFormula α m),
      (disjFin n f).Realize v xs ↔ ∃ i : Fin n, (f i).Realize v xs
  | 0, _ => by simp [disjFin]
  | _ + 1, f => by
    simp only [disjFin, BoundedFormula.realize_sup, realize_disjFin_iff]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) fun ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩,
      fun ⟨i, hi⟩ ↦ Fin.cases Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi⟩

/-- Simultaneous substitution of `1` term into a `1`-ary formula. -/
def subst1 {L : Language.{u, v}} {k : ℕ} (φ : L.BoundedFormula Empty 1)
    (t₀ : L.Term (Empty ⊕ Fin k)) : L.BoundedFormula Empty k :=
  φ.substBound ![t₀]

theorem realize_subst1_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 1) (t₀ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (subst1 φ t₀).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

/-- Simultaneous substitution of `2` terms into a `2`-ary formula. -/
def subst2 {L : Language.{u, v}} {k : ℕ} (φ : L.BoundedFormula Empty 2)
    (t₀ t₁ : L.Term (Empty ⊕ Fin k)) : L.BoundedFormula Empty k :=
  φ.substBound ![t₀, t₁]

theorem realize_subst2_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 2) (t₀ t₁ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (subst2 φ t₀ t₁).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

/-- Simultaneous substitution of `3` terms into a `3`-ary formula. -/
def subst3 {L : Language.{u, v}} {k : ℕ} (φ : L.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : L.Term (Empty ⊕ Fin k)) : L.BoundedFormula Empty k :=
  φ.substBound ![t₀, t₁, t₂]

theorem realize_subst3_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 3) (t₀ t₁ t₂ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (subst3 φ t₀ t₁ t₂).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

/-- Simultaneous substitution of `4` terms into a `4`-ary formula. -/
def subst4 {L : Language.{u, v}} {k : ℕ} (φ : L.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : L.Term (Empty ⊕ Fin k)) : L.BoundedFormula Empty k :=
  φ.substBound ![t₀, t₁, t₂, t₃]

theorem realize_subst4_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 4) (t₀ t₁ t₂ t₃ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (subst4 φ t₀ t₁ t₂ t₃).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs),
        t₃.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

/-- Formula asserting `I.domFormula` holds at bounded variable `&i`. -/
def domTerm {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    {k : ℕ} (i : Fin k) : L.BoundedFormula Empty k :=
  relabelVars (fun _ ↦ Sum.inr i) I.domFormula

theorem realize_domTerm_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (I : L.SyntacticInterpretation Language.arithmetic) (i : Fin k) (xs : Fin k → M) :
    (domTerm I i).Realize Empty.elim xs ↔ xs i ∈ I.domSet M :=
  realize_domAt I i xs

/-- Formula asserting `I.eqFormula` holds between bounded variables `&i` and `&j`. -/
def eqTerms {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    {k : ℕ} (i j : Fin k) : L.BoundedFormula Empty k :=
  relabelVars (Fin.cases (Sum.inr i) fun _ ↦ Sum.inr j) I.eqFormula

theorem realize_eqTerms_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N]
    {I : L.SyntacticInterpretation Language.arithmetic} {π : M → N} (hI : I.Interprets M N π)
    {k : ℕ} (i j : Fin k) {xs : Fin k → M} (hi : xs i ∈ I.domSet M) (hj : xs j ∈ I.domSet M) :
    (eqTerms I i j).Realize Empty.elim xs ↔ π (xs i) = π (xs j) := by
  rw [eqTerms, realize_eqAt, hI.eqFormula_iff hi hj]

/-- Translation of a unary arithmetic formula applied to bounded variable `&i`. -/
def transArith1 {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (ψ : Language.arithmetic.BoundedFormula Empty 1) {k : ℕ} (i : Fin k) :
    L.BoundedFormula Empty k :=
  subst1 (I.translateFormula false ψ) &i

theorem realize_transArith1_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N]
    {I : L.SyntacticInterpretation Language.arithmetic} {π : M → N} (hI : I.Interprets M N π)
    (ψ : Language.arithmetic.BoundedFormula Empty 1) {k : ℕ} (i : Fin k) {xs : Fin k → M}
    (hi : xs i ∈ I.domSet M) :
    (transArith1 I ψ i).Realize Empty.elim xs ↔ ψ.Realize Empty.elim ![π (xs i)] := by
  rw [transArith1, realize_subst1_iff]
  simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr]
  rw [I.realize_translateFormula_iff hI ψ false (v := Empty.elim) (fun e ↦ e.elim)
      (xs := ![xs i]) (fun u ↦ by fin_cases u; exact hi),
    Subsingleton.elim (π ∘ Empty.elim) Empty.elim]
  exact iff_of_eq (congrArg (ψ.Realize Empty.elim) (by ext u; fin_cases u; rfl))

/-- Translation of a binary arithmetic formula applied to bounded variables `(&i, &j)`. -/
def transArith2 {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (ψ : Language.arithmetic.BoundedFormula Empty 2) {k : ℕ} (i j : Fin k) :
    L.BoundedFormula Empty k :=
  subst2 (I.translateFormula false ψ) &i &j

theorem realize_transArith2_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N]
    {I : L.SyntacticInterpretation Language.arithmetic} {π : M → N} (hI : I.Interprets M N π)
    (ψ : Language.arithmetic.BoundedFormula Empty 2) {k : ℕ} (i j : Fin k) {xs : Fin k → M}
    (hi : xs i ∈ I.domSet M) (hj : xs j ∈ I.domSet M) :
    (transArith2 I ψ i j).Realize Empty.elim xs ↔ ψ.Realize Empty.elim ![π (xs i), π (xs j)] := by
  rw [transArith2, realize_subst2_iff]
  simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr]
  exact realize_translate2 hI ψ hi hj

/-- Translation of a ternary arithmetic formula applied to bounded variables `(&i, &j, &l)`. -/
def transArith3 {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (ψ : Language.arithmetic.BoundedFormula Empty 3) {k : ℕ} (i j l : Fin k) :
    L.BoundedFormula Empty k :=
  subst3 (I.translateFormula false ψ) &i &j &l

theorem realize_transArith3_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N]
    {I : L.SyntacticInterpretation Language.arithmetic} {π : M → N} (hI : I.Interprets M N π)
    (ψ : Language.arithmetic.BoundedFormula Empty 3) {k : ℕ} (i j l : Fin k) {xs : Fin k → M}
    (hi : xs i ∈ I.domSet M) (hj : xs j ∈ I.domSet M) (hl : xs l ∈ I.domSet M) :
    (transArith3 I ψ i j l).Realize Empty.elim xs ↔
      ψ.Realize Empty.elim ![π (xs i), π (xs j), π (xs l)] := by
  rw [transArith3, realize_subst3_iff]
  simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr]
  rw [I.realize_translateFormula_iff hI ψ false (v := Empty.elim) (fun e ↦ e.elim)
      (xs := ![xs i, xs j, xs l]) (fun u ↦ by fin_cases u <;> assumption),
    Subsingleton.elim (π ∘ Empty.elim) Empty.elim]
  exact iff_of_eq (congrArg (ψ.Realize Empty.elim) (by ext u; fin_cases u <;> rfl))

/-- Translation of a quaternary arithmetic formula applied to bounded variables
`(&i, &j, &l, &m)`. -/
def transArith4 {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (ψ : Language.arithmetic.BoundedFormula Empty 4) {k : ℕ} (i j l m : Fin k) :
    L.BoundedFormula Empty k :=
  subst4 (I.translateFormula false ψ) &i &j &l &m

theorem realize_transArith4_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N]
    {I : L.SyntacticInterpretation Language.arithmetic} {π : M → N} (hI : I.Interprets M N π)
    (ψ : Language.arithmetic.BoundedFormula Empty 4) {k : ℕ} (i j l m : Fin k)
    {xs : Fin k → M} (hi : xs i ∈ I.domSet M) (hj : xs j ∈ I.domSet M)
    (hl : xs l ∈ I.domSet M) (hm : xs m ∈ I.domSet M) :
    (transArith4 I ψ i j l m).Realize Empty.elim xs ↔
      ψ.Realize Empty.elim ![π (xs i), π (xs j), π (xs l), π (xs m)] := by
  rw [transArith4, realize_subst4_iff]
  simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr]
  rw [I.realize_translateFormula_iff hI ψ false (v := Empty.elim) (fun e ↦ e.elim)
      (xs := ![xs i, xs j, xs l, xs m]) (fun u ↦ by fin_cases u <;> assumption),
    Subsingleton.elim (π ∘ Empty.elim) Empty.elim]
  exact iff_of_eq (congrArg (ψ.Realize Empty.elim) (by ext u; fin_cases u <;> rfl))

/-- Formula asserting `x` appears at standard numeral index `j` of sequence `w` (`![x, w]`). -/
def seqEntryAt {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (j : ℕ) : L.BoundedFormula Empty 2 :=
  ∃' (subst1 (I.numeralFormula j) &2 ⊓ subst3 (extSeqFormula I β) &0 &2 &1)

theorem realize_seqEntryAt_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (j : ℕ) (x w : M) :
    (seqEntryAt I β j).Realize Empty.elim ![x, w] ↔
      ∃ jm ∈ I.domSet M, π jm = evalNumeral N j ∧
        (extSeqFormula I β).Realize Empty.elim ![x, jm, w] := by
  simp only [seqEntryAt, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1_iff,
    realize_subst3_iff, I.realize_numeralFormula_iff hI j, Function.comp_apply, Term.realize_var,
    Sum.elim_inr]
  refine exists_congr fun jm ↦ ?_
  have h0 : Fin.snoc (α := fun _ ↦ M) ![x, w] jm 0 = x := by simp [Fin.snoc]
  have h1 : Fin.snoc (α := fun _ ↦ M) ![x, w] jm 1 = w := by simp [Fin.snoc]
  have h2 : Fin.snoc (α := fun _ ↦ M) ![x, w] jm 2 = jm := by simp [Fin.snoc]
  rw [h0, h1, h2, and_assoc]

theorem realize_seqEntryAt_of_jm {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {j : ℕ} {jm : M} (hjm : jm ∈ I.domSet M)
    (hπ : π jm = evalNumeral N j) (x w : M) :
    (seqEntryAt I β j).Realize Empty.elim ![x, w] ↔
      (extSeqFormula I β).Realize Empty.elim ![x, jm, w] := by
  rw [realize_seqEntryAt_iff hI j x w]
  exact ⟨fun ⟨jm', hjm', hπ', hβ⟩ ↦
      (realize_extSeqFormula_congr hI hjm' hjm (hπ'.trans hπ.symm)).mp hβ,
    fun hβ ↦ ⟨jm, hjm, hπ, hβ⟩⟩

/-- Formula asserting `env'` extends `env` at index `k` by `x` (`![k, env, x, env']`). -/
def isEnvExtendF {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 4 :=
  relabelVars (fun _ ↦ Sum.inr (0 : Fin 4)) I.domFormula ⊓
  ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (4 : Fin 6)) I.domFormula ⊓
      (I.translateFormula false (Term.le (L := Language.arithmetic) (&0) (&1))).substBound
        ![&4, &0]) ⟹
    ((extSeqFormula I β).substBound ![&5, &4, &3] ⇔
      (((I.translateFormula false (Term.lt (L := Language.arithmetic) (&0) (&1))).substBound
          ![&4, &0] ⊓ (extSeqFormula I β).substBound ![&5, &4, &1]) ⊔
        (relabelVars (Fin.cases (Sum.inr (4 : Fin 6)) fun _ ↦ Sum.inr 0) I.eqFormula ⊓
          (&5 =' &2)))))

theorem realize_isEnvExtendF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (k env x env' : M) :
    (isEnvExtendF I β).Realize Empty.elim ![k, env, x, env'] ↔
      k ∈ I.domSet M ∧
      ∀ i y : M, i ∈ I.domSet M →
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π i, π k] →
        ((extSeqFormula I β).Realize Empty.elim ![y, i, env'] ↔
          ((Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π i, π k] ∧
              ¬ Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π k, π i]) ∧
            (extSeqFormula I β).Realize Empty.elim ![y, i, env]) ∨
          (π i = π k ∧ y = x)) := by
  let _ := FirstOrder.Arithmetic.leOfStructure N
  rw [isEnvExtendF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_domAt, realize_eqAt]
  refine and_congr_right fun hk ↦ forall₂_congr fun i y ↦ ?_
  change k ∈ I.domSet M at hk
  set xs : Fin 6 → M :=
    Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) ![k, env, x, env'] i) y
  have hsub : ∀ (φ : L.BoundedFormula Empty 2) (a b : Fin 6),
      (φ.substBound ![&a, &b]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![xs a, xs b] := by
    intro φ a b; rw [realize_substBound]
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_); ext j; fin_cases j <;> rfl
  have hs0 : xs 0 = k := rfl
  have hs2 : xs 2 = x := rfl
  have hs4 : xs 4 = i := rfl
  have hs5 : xs 5 = y := rfl
  have hβ1 : ((extSeqFormula I β).substBound ![&5, &4, &3]).Realize Empty.elim xs ↔
      (extSeqFormula I β).Realize Empty.elim ![y, i, env'] := by
    rw [realize_substBound]
    refine iff_of_eq (congrArg ((extSeqFormula I β).Realize Empty.elim) ?_)
    ext j; fin_cases j <;> rfl
  have hβ2 : ((extSeqFormula I β).substBound ![&5, &4, &1]).Realize Empty.elim xs ↔
      (extSeqFormula I β).Realize Empty.elim ![y, i, env] := by
    rw [realize_substBound]
    refine iff_of_eq (congrArg ((extSeqFormula I β).Realize Empty.elim) ?_)
    ext j; fin_cases j <;> rfl
  have hx52 : Term.realize (Sum.elim Empty.elim xs) (&5 : L.Term (Empty ⊕ Fin 6)) =
      Term.realize (Sum.elim Empty.elim xs) (&2 : L.Term (Empty ⊕ Fin 6)) ↔ y = x := by
    simp [hs5, hs2]
  have hle_eval : ∀ a b : N,
      (Term.le (L := Language.arithmetic) (&0) (&1)).Realize Empty.elim ![a, b] ↔
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b] := by
    intro a b; simp only [Term.realize_le, leOfStructure_le_iff]; rfl
  have hlt_eval : ∀ a b : N,
      (Term.lt (L := Language.arithmetic) (&0) (&1)).Realize Empty.elim ![a, b] ↔
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b] ∧
          ¬ Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![b, a] := by
    intro a b
    simp only [Term.lt, BoundedFormula.realize_inf, BoundedFormula.realize_not, Term.realize_le,
      leOfStructure_le_iff, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  change (xs 4 ∈ I.domSet M ∧
      ((I.translateFormula false (Term.le (L := Language.arithmetic) (&0) (&1))).substBound
        ![&4, &0]).Realize Empty.elim xs) →
    (((extSeqFormula I β).substBound ![&5, &4, &3]).Realize Empty.elim xs ↔
      (((I.translateFormula false (Term.lt (L := Language.arithmetic) (&0) (&1))).substBound
          ![&4, &0]).Realize Empty.elim xs ∧
        ((extSeqFormula I β).substBound ![&5, &4, &1]).Realize Empty.elim xs) ∨
      (I.eqFormula.Realize (Fin.cases (xs 4) fun _ ↦ xs 0) default ∧
        Term.realize (Sum.elim Empty.elim xs) (&5 : L.Term (Empty ⊕ Fin 6)) =
          Term.realize (Sum.elim Empty.elim xs) (&2 : L.Term (Empty ⊕ Fin 6)))) ↔ _
  rw [hβ1, hβ2, hx52, hs4, hs0]
  constructor
  · intro h hi hle
    have hle' : (I.translateFormula false (Term.le (L := Language.arithmetic) (&0) (&1))).Realize
        Empty.elim ![i, k] :=
      (realize_translate2 hI _ hi hk).mpr ((hle_eval (π i) (π k)).mpr hle)
    have htr := h ⟨hi, (hsub _ 4 0).mpr (by rw [hs4, hs0]; exact hle')⟩
    rw [hsub _ 4 0, hs4, hs0, realize_translate2 hI _ hi hk, hlt_eval,
      hI.eqFormula_iff hi hk] at htr
    exact htr
  · rintro h ⟨hi, hle⟩
    rw [hsub _ 4 0, hs4, hs0, realize_translate2 hI _ hi hk, hle_eval] at hle
    have htr := h hi hle
    rw [hsub _ 4 0, hs4, hs0, realize_translate2 hI _ hi hk, hlt_eval,
      hI.eqFormula_iff hi hk]
    exact htr

theorem exists_isEnvExtendF {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia robinsonQ I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    {k : M} (hk : k ∈ I.domSet M) (env x : M) :
    ∃ env' : M, (isEnvExtendF I β).Realize Empty.elim ![k, env, x, env'] := by
  let hV := hI.validIn_of_models M
  let _ := hV.quotientStructure
  have hSeq' : T.IsSequentialVia I β := ⟨hI, hSeq⟩
  have hext := (realize_pudlakSeqExtensionSentence_iff hV.interprets_quotient).mp
    (hSeq'.extSeq.2.realize_sentence M)
  obtain ⟨env', henv'⟩ := hext env x k
  exact ⟨env', (realize_isEnvExtendF_iff hV.interprets_quotient k env x env').mpr
    ⟨hk, fun i y hi hle ↦ henv' i y hk hi hle⟩⟩

/-- Formula asserting `w` codes the ordered pair `(x₀, x₁)` with unique slots `0, 1`
(`![x₀, x₁, w]`). -/
def isTuple2F {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 3 :=
  let entry (j : ℕ) (v : Fin 3) : L.BoundedFormula Empty 3 :=
    subst2 (seqEntryAt I β j) &v &2
  let uniq (j : ℕ) : L.BoundedFormula Empty 3 :=
    ∀' ∀' ((subst2 (seqEntryAt I β j) &3 &2 ⊓ subst2 (seqEntryAt I β j) &4 &2) ⟹ (&3 =' &4))
  entry 0 0 ⊓ entry 1 1 ⊓ uniq 0 ⊓ uniq 1

theorem realize_isTuple2F_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (_hI : I.Interprets M N π) (x₀ x₁ w : M) :
    (isTuple2F I β).Realize Empty.elim ![x₀, x₁, w] ↔
      (∀ y : M, (seqEntryAt I β 0).Realize Empty.elim ![y, w] ↔ y = x₀) ∧
      (∀ y : M, (seqEntryAt I β 1).Realize Empty.elim ![y, w] ↔ y = x₁) := by
  set xs : Fin 3 → M := ![x₀, x₁, w]
  have hentry : ∀ (j : ℕ) (v : Fin 3),
      (subst2 (seqEntryAt I β j) &v &2).Realize Empty.elim xs ↔
        (seqEntryAt I β j).Realize Empty.elim ![xs v, w] := fun j v ↦ by
    rw [realize_subst2_iff]; rfl
  have huniq : ∀ (j : ℕ),
      (∀' ∀' ((subst2 (seqEntryAt I β j) &3 &2 ⊓ subst2 (seqEntryAt I β j) &4 &2) ⟹
        (&3 =' &4))).Realize Empty.elim xs ↔
      ∀ a b : M, (seqEntryAt I β j).Realize Empty.elim ![a, w] →
        (seqEntryAt I β j).Realize Empty.elim ![b, w] → a = b := fun j ↦ by
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_subst2_iff, Function.comp_apply, Term.realize_var,
      Sum.elim_inr]
    refine forall₂_congr fun a b ↦ ?_
    have h2 : Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b 2 = w := by
      simp [Fin.snoc, xs]; rfl
    have h3 : Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b 3 = a := by
      simp [Fin.snoc]
    have h4 : Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b 4 = b := by
      simp [Fin.snoc]
    rw [h2, h3, h4]; exact and_imp
  rw [isTuple2F]
  simp only [BoundedFormula.realize_inf, hentry, huniq, and_assoc]
  have hx0 : xs 0 = x₀ := rfl
  have hx1 : xs 1 = x₁ := rfl
  rw [hx0, hx1]
  constructor
  · rintro ⟨h0, h1, u0, u1⟩
    exact ⟨fun y ↦ ⟨fun hy ↦ u0 y x₀ hy h0, fun hy ↦ hy ▸ h0⟩,
      fun y ↦ ⟨fun hy ↦ u1 y x₁ hy h1, fun hy ↦ hy ▸ h1⟩⟩
  · rintro ⟨h0, h1⟩
    exact ⟨(h0 x₀).mpr rfl, (h1 x₁).mpr rfl,
      fun a b ha hb ↦ ((h0 a).mp ha).trans ((h0 b).mp hb).symm,
      fun a b ha hb ↦ ((h1 a).mp ha).trans ((h1 b).mp hb).symm⟩

theorem exists_isTuple2F {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia I β) {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    (x₀ x₁ : M) :
    ∃ w : M, (isTuple2F I β).Realize Empty.elim ![x₀, x₁, w] := by
  let hV := hSeq.interpretsVia_robinsonQ.validIn_of_models M
  let _ := hV.quotientStructure
  obtain ⟨w, hw⟩ := exists_seqCode_of_tuple hSeq ![x₀, x₁]
  refine ⟨w, (realize_isTuple2F_iff hV.interprets_quotient x₀ x₁ w).mpr ?_⟩
  have hslot : ∀ (idx : Fin 2) (val : M),
      (![x₀, x₁] idx = val) →
      ∀ y : M, (seqEntryAt I β idx.1).Realize Empty.elim ![y, w] ↔ y = val := by
    intro idx val rfl y
    rw [realize_seqEntryAt_iff hV.interprets_quotient]
    refine ⟨fun ⟨jm, hjm, hπ, hβ⟩ ↦ (hw idx jm hjm hπ y).mp hβ, fun hy ↦ ?_⟩
    obtain ⟨jm, hjm, hπ⟩ := hV.interprets_quotient.surjOn_dom (evalNumeral _ idx.1)
    exact ⟨jm, hjm, hπ, (hw idx jm hjm hπ y).mpr hy⟩
  exact ⟨hslot 0 x₀ rfl, hslot 1 x₁ rfl⟩

/-- Formula asserting `w` codes the 4-tuple `(x₀, x₁, x₂, x₃)` with unique slots `0..3`
(`![x₀, x₁, x₂, x₃, w]`). -/
def isTuple4F {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 5 :=
  let entry (j : ℕ) (v : Fin 5) : L.BoundedFormula Empty 5 :=
    subst2 (seqEntryAt I β j) &v &4
  let uniq (j : ℕ) : L.BoundedFormula Empty 5 :=
    ∀' ∀' ((subst2 (seqEntryAt I β j) &5 &4 ⊓ subst2 (seqEntryAt I β j) &6 &4) ⟹ (&5 =' &6))
  entry 0 0 ⊓ entry 1 1 ⊓ entry 2 2 ⊓ entry 3 3 ⊓ uniq 0 ⊓ uniq 1 ⊓ uniq 2 ⊓ uniq 3

theorem realize_isTuple4F_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (_hI : I.Interprets M N π) (x₀ x₁ x₂ x₃ w : M) :
    (isTuple4F I β).Realize Empty.elim ![x₀, x₁, x₂, x₃, w] ↔
      (∀ y : M, (seqEntryAt I β 0).Realize Empty.elim ![y, w] ↔ y = x₀) ∧
      (∀ y : M, (seqEntryAt I β 1).Realize Empty.elim ![y, w] ↔ y = x₁) ∧
      (∀ y : M, (seqEntryAt I β 2).Realize Empty.elim ![y, w] ↔ y = x₂) ∧
      (∀ y : M, (seqEntryAt I β 3).Realize Empty.elim ![y, w] ↔ y = x₃) := by
  set xs : Fin 5 → M := ![x₀, x₁, x₂, x₃, w]
  have hentry : ∀ (j : ℕ) (v : Fin 5),
      (subst2 (seqEntryAt I β j) &v &4).Realize Empty.elim xs ↔
        (seqEntryAt I β j).Realize Empty.elim ![xs v, w] := fun j v ↦ by
    rw [realize_subst2_iff]; rfl
  have huniq : ∀ (j : ℕ),
      (∀' ∀' ((subst2 (seqEntryAt I β j) &5 &4 ⊓ subst2 (seqEntryAt I β j) &6 &4) ⟹
        (&5 =' &6))).Realize Empty.elim xs ↔
      ∀ a b : M, (seqEntryAt I β j).Realize Empty.elim ![a, w] →
        (seqEntryAt I β j).Realize Empty.elim ![b, w] → a = b := fun j ↦ by
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_subst2_iff, Function.comp_apply, Term.realize_var,
      Sum.elim_inr]
    refine forall₂_congr fun a b ↦ ?_
    have h4 : Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b 4 = w := by
      simp [Fin.snoc, xs]; rfl
    have h5 : Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b 5 = a := by
      simp [Fin.snoc]
    have h6 : Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b 6 = b := by
      simp [Fin.snoc]
    rw [h4, h5, h6]; exact and_imp
  rw [isTuple4F]
  simp only [BoundedFormula.realize_inf, hentry, huniq, and_assoc]
  have hx0 : xs 0 = x₀ := rfl
  have hx1 : xs 1 = x₁ := rfl
  have hx2 : xs 2 = x₂ := rfl
  have hx3 : xs 3 = x₃ := rfl
  rw [hx0, hx1, hx2, hx3]
  constructor
  · rintro ⟨h0, h1, h2, h3, u0, u1, u2, u3⟩
    exact ⟨fun y ↦ ⟨fun hy ↦ u0 y x₀ hy h0, fun hy ↦ hy ▸ h0⟩,
      fun y ↦ ⟨fun hy ↦ u1 y x₁ hy h1, fun hy ↦ hy ▸ h1⟩,
      fun y ↦ ⟨fun hy ↦ u2 y x₂ hy h2, fun hy ↦ hy ▸ h2⟩,
      fun y ↦ ⟨fun hy ↦ u3 y x₃ hy h3, fun hy ↦ hy ▸ h3⟩⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨(h0 x₀).mpr rfl, (h1 x₁).mpr rfl, (h2 x₂).mpr rfl, (h3 x₃).mpr rfl,
      fun a b ha hb ↦ ((h0 a).mp ha).trans ((h0 b).mp hb).symm,
      fun a b ha hb ↦ ((h1 a).mp ha).trans ((h1 b).mp hb).symm,
      fun a b ha hb ↦ ((h2 a).mp ha).trans ((h2 b).mp hb).symm,
      fun a b ha hb ↦ ((h3 a).mp ha).trans ((h3 b).mp hb).symm⟩

theorem exists_isTuple4F {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia I β) {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    (x₀ x₁ x₂ x₃ : M) :
    ∃ w : M, (isTuple4F I β).Realize Empty.elim ![x₀, x₁, x₂, x₃, w] := by
  let hV := hSeq.interpretsVia_robinsonQ.validIn_of_models M
  let _ := hV.quotientStructure
  obtain ⟨w, hw⟩ := exists_seqCode_of_tuple hSeq ![x₀, x₁, x₂, x₃]
  refine ⟨w, (realize_isTuple4F_iff hV.interprets_quotient x₀ x₁ x₂ x₃ w).mpr ?_⟩
  have hslot : ∀ (idx : Fin 4) (val : M),
      (![x₀, x₁, x₂, x₃] idx = val) →
      ∀ y : M, (seqEntryAt I β idx.1).Realize Empty.elim ![y, w] ↔ y = val := by
    intro idx val rfl y
    rw [realize_seqEntryAt_iff hV.interprets_quotient]
    refine ⟨fun ⟨jm, hjm, hπ, hβ⟩ ↦ (hw idx jm hjm hπ y).mp hβ, fun hy ↦ ?_⟩
    obtain ⟨jm, hjm, hπ⟩ := hV.interprets_quotient.surjOn_dom (evalNumeral _ idx.1)
    exact ⟨jm, hjm, hπ, (hw idx jm hjm hπ y).mpr hy⟩
  exact ⟨hslot 0 x₀ rfl, hslot 1 x₁ rfl, hslot 2 x₂ rfl, hslot 3 x₃ rfl⟩

end VecAndSeqHelpers

end FirstOrder.Language
