module

public import PaperLib.ModelTheory.SequentialTheory.KripkePlatekCoding
public import PaperLib.ModelTheory.SequentialTheory.HierarchyCoding

import TauCeti.ModelTheory.Semantics

/-!
# Internal Set Satisfaction for $\Delta_0^{\mathrm{Levy}}$-Formulas in $\mathsf{KP}$

This module constructs internal set satisfaction (`satSetFormula`) and absolute
$\Delta_0^{\mathrm{Levy}}$-satisfaction (`satSetAtTransFormula`) inside models of
`FirstOrder.SetTheory.kripkePlatekTheory`, building on the bounded tuple coding and syntax-code
predicates of `PaperLib.ModelTheory.SequentialTheory.KripkePlatekCoding`:

- **Satisfaction table clauses**: `satEqClause`, `satMemClause`, `satImpClause`, `satBdAllClause`,
  and `isSatTableFormula` (all `IsLevyDelta0`).
- **Internal set satisfaction (`satSetFormula`, `satSetAtTransFormula`)**: uniform satisfaction
  for `IsLevyDelta0`-formulas over transitive sets (`realize_satSetFormula_iff`) and absolute
  satisfaction (`realize_satSetAtTransFormula_iff`) via `exists_isTransitive_superset_tuple`.

Uniform $\Sigma_n^{\mathrm{Levy}}$ partial satisfaction and truth predicates (`levySatSigmaFormula`,
`levyTrueFormula`) are constructed on top of this module in
`PaperLib.ModelTheory.SequentialTheory.KripkePlatekTruth`.

## Main declarations

- `FirstOrder.SetTheory.satEqClause`, `FirstOrder.SetTheory.satMemClause`,
  `FirstOrder.SetTheory.satImpClause`, `FirstOrder.SetTheory.satBdAllClause`,
  `FirstOrder.SetTheory.isSatTableFormula`: $\Delta_0^{\mathrm{Levy}}$ satisfaction-table clauses.
- `FirstOrder.SetTheory.satSetFormula`, `FirstOrder.SetTheory.realize_satSetFormula_iff`:
  definable $\Delta_0^{\mathrm{Levy}}$-satisfaction over transitive sets.
- `FirstOrder.SetTheory.satSetAtTransFormula`,
  `FirstOrder.SetTheory.realize_satSetAtTransFormula_iff`:
  absolute $\Delta_0^{\mathrm{Levy}}$-satisfaction in $\mathsf{KP}$.
-/

@[expose] public section

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula

section SatHelpers

private abbrev memM {M : Type*} [Language.setTheory.Structure M] (x y : M) : Prop :=
  Structure.RelMap Language.setTheory.memSymb ![x, y]

private lemma fin_snoc_eq_ite {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) xs a i = if h : i.1 < n then xs ⟨i.1, h⟩ else a :=
  Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc, j.isLt]) i

private lemma vec_mk_zero {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (h : 0 < n + 1) :
    Matrix.vecCons a v ⟨0, h⟩ = a := rfl

private lemma vec_mk_succ {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) {i : ℕ}
    (h : i + 1 < n + 1) : Matrix.vecCons a v ⟨i + 1, h⟩ = v ⟨i, Nat.lt_of_succ_lt_succ h⟩ := rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_quad {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst1 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 1) (t : Language.setTheory.Term (Empty ⊕ Fin k))
    (xs : Fin k → M) : (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 2)
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst4 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst5 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 5)
    (t₀ t₁ t₂ t₃ t₄ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs),
        t₄.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma setTheory_term_eq_var {k : ℕ} (t : Language.setTheory.Term (Empty ⊕ Fin k)) :
    ∃ i : Fin k, t = &i := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · exact ⟨i, rfl⟩
  | func f _ => exact f.elim

private abbrev snocM {M : Type*} {n : ℕ} (xs : Fin n → M) (x : M) : Fin (n + 1) → M :=
  Fin.snoc (α := fun _ ↦ M) xs x

end SatHelpers

/-! ### 3. Internal Set Satisfaction in $\mathsf{KP}$ -/

section InternalSetSatisfaction

private lemma snoc4_vec4 {α : Type*} (m A cb T c' k' e' b' : α) :
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![m, A, cb, T] c') k') e') b' =
      ![m, A, cb, T, c', k', e', b'] := by
  ext i; fin_cases i <;> rfl

private lemma isLevyDelta0_iff {k : ℕ} {φ ψ : Language.setTheory.BoundedFormula Empty k}
    (hφ : φ.IsLevyDelta0) (hψ : ψ.IsLevyDelta0) : (φ ⇔ ψ).IsLevyDelta0 :=
  (hφ.imp hψ).inf (hψ.imp hφ)

/-- Equality clause of `isSatTableFormula`. -/
def satEqClause : Language.setTheory.BoundedFormula Empty 8 :=
  bdExMem (&4) (bdExMem (&4) (isEqCodeFormula.substBound ![&1, &4, &8, &9] ⊓
    ((isNatConst 1).substBound ![&7] ⇔ bdExMem (&0)
      (hasPairFormula.substBound ![&6, &8, &10] ⊓ hasPairFormula.substBound ![&6, &9, &10]))))

theorem isLevyDelta0_satEqClause : satEqClause.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _ ((isLevyDelta0_substBound isLevyDelta0_isEqCodeFormula _).inf
    (isLevyDelta0_iff (isLevyDelta0_substBound (isLevyDelta0_isNatConst 1) _)
      (.bdExMem _ ((isLevyDelta0_substBound isLevyDelta0_hasPairFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_hasPairFormula _))))))

private lemma realize_satEqClause_iff {M : Type*} [Language.setTheory.Structure M]
    (m A cb T c' k' e' b' : M) : satEqClause.Realize Empty.elim ![m, A, cb, T, c', k', e', b'] ↔
      ∃ i j : M, memM i c' ∧ memM j c' ∧ isEqCodeFormula.Realize Empty.elim ![A, c', i, j] ∧
        ((isNatConst 1).Realize Empty.elim ![b'] ↔ ∃ v : M, memM v m ∧
          hasPairFormula.Realize Empty.elim ![e', i, v] ∧
          hasPairFormula.Realize Empty.elim ![e', j, v]) := by
  simp only [satEqClause, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_iff,
    realize_subst1, realize_subst3, realize_subst4, realize_bvar_M, fin_snoc_eq_ite,
    Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
    vec_mk_zero, vec_mk_succ]
  exact ⟨fun ⟨i, hi, j, hj, heq, hiff⟩ ↦ ⟨i, j, hi, hj, heq, hiff⟩,
    fun ⟨i, j, hi, hj, heq, hiff⟩ ↦ ⟨i, hi, j, hj, heq, hiff⟩⟩

/-- Membership clause of `isSatTableFormula`. -/
def satMemClause : Language.setTheory.BoundedFormula Empty 8 :=
  bdExMem (&4) (bdExMem (&4) (isMemCodeFormula.substBound ![&1, &4, &8, &9] ⊓
    ((isNatConst 1).substBound ![&7] ⇔ bdExMem (&0) (bdExMem (&0)
      (hasPairFormula.substBound ![&6, &8, &10] ⊓ hasPairFormula.substBound ![&6, &9, &11] ⊓
        memFormula (&10) (&11))))))

theorem isLevyDelta0_satMemClause : satMemClause.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _ ((isLevyDelta0_substBound isLevyDelta0_isMemCodeFormula _).inf
    (isLevyDelta0_iff (isLevyDelta0_substBound (isLevyDelta0_isNatConst 1) _)
      (.bdExMem _ (.bdExMem _ (((isLevyDelta0_substBound isLevyDelta0_hasPairFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_hasPairFormula _)).inf
        (isLevyDelta0_memFormula _ _)))))))

private lemma realize_satMemClause_iff {M : Type*} [Language.setTheory.Structure M]
    (m A cb T c' k' e' b' : M) : satMemClause.Realize Empty.elim ![m, A, cb, T, c', k', e', b'] ↔
      ∃ i j : M, memM i c' ∧ memM j c' ∧ isMemCodeFormula.Realize Empty.elim ![A, c', i, j] ∧
        ((isNatConst 1).Realize Empty.elim ![b'] ↔ ∃ u : M, memM u m ∧ ∃ v : M, memM v m ∧
          hasPairFormula.Realize Empty.elim ![e', i, u] ∧
          hasPairFormula.Realize Empty.elim ![e', j, v] ∧ memM u v) := by
  simp only [satMemClause, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_iff,
    realize_memFormula, realize_subst1, realize_subst3, realize_subst4, realize_bvar_M,
    fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true,
    dite_false, vec_mk_zero, vec_mk_succ, and_assoc]
  exact ⟨fun ⟨i, hi, j, hj, hm, hiff⟩ ↦ ⟨i, j, hi, hj, hm, hiff⟩,
    fun ⟨i, j, hi, hj, hm, hiff⟩ ↦ ⟨i, hi, j, hj, hm, hiff⟩⟩

/-- Implication clause of `isSatTableFormula`. -/
def satImpClause : Language.setTheory.BoundedFormula Empty 8 :=
  bdExMem (&4) (bdExMem (&4) (bdExMem (&4) (bdExMem (&4)
    (isImpCodeFormula.substBound ![&1, &4, &8, &9] ⊓
     (isNatConst 0).substBound ![&10] ⊓ (isNatConst 1).substBound ![&11] ⊓
     (hasQuadPairFormula.substBound ![&3, &8, &5, &6, &10] ⊔
       hasQuadPairFormula.substBound ![&3, &8, &5, &6, &11]) ⊓
     (hasQuadPairFormula.substBound ![&3, &9, &5, &6, &10] ⊔
       hasQuadPairFormula.substBound ![&3, &9, &5, &6, &11]) ⊓
     ((&7 =' &11) ⇔ (hasQuadPairFormula.substBound ![&3, &8, &5, &6, &10] ⊔
       hasQuadPairFormula.substBound ![&3, &9, &5, &6, &11]))))))

theorem isLevyDelta0_satImpClause : satImpClause.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
    ((((((isLevyDelta0_substBound isLevyDelta0_isImpCodeFormula _).inf
      (isLevyDelta0_substBound (isLevyDelta0_isNatConst 0) _)).inf
      (isLevyDelta0_substBound (isLevyDelta0_isNatConst 1) _)).inf
      ((isLevyDelta0_substBound isLevyDelta0_hasQuadPairFormula _).sup
        (isLevyDelta0_substBound isLevyDelta0_hasQuadPairFormula _))).inf
      ((isLevyDelta0_substBound isLevyDelta0_hasQuadPairFormula _).sup
        (isLevyDelta0_substBound isLevyDelta0_hasQuadPairFormula _))).inf
      (isLevyDelta0_iff (.equal _ _)
        ((isLevyDelta0_substBound isLevyDelta0_hasQuadPairFormula _).sup
          (isLevyDelta0_substBound isLevyDelta0_hasQuadPairFormula _)))))))

private lemma realize_satImpClause_iff {M : Type*} [Language.setTheory.Structure M]
    (m A cb T c' k' e' b' : M) : satImpClause.Realize Empty.elim ![m, A, cb, T, c', k', e', b'] ↔
      ∃ c₁ c₂ zero one : M, memM c₁ c' ∧ memM c₂ c' ∧ memM zero c' ∧ memM one c' ∧
        isImpCodeFormula.Realize Empty.elim ![A, c', c₁, c₂] ∧
        (isNatConst 0).Realize Empty.elim ![zero] ∧ (isNatConst 1).Realize Empty.elim ![one] ∧
        (hasQuadPairFormula.Realize Empty.elim ![T, c₁, k', e', zero] ∨
          hasQuadPairFormula.Realize Empty.elim ![T, c₁, k', e', one]) ∧
        (hasQuadPairFormula.Realize Empty.elim ![T, c₂, k', e', zero] ∨
          hasQuadPairFormula.Realize Empty.elim ![T, c₂, k', e', one]) ∧
        (b' = one ↔ hasQuadPairFormula.Realize Empty.elim ![T, c₁, k', e', zero] ∨
          hasQuadPairFormula.Realize Empty.elim ![T, c₂, k', e', one]) := by
  simp only [satImpClause, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, realize_subst1, realize_subst4,
    realize_subst5, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ, and_assoc]
  exact ⟨fun ⟨c₁, h₁, c₂, h₂, z, hz, o, ho, hr⟩ ↦ ⟨c₁, c₂, z, o, h₁, h₂, hz, ho, hr⟩,
    fun ⟨c₁, c₂, z, o, h₁, h₂, hz, ho, hr⟩ ↦ ⟨c₁, h₁, c₂, h₂, z, hz, o, ho, hr⟩⟩

/-- Bounded universal quantifier clause of `isSatTableFormula`. -/
def satBdAllClause : Language.setTheory.BoundedFormula Empty 8 :=
  bdExMem (&4) (bdExMem (&4) (bdExMem (&4) (bdExMem (&4) (bdExMem (&4) (bdExMem (&0)
    (isBdAllCodeFormula.substBound ![&1, &4, &5, &8, &9] ⊓
     (isNatConst 0).substBound ![&10] ⊓ (isNatConst 1).substBound ![&11] ⊓
     isSuccFormula.substBound ![&5, &12] ⊓ hasPairFormula.substBound ![&6, &8, &13] ⊓
     bdAllMem (&13) (existsQuadMem (&3) ((&15 =' &9) ⊓ (&16 =' &12) ⊓
       isExtendEnvFormula.substBound ![&6, &5, &14, &17] ⊓ ((&18 =' &10) ⊔ (&18 =' &11)))) ⊓
     ((&7 =' &11) ⇔ bdAllMem (&13) (existsQuadMem (&3) ((&15 =' &9) ⊓ (&16 =' &12) ⊓
       isExtendEnvFormula.substBound ![&6, &5, &14, &17] ⊓ (&18 =' &11))))))))))

theorem isLevyDelta0_satBdAllClause : satBdAllClause.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
    (((((((isLevyDelta0_substBound isLevyDelta0_isBdAllCodeFormula _).inf
      (isLevyDelta0_substBound (isLevyDelta0_isNatConst 0) _)).inf
      (isLevyDelta0_substBound (isLevyDelta0_isNatConst 1) _)).inf
      (isLevyDelta0_substBound isLevyDelta0_isSuccFormula _)).inf
      (isLevyDelta0_substBound isLevyDelta0_hasPairFormula _)).inf
      (.bdAllMem _ (isLevyDelta0_existsQuadMem _
        ((((IsLevyDelta0.equal _ _).inf (.equal _ _)).inf
          (isLevyDelta0_substBound isLevyDelta0_isExtendEnvFormula _)).inf
          ((IsLevyDelta0.equal _ _).sup (.equal _ _)))))).inf
      (isLevyDelta0_iff (IsLevyDelta0.equal _ _) (.bdAllMem _ (isLevyDelta0_existsQuadMem _
        ((((IsLevyDelta0.equal _ _).inf (.equal _ _)).inf
          (isLevyDelta0_substBound isLevyDelta0_isExtendEnvFormula _)).inf
          (.equal _ _)))))))))))

private lemma realize_satBdAllClause_iff {M : Type*} [Language.setTheory.Structure M]
    (m A cb T c' k' e' b' : M) :
    satBdAllClause.Realize Empty.elim ![m, A, cb, T, c', k', e', b'] ↔
      ∃ j c₀ zero one s dom : M, memM j c' ∧ memM c₀ c' ∧ memM zero c' ∧ memM one c' ∧
        memM s c' ∧ memM dom m ∧ isBdAllCodeFormula.Realize Empty.elim ![A, c', k', j, c₀] ∧
        (isNatConst 0).Realize Empty.elim ![zero] ∧ (isNatConst 1).Realize Empty.elim ![one] ∧
        isSuccFormula.Realize Empty.elim ![k', s] ∧
        hasPairFormula.Realize Empty.elim ![e', j, dom] ∧
        (∀ x : M, memM x dom → ∃ qx cq kq eq bq : M, memM qx T ∧
          isQuadFormula.Realize Empty.elim ![cq, kq, eq, bq, qx] ∧
          cq = c₀ ∧ kq = s ∧ isExtendEnvFormula.Realize Empty.elim ![e', k', x, eq] ∧
          (bq = zero ∨ bq = one)) ∧
        (b' = one ↔ ∀ x : M, memM x dom → ∃ qx cq kq eq bq : M, memM qx T ∧
          isQuadFormula.Realize Empty.elim ![cq, kq, eq, bq, qx] ∧
          cq = c₀ ∧ kq = s ∧ isExtendEnvFormula.Realize Empty.elim ![e', k', x, eq] ∧
          bq = one) := by
  simp only [satBdAllClause, realize_bdExMem, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    realize_bdAllMem, realize_existsQuadMem_iff, realize_subst1, realize_subst2, realize_subst3,
    realize_subst4, realize_subst5, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ,
    and_assoc]
  exact ⟨fun ⟨j, hj, c₀, hc₀, z, hz, o, ho, s, hs, dom, hdom, hr⟩ ↦
      ⟨j, c₀, z, o, s, dom, hj, hc₀, hz, ho, hs, hdom, hr⟩,
    fun ⟨j, c₀, z, o, s, dom, hj, hc₀, hz, ho, hs, hdom, hr⟩ ↦
      ⟨j, hj, c₀, hc₀, z, hz, o, ho, s, hs, dom, hdom, hr⟩⟩

/-- Bounded $\Delta_0^{\mathrm{Levy}}$-satisfaction table predicate
`isSatTableFormula(m, A, cb, T)`, `IsLevyDelta0`. -/
def isSatTableFormula : Language.setTheory.BoundedFormula Empty 4 :=
  forallQuadMem (&3) (memFormula (&4) (&2) ⊓ isFunctionFormula.substBound ![&6] ⊓
    ((isNatConst 0).substBound ![&7] ⊔ (isNatConst 1).substBound ![&7]) ⊓
    (((isNatConst 0).substBound ![&4] ⊓ (isNatConst 0).substBound ![&7]) ⊔
     satEqClause ⊔ satMemClause ⊔ satImpClause ⊔ satBdAllClause))

theorem isLevyDelta0_isSatTableFormula : isSatTableFormula.IsLevyDelta0 :=
  isLevyDelta0_forallQuadMem _
    ((((isLevyDelta0_memFormula _ _).inf
      (isLevyDelta0_substBound isLevyDelta0_isFunctionFormula _)).inf
      ((isLevyDelta0_substBound (isLevyDelta0_isNatConst 0) _).sup
        (isLevyDelta0_substBound (isLevyDelta0_isNatConst 1) _))).inf
      (((((isLevyDelta0_substBound (isLevyDelta0_isNatConst 0) _).inf
        (isLevyDelta0_substBound (isLevyDelta0_isNatConst 0) _)).sup isLevyDelta0_satEqClause).sup
        isLevyDelta0_satMemClause).sup isLevyDelta0_satImpClause |>.sup
        isLevyDelta0_satBdAllClause))

private lemma realize_isSatTableFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (m A cb T : M) : isSatTableFormula.Realize Empty.elim ![m, A, cb, T] ↔
      ∀ q c' k' e' b' : M, memM q T → isQuadFormula.Realize Empty.elim ![c', k', e', b', q] →
        memM c' cb ∧ isFunctionFormula.Realize Empty.elim ![e'] ∧
        ((isNatConst 0).Realize Empty.elim ![b'] ∨ (isNatConst 1).Realize Empty.elim ![b']) ∧
        (((isNatConst 0).Realize Empty.elim ![c'] ∧ (isNatConst 0).Realize Empty.elim ![b']) ∨
         (∃ i j : M, memM i c' ∧ memM j c' ∧
           isEqCodeFormula.Realize Empty.elim ![A, c', i, j] ∧
           ((isNatConst 1).Realize Empty.elim ![b'] ↔
             ∃ v : M, memM v m ∧ hasPairFormula.Realize Empty.elim ![e', i, v] ∧
               hasPairFormula.Realize Empty.elim ![e', j, v])) ∨
         (∃ i j : M, memM i c' ∧ memM j c' ∧
           isMemCodeFormula.Realize Empty.elim ![A, c', i, j] ∧
           ((isNatConst 1).Realize Empty.elim ![b'] ↔
             ∃ u : M, memM u m ∧ ∃ v : M, memM v m ∧
               hasPairFormula.Realize Empty.elim ![e', i, u] ∧
               hasPairFormula.Realize Empty.elim ![e', j, v] ∧ memM u v)) ∨
         (∃ c₁ c₂ zero one : M, memM c₁ c' ∧ memM c₂ c' ∧ memM zero c' ∧ memM one c' ∧
           isImpCodeFormula.Realize Empty.elim ![A, c', c₁, c₂] ∧
           (isNatConst 0).Realize Empty.elim ![zero] ∧ (isNatConst 1).Realize Empty.elim ![one] ∧
           (hasQuadPairFormula.Realize Empty.elim ![T, c₁, k', e', zero] ∨
             hasQuadPairFormula.Realize Empty.elim ![T, c₁, k', e', one]) ∧
           (hasQuadPairFormula.Realize Empty.elim ![T, c₂, k', e', zero] ∨
             hasQuadPairFormula.Realize Empty.elim ![T, c₂, k', e', one]) ∧
           (b' = one ↔ hasQuadPairFormula.Realize Empty.elim ![T, c₁, k', e', zero] ∨
             hasQuadPairFormula.Realize Empty.elim ![T, c₂, k', e', one])) ∨
         (∃ j c₀ zero one s dom : M, memM j c' ∧ memM c₀ c' ∧ memM zero c' ∧ memM one c' ∧
           memM s c' ∧ memM dom m ∧
           isBdAllCodeFormula.Realize Empty.elim ![A, c', k', j, c₀] ∧
           (isNatConst 0).Realize Empty.elim ![zero] ∧ (isNatConst 1).Realize Empty.elim ![one] ∧
           isSuccFormula.Realize Empty.elim ![k', s] ∧
           hasPairFormula.Realize Empty.elim ![e', j, dom] ∧
           (∀ x : M, memM x dom → ∃ qx cq kq eq bq : M, memM qx T ∧
             isQuadFormula.Realize Empty.elim ![cq, kq, eq, bq, qx] ∧
             cq = c₀ ∧ kq = s ∧ isExtendEnvFormula.Realize Empty.elim ![e', k', x, eq] ∧
             (bq = zero ∨ bq = one)) ∧
           (b' = one ↔ ∀ x : M, memM x dom → ∃ qx cq kq eq bq : M, memM qx T ∧
             isQuadFormula.Realize Empty.elim ![cq, kq, eq, bq, qx] ∧
             cq = c₀ ∧ kq = s ∧ isExtendEnvFormula.Realize Empty.elim ![e', k', x, eq] ∧
             bq = one))) := by
  simp only [isSatTableFormula, realize_forallQuadMem_iff, snoc4_vec4, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, realize_memFormula, realize_subst1, realize_bvar_M,
    realize_satEqClause_iff, realize_satMemClause_iff, realize_satImpClause_iff,
    realize_satBdAllClause_iff, and_assoc, or_assoc]; rfl

private lemma evalFinOrd_eq_zero_or_one_inj {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] : evalFinOrd M 0 ≠ evalFinOrd M 1 :=
  fun h ↦ by have := evalFinOrd_inj M h; omega

private lemma unpair1_of_satCode {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A : M} {C : ℕ} :
    ((isNatConst 0).Realize Empty.elim ![evalFinOrd M C] → C.unpair.1 = 0) ∧
    ((∀ i j : M, isEqCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, i, j] →
      C.unpair.1 = 1)) ∧
    ((∀ i j : M, isMemCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, i, j] →
      C.unpair.1 = 2)) ∧
    ((∀ c₁ c₂ : M, isImpCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, c₁, c₂] →
      C.unpair.1 = 3)) ∧
    ((∀ k j c₀ : M, isBdAllCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, k, j, c₀] →
      C.unpair.1 = 4)) := by
  refine ⟨fun h ↦ by rw [evalFinOrd_inj M ((realize_isNatConst_iff 0 _).1 h)]; rfl,
    fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ _ h ↦ ?_⟩
  · obtain ⟨_, _, _, _, hC⟩ := isEqCode_evalFinOrd_inv h; rw [hC, equalCode_def, Nat.unpair_pair]
  · obtain ⟨_, _, _, _, hC⟩ := isMemCode_evalFinOrd_inv h; rw [hC, relCode_def, Nat.unpair_pair]
  · obtain ⟨_, _, _, _, hC⟩ := isImpCode_evalFinOrd_inv h; rw [hC, impCode_def, Nat.unpair_pair]
  · obtain ⟨_, _, _, _, _, _, _, hC⟩ := isBdAllCode_evalFinOrd_inv h
    rw [hC, allCode_def, Nat.unpair_pair]

private lemma satSet_table_unique {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {m A cb T₁ T₂ : M}
    (hT₁ : isSatTableFormula.Realize Empty.elim ![m, A, cb, T₁])
    (hT₂ : isSatTableFormula.Realize Empty.elim ![m, A, cb, T₂]) :
    ∀ (C : ℕ) (k' e' b₁ b₂ : M),
      hasQuadPairFormula.Realize Empty.elim ![T₁, evalFinOrd M C, k', e', b₁] →
      hasQuadPairFormula.Realize Empty.elim ![T₂, evalFinOrd M C, k', e', b₂] →
      b₁ = b₂ := by
  intro C; induction C using Nat.strong_induction_on with
  | ind C ih =>
    intro k' e' b₁ b₂ h1 h2
    obtain ⟨q₁, hq₁T, hq₁⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 h1
    obtain ⟨q₂, hq₂T, hq₂⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 h2
    obtain ⟨_, hefn, hb₁, hbr₁⟩ := (realize_isSatTableFormula_iff m A cb T₁).1 hT₁
      q₁ (evalFinOrd M C) k' e' b₁ hq₁T hq₁
    obtain ⟨_, _, hb₂, hbr₂⟩ := (realize_isSatTableFormula_iff m A cb T₂).1 hT₂
      q₂ (evalFinOrd M C) k' e' b₂ hq₂T hq₂
    have hb₁' : b₁ = evalFinOrd M 0 ∨ b₁ = evalFinOrd M 1 :=
      hb₁.elim (fun h ↦ Or.inl ((realize_isNatConst_iff 0 _).1 h))
        (fun h ↦ Or.inr ((realize_isNatConst_iff 1 _).1 h))
    have hb₂' : b₂ = evalFinOrd M 0 ∨ b₂ = evalFinOrd M 1 :=
      hb₂.elim (fun h ↦ Or.inl ((realize_isNatConst_iff 0 _).1 h))
        (fun h ↦ Or.inr ((realize_isNatConst_iff 1 _).1 h))
    have eq_of_iff : (b₁ = evalFinOrd M 1 ↔ b₂ = evalFinOrd M 1) → b₁ = b₂ := fun hiff ↦ by
      rcases hb₁' with rfl | rfl <;> rcases hb₂' with rfl | rfl
      · rfl
      · exact absurd (hiff.2 rfl) evalFinOrd_eq_zero_or_one_inj
      · exact absurd (hiff.1 rfl) evalFinOrd_eq_zero_or_one_inj
      · rfl
    obtain ⟨ht0, ht1, ht2, ht3, ht4⟩ := unpair1_of_satCode (M := M) (A := A) (C := C)
    rcases hbr₁ with ⟨hc0₁, hb0₁⟩ | ⟨i₁, j₁, _, _, heq₁, hiff₁⟩ |
        ⟨i₁, j₁, _, _, hm₁, hiff₁⟩ | ⟨c₁, c₂, z₁, o₁, _, _, _, _, hi₁, hz₁, ho₁, hc1₁, hc2₁,
          hiff₁⟩ | ⟨j₁, c₀₁, z₁, o₁, s₁, dom₁, _, _, _, _, _, _, hba₁, hz₁, ho₁, hs₁, hd₁, htot₁,
          hiff₁⟩ <;>
      rcases hbr₂ with ⟨hc0₂, hb0₂⟩ | ⟨i₂, j₂, _, _, heq₂, hiff₂⟩ |
          ⟨i₂, j₂, _, _, hm₂, hiff₂⟩ | ⟨c₁', c₂', z₂, o₂, _, _, _, _, hi₂, hz₂, ho₂, hc1₂, hc2₂,
            hiff₂⟩ | ⟨j₂, c₀₂, z₂, o₂, s₂, dom₂, _, _, _, _, _, _, hba₂, hz₂, ho₂, hs₂, hd₂,
            htot₂, hiff₂⟩
    · exact ((realize_isNatConst_iff 0 _).1 hb0₁).trans ((realize_isNatConst_iff 0 _).1 hb0₂).symm
    · exact absurd ((ht0 hc0₁).symm.trans (ht1 _ _ heq₂)) (by decide)
    · exact absurd ((ht0 hc0₁).symm.trans (ht2 _ _ hm₂)) (by decide)
    · exact absurd ((ht0 hc0₁).symm.trans (ht3 _ _ hi₂)) (by decide)
    · exact absurd ((ht0 hc0₁).symm.trans (ht4 _ _ _ hba₂)) (by decide)
    · exact absurd ((ht1 _ _ heq₁).symm.trans (ht0 hc0₂)) (by decide)
    · obtain ⟨iv₁, jv₁, rfl, rfl, hC₁⟩ := isEqCode_evalFinOrd_inv heq₁
      obtain ⟨iv₂, jv₂, hi₂, hj₂, hC₂⟩ := isEqCode_evalFinOrd_inv heq₂
      have hp := hC₁.symm.trans hC₂
      rw [equalCode_def, equalCode_def, Nat.pair_eq_pair] at hp
      obtain ⟨hv₁, hv₂⟩ := Nat.pair_eq_pair.1 hp.2
      obtain rfl : iv₁ = iv₂ := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hv₁; omega
      obtain rfl : jv₁ = jv₂ := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hv₂; omega
      rw [hi₂, hj₂] at hiff₂
      exact eq_of_iff (by
        simp only [realize_isNatConst_iff] at hiff₁ hiff₂; exact hiff₁.trans hiff₂.symm)
    · exact absurd ((ht1 _ _ heq₁).symm.trans (ht2 _ _ hm₂)) (by decide)
    · exact absurd ((ht1 _ _ heq₁).symm.trans (ht3 _ _ hi₂)) (by decide)
    · exact absurd ((ht1 _ _ heq₁).symm.trans (ht4 _ _ _ hba₂)) (by decide)
    · exact absurd ((ht2 _ _ hm₁).symm.trans (ht0 hc0₂)) (by decide)
    · exact absurd ((ht2 _ _ hm₁).symm.trans (ht1 _ _ heq₂)) (by decide)
    · obtain ⟨iv₁, jv₁, rfl, rfl, hC₁⟩ := isMemCode_evalFinOrd_inv hm₁
      obtain ⟨iv₂, jv₂, hi₂, hj₂, hC₂⟩ := isMemCode_evalFinOrd_inv hm₂
      have hp := hC₁.symm.trans hC₂
      rw [relCode_def, relCode_def, Nat.pair_eq_pair] at hp
      obtain ⟨_, hl⟩ := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 hp.2).2
      have hlist := Encodable.encode_injective hl
      simp only [List.cons.injEq, and_true] at hlist
      obtain ⟨hv₁, hv₂⟩ := hlist
      obtain rfl : iv₁ = iv₂ := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hv₁; omega
      obtain rfl : jv₁ = jv₂ := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hv₂; omega
      rw [hi₂, hj₂] at hiff₂
      exact eq_of_iff (by
        simp only [realize_isNatConst_iff] at hiff₁ hiff₂; exact hiff₁.trans hiff₂.symm)
    · exact absurd ((ht2 _ _ hm₁).symm.trans (ht3 _ _ hi₂)) (by decide)
    · exact absurd ((ht2 _ _ hm₁).symm.trans (ht4 _ _ _ hba₂)) (by decide)
    · exact absurd ((ht3 _ _ hi₁).symm.trans (ht0 hc0₂)) (by decide)
    · exact absurd ((ht3 _ _ hi₁).symm.trans (ht1 _ _ heq₂)) (by decide)
    · exact absurd ((ht3 _ _ hi₁).symm.trans (ht2 _ _ hm₂)) (by decide)
    · obtain ⟨a₁, b₁, rfl, rfl, hC₁⟩ := isImpCode_evalFinOrd_inv hi₁
      obtain ⟨a₂, b₂, hc₁', hc₂', hC₂⟩ := isImpCode_evalFinOrd_inv hi₂
      have hp := hC₁.symm.trans hC₂
      rw [impCode_def, impCode_def, Nat.pair_eq_pair] at hp
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hp.2
      rw [hc₁'] at hiff₂ hc1₂; rw [hc₂'] at hiff₂ hc2₂
      obtain rfl := (realize_isNatConst_iff 0 _).1 hz₁
      obtain rfl := (realize_isNatConst_iff 1 _).1 ho₁
      obtain rfl := (realize_isNatConst_iff 0 _).1 hz₂
      obtain rfl := (realize_isNatConst_iff 1 _).1 ho₂
      have ha_lt : a₁ < C := hC₁ ▸ lt_impCode_left a₁ b₁
      have hb_lt : b₁ < C := hC₁ ▸ lt_impCode_right a₁ b₁
      have h0_iff : hasQuadPairFormula.Realize Empty.elim
          ![T₁, evalFinOrd M a₁, k', e', evalFinOrd M 0] ↔
          hasQuadPairFormula.Realize Empty.elim
            ![T₂, evalFinOrd M a₁, k', e', evalFinOrd M 0] := ⟨fun h ↦ hc1₂.elim id
          fun h' ↦ absurd (ih a₁ ha_lt k' e' _ _ h h') evalFinOrd_eq_zero_or_one_inj,
        fun h ↦ hc1₁.elim id fun h' ↦
          absurd (ih a₁ ha_lt k' e' _ _ h' h).symm evalFinOrd_eq_zero_or_one_inj⟩
      have h1_iff : hasQuadPairFormula.Realize Empty.elim
          ![T₁, evalFinOrd M b₁, k', e', evalFinOrd M 1] ↔
          hasQuadPairFormula.Realize Empty.elim
            ![T₂, evalFinOrd M b₁, k', e', evalFinOrd M 1] := ⟨fun h ↦ hc2₂.elim
          (fun h' ↦ absurd (ih b₁ hb_lt k' e' _ _ h h').symm evalFinOrd_eq_zero_or_one_inj) id,
        fun h ↦ hc2₁.elim
          (fun h' ↦ absurd (ih b₁ hb_lt k' e' _ _ h' h) evalFinOrd_eq_zero_or_one_inj) id⟩
      exact eq_of_iff (hiff₁.trans ((or_congr h0_iff h1_iff).trans hiff₂.symm))
    · exact absurd ((ht3 _ _ hi₁).symm.trans (ht4 _ _ _ hba₂)) (by decide)
    · exact absurd ((ht4 _ _ _ hba₁).symm.trans (ht0 hc0₂)) (by decide)
    · exact absurd ((ht4 _ _ _ hba₁).symm.trans (ht1 _ _ heq₂)) (by decide)
    · exact absurd ((ht4 _ _ _ hba₁).symm.trans (ht2 _ _ hm₂)) (by decide)
    · exact absurd ((ht4 _ _ _ hba₁).symm.trans (ht3 _ _ hi₂)) (by decide)
    · obtain ⟨kv₁, jv₁, c0v₁, _, hk₁, hj₁, hc0₁, hC₁⟩ := isBdAllCode_evalFinOrd_inv hba₁
      obtain ⟨kv₂, jv₂, c0v₂, _, hk₂, hj₂, hc0₂, hC₂⟩ := isBdAllCode_evalFinOrd_inv hba₂
      have hp := hC₁.symm.trans hC₂
      rw [allCode_def, allCode_def, Nat.pair_eq_pair] at hp
      rw [impCode_def, impCode_def, Nat.pair_eq_pair] at hp
      obtain ⟨hatm, rfl⟩ := Nat.pair_eq_pair.1 hp.2.2
      rw [relCode_def, relCode_def, Nat.pair_eq_pair] at hatm
      obtain ⟨_, hl⟩ := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 hatm.2).2
      have hlist := Encodable.encode_injective hl
      simp only [List.cons.injEq, and_true] at hlist
      obtain ⟨hkv, hjv⟩ := hlist
      obtain rfl : kv₁ = kv₂ := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hkv; omega
      obtain rfl : jv₁ = jv₂ := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hjv; omega
      obtain rfl : j₁ = j₂ := hj₁.trans hj₂.symm
      obtain rfl : c₀₁ = c₀₂ := hc0₁.trans hc0₂.symm
      obtain rfl := (realize_isNatConst_iff 0 _).1 hz₁
      obtain rfl := (realize_isNatConst_iff 1 _).1 ho₁
      obtain rfl := (realize_isNatConst_iff 0 _).1 hz₂
      obtain rfl := (realize_isNatConst_iff 1 _).1 ho₂
      have hs_eq : s₂ = s₁ := ((realize_isSucc_evalFinOrd_iff kv₁ s₂).1 (hk₁ ▸ hs₂)).trans
        ((realize_isSucc_evalFinOrd_iff kv₁ s₁).1 (hk₁ ▸ hs₁)).symm
      rw [hs_eq] at htot₂ hiff₂
      obtain ⟨p₁, hp₁e, hkp₁⟩ := (realize_hasPairFormula_iff _ _ _).1 hd₁
      obtain ⟨p₂, hp₂e, hkp₂⟩ := (realize_hasPairFormula_iff _ _ _).1 hd₂
      obtain rfl : dom₁ = dom₂ := ((realize_isFunctionFormula_iff e').1 hefn).2
        p₁ p₂ j₁ dom₁ j₁ dom₂ hp₁e hp₂e hkp₁ hkp₂ rfl
      have hc0_lt : c0v₁ < C := hC₁ ▸ ((lt_impCode_right _ c0v₁).trans (lt_allCode _))
      have hsub_iff : (∀ x : M, memM x dom₁ → ∃ qx cq kq eq bq : M, memM qx T₁ ∧
          isQuadFormula.Realize Empty.elim ![cq, kq, eq, bq, qx] ∧
          cq = c₀₁ ∧ kq = s₁ ∧ isExtendEnvFormula.Realize Empty.elim ![e', k', x, eq] ∧
          bq = evalFinOrd M 1) ↔
          (∀ x : M, memM x dom₁ → ∃ qx cq kq eq bq : M, memM qx T₂ ∧
            isQuadFormula.Realize Empty.elim ![cq, kq, eq, bq, qx] ∧
            cq = c₀₁ ∧ kq = s₁ ∧ isExtendEnvFormula.Realize Empty.elim ![e', k', x, eq] ∧
            bq = evalFinOrd M 1) := by
        constructor <;> intro hall x hx
        · obtain ⟨qx₁, cq₁, kq₁, eq₁, _, hqx₁, hq₁', hcq₁, hkq₁, hext₁, rfl⟩ := hall x hx
          obtain ⟨qx₂, cq₂, kq₂, eq₂, bq₂, hqx₂, hq₂', hcq₂, hkq₂, hext₂, _⟩ := htot₂ x hx
          rw [hcq₁, hkq₁] at hq₁'; rw [hcq₂, hkq₂] at hq₂'
          have heq_eq : eq₁ = eq₂ := kp_ext fun p ↦
            ((realize_isExtendEnvFormula_iff _ _ _ _).1 hext₁).2 p |>.trans
              (((realize_isExtendEnvFormula_iff _ _ _ _).1 hext₂).2 p).symm
          subst heq_eq
          have hb_eq := (ih c0v₁ hc0_lt s₁ eq₁ _ _
            ((realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨qx₁, hqx₁, hc0₁ ▸ hq₁'⟩)
            ((realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨qx₂, hqx₂, hc0₁ ▸ hq₂'⟩)).symm
          exact ⟨qx₂, c₀₁, s₁, eq₁, bq₂, hqx₂, hq₂', rfl, rfl, hext₂, hb_eq⟩
        · obtain ⟨qx₂, cq₂, kq₂, eq₂, _, hqx₂, hq₂', hcq₂, hkq₂, hext₂, rfl⟩ := hall x hx
          obtain ⟨qx₁, cq₁, kq₁, eq₁, bq₁, hqx₁, hq₁', hcq₁, hkq₁, hext₁, _⟩ := htot₁ x hx
          rw [hcq₁, hkq₁] at hq₁'; rw [hcq₂, hkq₂] at hq₂'
          have heq_eq : eq₁ = eq₂ := kp_ext fun p ↦
            ((realize_isExtendEnvFormula_iff _ _ _ _).1 hext₁).2 p |>.trans
              (((realize_isExtendEnvFormula_iff _ _ _ _).1 hext₂).2 p).symm
          subst heq_eq
          have hb_eq := ih c0v₁ hc0_lt s₁ eq₁ _ _
            ((realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨qx₁, hqx₁, hc0₁ ▸ hq₁'⟩)
            ((realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨qx₂, hqx₂, hc0₁ ▸ hq₂'⟩)
          exact ⟨qx₁, c₀₁, s₁, eq₁, bq₁, hqx₁, hq₁', rfl, rfl, hext₁, hb_eq⟩
      exact eq_of_iff (hiff₁.trans (hsub_iff.trans hiff₂.symm))

private lemma isSatTableFormula_union {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {m A B U : M} {N : ℕ}
    (hB : ∀ T : M, memM T B →
      isSatTableFormula.Realize Empty.elim ![m, A, evalFinOrd M (N + 1), T])
    (hU : ∀ q : M, memM q U ↔ ∃ T : M, memM T B ∧ memM q T) :
    isSatTableFormula.Realize Empty.elim ![m, A, evalFinOrd M (N + 1), U] := by
  rw [realize_isSatTableFormula_iff]; intro q c' k' e' b' hqU hq
  obtain ⟨T, hTB, hqT⟩ := (hU q).1 hqU
  have hT := hB T hTB
  obtain ⟨hcb, hfn, hb, hbr⟩ := (realize_isSatTableFormula_iff m A _ T).1 hT q c' k' e' b' hqT hq
  obtain ⟨C, _, rfl⟩ := (mem_evalFinOrd_iff M c' (N + 1)).1 hcb
  refine ⟨hcb, hfn, hb, ?_⟩
  have hmono : ∀ {a b c d : M}, hasQuadPairFormula.Realize Empty.elim ![T, a, b, c, d] →
      hasQuadPairFormula.Realize Empty.elim ![U, a, b, c, d] := fun h ↦ by
    obtain ⟨p, hpT, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 h
    exact (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨p, (hU p).2 ⟨T, hTB, hpT⟩, hpq⟩
  have hfromU : ∀ {a b c d : M}, hasQuadPairFormula.Realize Empty.elim ![U, a, b, c, d] →
      ∃ T₁ : M, memM T₁ B ∧ hasQuadPairFormula.Realize Empty.elim ![T₁, a, b, c, d] := fun h ↦ by
    obtain ⟨p, hpU, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 h
    obtain ⟨T₁, hT₁, hpT₁⟩ := (hU p).1 hpU
    exact ⟨T₁, hT₁, (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨p, hpT₁, hpq⟩⟩
  rcases hbr with h0 | h1 | h2 | ⟨c₁, c₂, z, o, hc₁, hc₂, hz, ho, hi, hz', ho', hc1, hc2, hiff⟩ |
      ⟨j, c₀, z, o, s, dom, hj, hc₀, hz, ho, hs, hdom, hba, hz', ho', hs', hd', htot, hiff⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, c₂, z, o, hc₁, hc₂, hz, ho, hi, hz', ho',
      hc1.elim (Or.inl ∘ hmono) (Or.inr ∘ hmono),
      hc2.elim (Or.inl ∘ hmono) (Or.inr ∘ hmono),
      ⟨fun hb1 ↦ (hiff.1 hb1).elim (Or.inl ∘ hmono) (Or.inr ∘ hmono), fun hor ↦ hiff.2 ?_⟩⟩)))
    obtain ⟨a, b, rfl, rfl, _⟩ := isImpCode_evalFinOrd_inv hi
    obtain rfl := (realize_isNatConst_iff 0 _).1 hz'
    obtain rfl := (realize_isNatConst_iff 1 _).1 ho'
    rcases hor with hU0 | hU1
    · obtain ⟨T₁, hT₁, hT₁0⟩ := hfromU hU0
      rcases hc1 with h0 | h1
      · exact Or.inl h0
      · exact absurd (satSet_table_unique hT (hB T₁ hT₁) a k' e' _ _ h1 hT₁0).symm
          evalFinOrd_eq_zero_or_one_inj
    · obtain ⟨T₁, hT₁, hT₁1⟩ := hfromU hU1
      rcases hc2 with h0 | h1
      · exact absurd (satSet_table_unique hT (hB T₁ hT₁) b k' e' _ _ h0 hT₁1)
          evalFinOrd_eq_zero_or_one_inj
      · exact Or.inr h1
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨j, c₀, z, o, s, dom, hj, hc₀, hz, ho, hs, hdom,
      hba, hz', ho', hs', hd', ?_, ⟨?_, ?_⟩⟩)))
    · intro x hx; obtain ⟨qx, cq, kq, eq, bq, hqx, hqq, hcq, hkq, hext, hbq⟩ := htot x hx
      exact ⟨qx, cq, kq, eq, bq, (hU qx).2 ⟨T, hTB, hqx⟩, hqq, hcq, hkq, hext, hbq⟩
    · intro hb1 x hx; obtain ⟨qx, cq, kq, eq, bq, hqx, hqq, hcq, hkq, hext, hbq⟩ := hiff.1 hb1 x hx
      exact ⟨qx, cq, kq, eq, bq, (hU qx).2 ⟨T, hTB, hqx⟩, hqq, hcq, hkq, hext, hbq⟩
    · intro hall; refine hiff.2 fun x hx ↦ ?_
      obtain ⟨kv, jv, c0v, _, rfl, _, rfl, _⟩ := isBdAllCode_evalFinOrd_inv hba
      obtain rfl := (realize_isNatConst_iff 0 _).1 hz'
      obtain rfl := (realize_isNatConst_iff 1 _).1 ho'
      obtain ⟨qx₁, _, _, eq₁, bq₁, hqx₁, hqq₁, rfl, hkq₁, hext₁, _⟩ := htot x hx
      obtain ⟨qx₂, _, _, eq₂, _, hqx₂, hqq₂, rfl, hkq₂, hext₂, rfl⟩ := hall x hx
      obtain ⟨T₁, hT₁, hqxT₁⟩ := (hU qx₂).1 hqx₂
      have heq_eq : eq₁ = eq₂ := kp_ext fun p ↦
        ((realize_isExtendEnvFormula_iff _ _ _ _).1 hext₁).2 p |>.trans
          (((realize_isExtendEnvFormula_iff _ _ _ _).1 hext₂).2 p).symm
      subst heq_eq; subst hkq₁; subst hkq₂
      have hb_eq := satSet_table_unique hT (hB T₁ hT₁) c0v _ eq₁ _ _
        ((realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨qx₁, hqx₁, hqq₁⟩)
        ((realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨qx₂, hqxT₁, hqq₂⟩)
      exact ⟨qx₁, evalFinOrd M c0v, _, eq₁, bq₁, hqx₁, hqq₁, rfl, rfl, hext₁, hb_eq⟩

private lemma encode_eqAtom {k : ℕ} (i j : Fin k) :
    encodeBoundedFormula (BoundedFormula.equal
      (&i : Language.setTheory.Term (Empty ⊕ Fin k)) (&j)) =
      equalCode (varCode (2 * i.val + 1)) (varCode (2 * j.val + 1)) := by
  have hi : Encodable.encode (Sum.inr i : Empty ⊕ Fin k) = 2 * i.val + 1 := rfl
  have hj : Encodable.encode (Sum.inr j : Empty ⊕ Fin k) = 2 * j.val + 1 := rfl
  simp [encodeBoundedFormula_equal, encodeTerm_var, varCode_def, hi, hj]

private lemma encode_memAtom {k : ℕ} (i j : Fin k) :
    encodeBoundedFormula (BoundedFormula.rel Language.setTheory.memSymb
      ![(&i : Language.setTheory.Term (Empty ⊕ Fin k)), (&j)]) =
      relCode 2 0 (Encodable.encode [varCode (2 * i.val + 1), varCode (2 * j.val + 1)]) := by
  have hi : Encodable.encode (Sum.inr i : Empty ⊕ Fin k) = 2 * i.val + 1 := rfl
  have hj : Encodable.encode (Sum.inr j : Empty ⊕ Fin k) = 2 * j.val + 1 := rfl
  simp [encodeBoundedFormula_rel, encodeRel_setTheory_memSymb, varCode_def, hi, hj]

private lemma encode_bdAllAtom {k : ℕ} (j : Fin k)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    encodeBoundedFormula (bdAllMem (&j) ψ) = allCode (impCode (relCode 2 0 (Encodable.encode
      [varCode (2 * k + 1), varCode (2 * j.val + 1)])) (encodeBoundedFormula ψ)) := by
  have hk' : Encodable.encode (Sum.inr (Fin.last k) : Empty ⊕ Fin (k + 1)) = 2 * k + 1 := rfl
  have hj' :
      Encodable.encode (Sum.inr (Fin.castSucc j) : Empty ⊕ Fin (k + 1)) = 2 * j.val + 1 := rfl
  rw [bdAllMem_def, encodeBoundedFormula_all, encodeBoundedFormula_imp, encodeBoundedFormula_rel]
  simp [encodeRel_setTheory_memSymb, varCode_def, hk', hj', allCode_def, impCode_def]

private lemma satSet_sound {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {m A cb T : M}
    (hm : isTransitiveFormula.Realize Empty.elim ![m])
    (hT : isSatTableFormula.Realize Empty.elim ![m, A, cb, T]) :
    ∀ {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty k}, φ.IsLevyDelta0 →
      ∀ (xs : Fin k → M), (∀ i : Fin k, memM (xs i) m) → ∀ b : M,
      hasQuadPairFormula.Realize Empty.elim
        ![T, evalFinOrd M (encodeBoundedFormula φ), evalFinOrd M k, encodeTuple M xs, b] →
      (b = evalFinOrd M 1 ↔ φ.Realize Empty.elim xs) := by
  intro k φ hφ; induction hφ with
  | @falsum k =>
    intro xs _ b hq
    obtain ⟨q, hqT, hqq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hq
    obtain ⟨_, _, _, hbr⟩ := (realize_isSatTableFormula_iff m A cb T).1 hT q _ _ _ b hqT hqq
    obtain ⟨_, ht1, ht2, ht3, ht4⟩ := unpair1_of_satCode (M := M) (A := A) (C :=
      encodeBoundedFormula (BoundedFormula.falsum : Language.setTheory.BoundedFormula Empty k))
    have hC0 : (encodeBoundedFormula
        (BoundedFormula.falsum : Language.setTheory.BoundedFormula Empty k)).unpair.1 = 0 := rfl
    rcases hbr with ⟨_, hb0⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩
    · obtain rfl := (realize_isNatConst_iff 0 _).1 hb0
      exact ⟨fun h ↦ absurd h evalFinOrd_eq_zero_or_one_inj, fun h ↦ by cases h⟩
    · exact absurd (hC0.symm.trans (ht1 _ _ h)) (by decide)
    · exact absurd (hC0.symm.trans (ht2 _ _ h)) (by decide)
    · exact absurd (hC0.symm.trans (ht3 _ _ h)) (by decide)
    · exact absurd (hC0.symm.trans (ht4 _ _ _ h)) (by decide)
  | @equal k t₁ t₂ =>
    intro xs hxs b hq
    obtain ⟨i, rfl⟩ := setTheory_term_eq_var t₁; obtain ⟨j, rfl⟩ := setTheory_term_eq_var t₂
    obtain ⟨q, hqT, hqq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hq
    obtain ⟨_, _, _, hbr⟩ := (realize_isSatTableFormula_iff m A cb T).1 hT q _ _ _ b hqT hqq
    obtain ⟨ht0, _, ht2, ht3, ht4⟩ := unpair1_of_satCode (M := M) (A := A)
      (C := encodeBoundedFormula (BoundedFormula.equal
        (&i : Language.setTheory.Term (Empty ⊕ Fin k)) (&j)))
    have hC1 : (encodeBoundedFormula (BoundedFormula.equal
        (&i : Language.setTheory.Term (Empty ⊕ Fin k)) (&j))).unpair.1 = 1 := by
      simp [encodeBoundedFormula_equal, equalCode_def]
    rcases hbr with ⟨h, _⟩ | ⟨i', j', _, _, heq, hiff⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩
    · exact absurd (hC1.symm.trans (ht0 h)) (by decide)
    · obtain ⟨iv, jv, rfl, rfl, hC⟩ := isEqCode_evalFinOrd_inv heq
      have hp := (encode_eqAtom i j).symm.trans hC
      rw [equalCode_def, equalCode_def, Nat.pair_eq_pair] at hp
      obtain ⟨hv₁, hv₂⟩ := Nat.pair_eq_pair.1 hp.2
      obtain rfl : iv = i.val := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hv₁; omega
      obtain rfl : jv = j.val := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hv₂; omega
      simp only [realize_isNatConst_iff, hasPair_encodeTuple_iff] at hiff
      rw [hiff, show (BoundedFormula.equal (&i : Language.setTheory.Term (Empty ⊕ Fin k))
        (&j)).Realize Empty.elim xs ↔ xs i = xs j from by rfl]
      exact ⟨fun ⟨_, _, hvi, hvj⟩ ↦ hvi.symm.trans hvj, fun h ↦ ⟨xs i, hxs i, rfl, h⟩⟩
    · exact absurd (hC1.symm.trans (ht2 _ _ h)) (by decide)
    · exact absurd (hC1.symm.trans (ht3 _ _ h)) (by decide)
    · exact absurd (hC1.symm.trans (ht4 _ _ _ h)) (by decide)
  | @rel k l R ts =>
    cases R; intro xs hxs b hq
    obtain ⟨i, hts0⟩ := setTheory_term_eq_var (ts 0)
    obtain ⟨j, hts1⟩ := setTheory_term_eq_var (ts 1)
    have hts : ts = ![&i, &j] := funext fun r ↦ by fin_cases r <;> [exact hts0; exact hts1]
    rw [hts] at hq ⊢
    obtain ⟨q, hqT, hqq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hq
    obtain ⟨_, _, _, hbr⟩ := (realize_isSatTableFormula_iff m A cb T).1 hT q _ _ _ b hqT hqq
    obtain ⟨ht0, ht1, _, ht3, ht4⟩ := unpair1_of_satCode (M := M) (A := A)
      (C := encodeBoundedFormula (BoundedFormula.rel Language.setTheory.memSymb
        ![(&i : Language.setTheory.Term (Empty ⊕ Fin k)), (&j)]))
    have hC2 : (encodeBoundedFormula (BoundedFormula.rel Language.setTheory.memSymb
        ![(&i : Language.setTheory.Term (Empty ⊕ Fin k)), (&j)])).unpair.1 = 2 := by
      simp [encodeBoundedFormula_rel, relCode_def]
    rcases hbr with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨i', j', _, _, hmc, hiff⟩ |
        ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩
    · exact absurd (hC2.symm.trans (ht0 h)) (by decide)
    · exact absurd (hC2.symm.trans (ht1 _ _ h)) (by decide)
    · obtain ⟨iv, jv, rfl, rfl, hC⟩ := isMemCode_evalFinOrd_inv hmc
      have hp := (encode_memAtom i j).symm.trans hC
      rw [relCode_def, relCode_def, Nat.pair_eq_pair] at hp
      obtain ⟨_, hl⟩ := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 hp.2).2
      have hlist := Encodable.encode_injective hl
      simp only [List.cons.injEq, and_true] at hlist
      obtain ⟨hv₁, hv₂⟩ := hlist
      obtain rfl : iv = i.val := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hv₁; omega
      obtain rfl : jv = j.val := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hv₂; omega
      simp only [realize_isNatConst_iff, hasPair_encodeTuple_iff] at hiff
      have hrel : (BoundedFormula.rel setTheoryRel.mem
          ![(&i : Language.setTheory.Term (Empty ⊕ Fin k)), (&j)]).Realize Empty.elim xs ↔
          memM (xs i) (xs j) := by
        change Structure.RelMap Language.setTheory.memSymb
          (fun r : Fin 2 ↦ (![(&i : Language.setTheory.Term (Empty ⊕ Fin k)), (&j)] r).realize
            (Sum.elim Empty.elim xs)) ↔ memM (xs i) (xs j)
        exact iff_of_eq (congrArg (Structure.RelMap Language.setTheory.memSymb)
          (funext fun r ↦ by fin_cases r <;> rfl))
      rw [hiff, hrel]
      exact ⟨fun ⟨_, _, _, _, rfl, rfl, huv⟩ ↦ huv,
        fun h ↦ ⟨xs i, hxs i, xs j, hxs j, rfl, rfl, h⟩⟩
    · exact absurd (hC2.symm.trans (ht3 _ _ h)) (by decide)
    · exact absurd (hC2.symm.trans (ht4 _ _ _ h)) (by decide)
  | @imp k φ₁ φ₂ h₁ h₂ ih₁ ih₂ =>
    intro xs hxs b hq
    obtain ⟨q, hqT, hqq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hq
    obtain ⟨_, _, _, hbr⟩ := (realize_isSatTableFormula_iff m A cb T).1 hT q _ _ _ b hqT hqq
    obtain ⟨ht0, ht1, ht2, _, ht4⟩ := unpair1_of_satCode (M := M) (A := A)
      (C := encodeBoundedFormula (φ₁.imp φ₂))
    have hC3 : (encodeBoundedFormula (φ₁.imp φ₂)).unpair.1 = 3 := by
      simp [encodeBoundedFormula_imp, impCode_def]
    rcases hbr with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨c₁, c₂, z, o, _, _, _, _, hi, hz, ho, hc1, hc2, hiff⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩
    · exact absurd (hC3.symm.trans (ht0 h)) (by decide)
    · exact absurd (hC3.symm.trans (ht1 _ _ h)) (by decide)
    · exact absurd (hC3.symm.trans (ht2 _ _ h)) (by decide)
    · obtain ⟨a, b', rfl, rfl, hC⟩ := isImpCode_evalFinOrd_inv hi
      rw [encodeBoundedFormula_imp, impCode_def, impCode_def, Nat.pair_eq_pair] at hC
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hC.2
      obtain rfl := (realize_isNatConst_iff 0 _).1 hz
      obtain rfl := (realize_isNatConst_iff 1 _).1 ho
      rw [hiff, BoundedFormula.realize_imp]
      have hnot1 : hasQuadPairFormula.Realize Empty.elim
          ![T, evalFinOrd M (encodeBoundedFormula φ₁), evalFinOrd M k, encodeTuple M xs,
            evalFinOrd M 0] ↔ ¬ φ₁.Realize Empty.elim xs := by
        refine ⟨fun h0 hφ1 ↦ ?_, fun hn1 ↦ hc1.elim id fun h1 ↦
          absurd ((ih₁ xs hxs _ h1).1 rfl) hn1⟩
        exact evalFinOrd_eq_zero_or_one_inj ((ih₁ xs hxs _ h0).2 hφ1)
      have hpos2 : hasQuadPairFormula.Realize Empty.elim
          ![T, evalFinOrd M (encodeBoundedFormula φ₂), evalFinOrd M k, encodeTuple M xs,
            evalFinOrd M 1] ↔ φ₂.Realize Empty.elim xs :=
        ⟨fun h1 ↦ (ih₂ xs hxs _ h1).1 rfl, fun hφ2 ↦ hc2.elim
          (fun h0 ↦ absurd ((ih₂ xs hxs _ h0).2 hφ2) evalFinOrd_eq_zero_or_one_inj) id⟩
      rw [hnot1, hpos2]; exact imp_iff_not_or.symm
    · exact absurd (hC3.symm.trans (ht4 _ _ _ h)) (by decide)
  | @bdAllMem k t ψ hψ ih =>
    intro xs hxs b hq; obtain ⟨j, rfl⟩ := setTheory_term_eq_var t
    obtain ⟨q, hqT, hqq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hq
    obtain ⟨_, _, _, hbr⟩ := (realize_isSatTableFormula_iff m A cb T).1 hT q _ _ _ b hqT hqq
    obtain ⟨ht0, ht1, ht2, ht3, _⟩ := unpair1_of_satCode (M := M) (A := A)
      (C := encodeBoundedFormula (bdAllMem (&j) ψ))
    have hC4 : (encodeBoundedFormula (bdAllMem (&j) ψ)).unpair.1 = 4 := by
      rw [bdAllMem_def, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    rcases hbr with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, _, _, _, _, h, _⟩ |
        ⟨j', c₀, z, o, s, dom, _, _, _, _, _, _, hba, hz, ho, hs, hd, htot, hiff⟩
    · exact absurd (hC4.symm.trans (ht0 h)) (by decide)
    · exact absurd (hC4.symm.trans (ht1 _ _ h)) (by decide)
    · exact absurd (hC4.symm.trans (ht2 _ _ h)) (by decide)
    · exact absurd (hC4.symm.trans (ht3 _ _ h)) (by decide)
    · obtain ⟨kv, jv, c0v, _, hk, rfl, rfl, hC⟩ := isBdAllCode_evalFinOrd_inv hba
      have hp := (encode_bdAllAtom j ψ).symm.trans hC
      rw [allCode_def, allCode_def, Nat.pair_eq_pair, impCode_def, impCode_def,
        Nat.pair_eq_pair] at hp
      obtain ⟨hatm, hc0_eq⟩ := Nat.pair_eq_pair.1 hp.2.2
      rw [relCode_def, relCode_def, Nat.pair_eq_pair] at hatm
      obtain ⟨_, hl⟩ := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 hatm.2).2
      have hlist := Encodable.encode_injective hl
      simp only [List.cons.injEq, and_true] at hlist
      obtain ⟨hkv, hjv⟩ := hlist
      have hkv_eq : kv = k := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hkv; omega
      obtain rfl : jv = j.val := by rw [varCode_def, varCode_def, Nat.pair_eq_pair] at hjv; omega
      rw [hkv_eq] at hk
      obtain rfl := (realize_isNatConst_iff 0 _).1 hz
      obtain rfl := (realize_isNatConst_iff 1 _).1 ho
      obtain rfl : s = evalFinOrd M (k + 1) := (realize_isSucc_evalFinOrd_iff k s).1 (hk ▸ hs)
      obtain rfl : dom = xs j := (hasPair_encodeTuple_iff M xs j dom).1 hd
      have hsnoc_mem : ∀ x : M, memM x (xs j) → ∀ i : Fin (k + 1), memM (snocM xs x i) m := by
        intro x hxm i; refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · simpa using (realize_isTransitiveFormula_iff m).1 hm (xs j) x (hxs j) hxm
        · simpa [Fin.snoc_castSucc] using hxs r
      rw [hiff, realize_bdAllMem, realize_bvar_M]
      simp only [← hc0_eq]
      constructor
      · intro hall x hx
        obtain ⟨qx, _, _, eq, _, hqx, hqq, rfl, rfl, hext, rfl⟩ := hall x hx
        obtain rfl : eq = encodeTuple M (Fin.snoc xs x) :=
          (isExtendEnvFormula_encodeTuple_iff xs x eq).1 hext
        exact (ih (Fin.snoc xs x) (hsnoc_mem x hx) _
          ((realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨qx, hqx, hqq⟩)).1 rfl
      · intro hall x hx
        obtain ⟨qx, _, _, eq, bq, hqx, hqq, rfl, rfl, hext, _⟩ := htot x hx
        obtain rfl : eq = encodeTuple M (Fin.snoc xs x) :=
          (isExtendEnvFormula_encodeTuple_iff xs x eq).1 hext
        rw [← hc0_eq] at hqq
        have hb1 := (ih (Fin.snoc xs x) (hsnoc_mem x hx) _
          ((realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨qx, hqx, hqq⟩)).2 (hall x hx)
        exact ⟨qx, evalFinOrd M (encodeBoundedFormula ψ), evalFinOrd M (k + 1),
          encodeTuple M (Fin.snoc xs x), bq, hqx, hc0_eq ▸ hqq, rfl, rfl, hext, hb1⟩

private lemma isSatTableFormula_mono_cb {M : Type*} [Language.setTheory.Structure M]
    {m A cb₁ cb₂ T : M} (hsub : ∀ c : M, memM c cb₁ → memM c cb₂)
    (hT : isSatTableFormula.Realize Empty.elim ![m, A, cb₁, T]) :
    isSatTableFormula.Realize Empty.elim ![m, A, cb₂, T] := by
  rw [realize_isSatTableFormula_iff] at hT ⊢
  intro q c' k' e' b' hqT hq
  obtain ⟨hcb, hrest⟩ := hT q c' k' e' b' hqT hq
  exact ⟨hsub c' hcb, hrest⟩

private lemma isSatTableFormula_insert_max {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {m A U T q₀ k₀ e₀ b₀ : M} {C : ℕ}
    (hU : isSatTableFormula.Realize Empty.elim ![m, A, evalFinOrd M C, U])
    (hq₀ : isQuadFormula.Realize Empty.elim ![evalFinOrd M C, k₀, e₀, b₀, q₀])
    (hT : ∀ q : M, memM q T ↔ memM q U ∨ q = q₀)
    (hq₀_spec : memM (evalFinOrd M C) (evalFinOrd M (C + 1)) ∧
      isFunctionFormula.Realize Empty.elim ![e₀] ∧
      ((isNatConst 0).Realize Empty.elim ![b₀] ∨ (isNatConst 1).Realize Empty.elim ![b₀]) ∧
      ((∃ c₁ c₂ z o : M, memM c₁ (evalFinOrd M C) ∧ memM c₂ (evalFinOrd M C) ∧
          memM z (evalFinOrd M C) ∧ memM o (evalFinOrd M C) ∧
          isImpCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, c₁, c₂] ∧
          (isNatConst 0).Realize Empty.elim ![z] ∧ (isNatConst 1).Realize Empty.elim ![o] ∧
          (hasQuadPairFormula.Realize Empty.elim ![T, c₁, k₀, e₀, z] ∨
            hasQuadPairFormula.Realize Empty.elim ![T, c₁, k₀, e₀, o]) ∧
          (hasQuadPairFormula.Realize Empty.elim ![T, c₂, k₀, e₀, z] ∨
            hasQuadPairFormula.Realize Empty.elim ![T, c₂, k₀, e₀, o]) ∧
          (b₀ = o ↔ hasQuadPairFormula.Realize Empty.elim ![T, c₁, k₀, e₀, z] ∨
            hasQuadPairFormula.Realize Empty.elim ![T, c₂, k₀, e₀, o])) ∨
       (∃ j c₀ z o s dom : M, memM j (evalFinOrd M C) ∧ memM c₀ (evalFinOrd M C) ∧
          memM z (evalFinOrd M C) ∧ memM o (evalFinOrd M C) ∧
          memM s (evalFinOrd M C) ∧ memM dom m ∧
          isBdAllCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, k₀, j, c₀] ∧
          (isNatConst 0).Realize Empty.elim ![z] ∧ (isNatConst 1).Realize Empty.elim ![o] ∧
          isSuccFormula.Realize Empty.elim ![k₀, s] ∧
          hasPairFormula.Realize Empty.elim ![e₀, j, dom] ∧
          (∀ x : M, memM x dom → ∃ qx cq kq eq bq : M, memM qx T ∧
            isQuadFormula.Realize Empty.elim ![cq, kq, eq, bq, qx] ∧
            cq = c₀ ∧ kq = s ∧ isExtendEnvFormula.Realize Empty.elim ![e₀, k₀, x, eq] ∧
            (bq = z ∨ bq = o)) ∧
          (b₀ = o ↔ ∀ x : M, memM x dom → ∃ qx cq kq eq bq : M, memM qx T ∧
            isQuadFormula.Realize Empty.elim ![cq, kq, eq, bq, qx] ∧
            cq = c₀ ∧ kq = s ∧ isExtendEnvFormula.Realize Empty.elim ![e₀, k₀, x, eq] ∧
            bq = o)))) :
    isSatTableFormula.Realize Empty.elim ![m, A, evalFinOrd M (C + 1), T] := by
  rw [realize_isSatTableFormula_iff]; intro q' c' k' e' b' hqT hqq'
  rcases (hT q').1 hqT with hqU | rfl
  · obtain ⟨hcb, hfn, hb, hbr⟩ :=
      (realize_isSatTableFormula_iff m A _ U).1 hU q' c' k' e' b' hqU hqq'
    obtain ⟨C', hC'lt, rfl⟩ := (mem_evalFinOrd_iff M c' C).1 hcb
    refine ⟨mem_evalFinOrd_of_lt (Nat.lt_succ_of_lt hC'lt), hfn, hb, ?_⟩
    have hmono : ∀ {a b c d : M}, hasQuadPairFormula.Realize Empty.elim ![U, a, b, c, d] →
        hasQuadPairFormula.Realize Empty.elim ![T, a, b, c, d] := fun h ↦ by
      obtain ⟨p, hpU, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 h
      exact (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨p, (hT p).2 (Or.inl hpU), hpq⟩
    have hback : ∀ {a : ℕ} {b c d : M}, a < C →
        hasQuadPairFormula.Realize Empty.elim ![T, evalFinOrd M a, b, c, d] →
        hasQuadPairFormula.Realize Empty.elim ![U, evalFinOrd M a, b, c, d] := fun ha h ↦ by
      obtain ⟨p, hpT, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 h
      rcases (hT p).1 hpT with hpU | rfl
      · exact (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨p, hpU, hpq⟩
      · obtain ⟨hec, _⟩ := quad_inj hpq hq₀; exact absurd (evalFinOrd_inj M hec) (by omega)
    rcases hbr with h0 | h1 | h2 | ⟨c₁, c₂, z, o, hc₁, hc₂, hz, ho, hi, hz', ho', hc1, hc2, hiff⟩ |
        ⟨j, c₀, z, o, s, dom, hj, hc₀, hz, ho, hs, hdom, hba, hz', ho', hs', hd', htot, hiff⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · obtain ⟨a, b, rfl, rfl, hC'eq⟩ := isImpCode_evalFinOrd_inv hi
      have haC : a < C := lt_trans (hC'eq ▸ lt_impCode_left a b) hC'lt
      have hbC : b < C := lt_trans (hC'eq ▸ lt_impCode_right a b) hC'lt
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨evalFinOrd M a, evalFinOrd M b, z, o, hc₁, hc₂, hz, ho,
        hi, hz', ho', hc1.elim (Or.inl ∘ hmono) (Or.inr ∘ hmono),
        hc2.elim (Or.inl ∘ hmono) (Or.inr ∘ hmono),
        ⟨fun hb1 ↦ (hiff.1 hb1).elim (Or.inl ∘ hmono) (Or.inr ∘ hmono),
         fun hor ↦ hiff.2 (hor.elim (Or.inl ∘ hback haC) (Or.inr ∘ hback hbC))⟩⟩)))
    · obtain ⟨kv, jv, c0v, _, _, _, hc0_eq, hC'eq⟩ := isBdAllCode_evalFinOrd_inv hba
      have hc0C : c0v < C := lt_trans (hC'eq ▸ (lt_impCode_right _ c0v).trans (lt_allCode _)) hC'lt
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨j, c₀, z, o, s, dom, hj, hc₀, hz, ho, hs, hdom, hba,
        hz', ho', hs', hd',
        fun x hx ↦ let ⟨qx, cq, kq, eq, bq, hqx, hqq, hcq, hkq, hext, hbq⟩ := htot x hx
          ⟨qx, cq, kq, eq, bq, (hT qx).2 (Or.inl hqx), hqq, hcq, hkq, hext, hbq⟩,
        ⟨fun hb1 x hx ↦ let ⟨qx, cq, kq, eq, bq, hqx, hqq, hcq, hkq, hext, hbq⟩ := hiff.1 hb1 x hx
          ⟨qx, cq, kq, eq, bq, (hT qx).2 (Or.inl hqx), hqq, hcq, hkq, hext, hbq⟩,
         fun hall ↦ hiff.2 fun x hx ↦ by
          obtain ⟨qx, cq, kq, eq, bq, hqxT, hqq, hcq, hkq, hext, hbq⟩ := hall x hx
          rcases (hT qx).1 hqxT with hqxU | rfl
          · exact ⟨qx, cq, kq, eq, bq, hqxU, hqq, hcq, hkq, hext, hbq⟩
          · obtain ⟨hec, _⟩ := quad_inj hqq hq₀
            exact absurd (evalFinOrd_inj M ((hc0_eq.symm.trans hcq.symm).trans hec)) (by omega)⟩⟩)))
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj hqq' hq₀
    obtain ⟨h1, h2, h3, hbr⟩ := hq₀_spec
    exact ⟨h1, h2, h3, hbr.elim (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl h))))
      (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr h))))⟩

private lemma satSet_exists {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {m A : M} {N : ℕ}
    (hm : isTransitiveFormula.Realize Empty.elim ![m])
    (hA : arithTableCovers M A N) :
    ∀ {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty k}, φ.IsLevyDelta0 →
      encodeBoundedFormula φ ≤ N →
      ∀ (xs : Fin k → M), (∀ i : Fin k, memM (xs i) m) →
      ∃ T b : M, isSatTableFormula.Realize Empty.elim
          ![m, A, evalFinOrd M (encodeBoundedFormula φ + 1), T] ∧
        (b = evalFinOrd M 0 ∨ b = evalFinOrd M 1) ∧
        hasQuadPairFormula.Realize Empty.elim
          ![T, evalFinOrd M (encodeBoundedFormula φ), evalFinOrd M k, encodeTuple M xs, b] := by
  intro k φ hφ; induction hφ with
  | @falsum k =>
    intro _ xs _
    obtain ⟨q, hq⟩ := kp_quad (evalFinOrd M 0) (evalFinOrd M k) (encodeTuple M xs) (evalFinOrd M 0)
    obtain ⟨T, hT⟩ := kp_upair q q
    refine ⟨T, evalFinOrd M 0, ?_, Or.inl rfl,
      (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨q, (hT q).2 (Or.inl rfl), hq⟩⟩
    rw [realize_isSatTableFormula_iff]; intro q' c' k' e' b' hq' hqq'
    obtain rfl : q' = q := (hT q').1 hq' |>.elim id id
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj hqq' hq
    exact ⟨mem_evalFinOrd_of_lt (by simp), encodeTuple_isFunction M xs,
      Or.inl ((realize_isNatConst_iff 0 _).2 rfl),
      Or.inl ⟨(realize_isNatConst_iff 0 _).2 rfl, (realize_isNatConst_iff 0 _).2 rfl⟩⟩
  | @equal k t₁ t₂ =>
    intro hle xs hxs
    obtain ⟨i, rfl⟩ := setTheory_term_eq_var t₁; obtain ⟨j, rfl⟩ := setTheory_term_eq_var t₂
    set c := encodeBoundedFormula (BoundedFormula.equal
      (&i : Language.setTheory.Term (Empty ⊕ Fin k)) (&j))
    let b := by classical exact if xs i = xs j then evalFinOrd M 1 else evalFinOrd M 0
    obtain ⟨q, hq⟩ := kp_quad (evalFinOrd M c) (evalFinOrd M k) (encodeTuple M xs) b
    obtain ⟨T, hT⟩ := kp_upair q q
    have hbc : b = evalFinOrd M 0 ∨ b = evalFinOrd M 1 := by
      dsimp only [b]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    refine ⟨T, b, ?_, hbc, (realize_hasQuadPairFormula_iff _ _ _ _ _).2
      ⟨q, (hT q).2 (Or.inl rfl), hq⟩⟩
    rw [realize_isSatTableFormula_iff]; intro q' c' k' e' b' hq' hqq'
    obtain rfl : q' = q := (hT q').1 hq' |>.elim id id
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj hqq' hq
    have hij_lt : i.val < c ∧ j.val < c := by
      have hi1 : i.val < varCode (2 * i.val + 1) := by rw [varCode_def, Nat.pair]; simp; nlinarith
      have hj1 : j.val < varCode (2 * j.val + 1) := by rw [varCode_def, Nat.pair]; simp; nlinarith
      have hcd : c = equalCode (varCode (2 * i.val + 1)) (varCode (2 * j.val + 1)) :=
        encode_eqAtom i j
      rw [hcd]; exact ⟨lt_trans hi1 (lt_equalCode_left _ _), lt_trans hj1 (lt_equalCode_right _ _)⟩
    refine ⟨mem_evalFinOrd_of_lt (Nat.lt_succ_self c), encodeTuple_isFunction M xs,
      hbc.elim (fun h ↦ Or.inl ((realize_isNatConst_iff 0 _).2 h))
        (fun h ↦ Or.inr ((realize_isNatConst_iff 1 _).2 h)),
      Or.inr (Or.inl ⟨evalFinOrd M i.val, evalFinOrd M j.val,
        mem_evalFinOrd_of_lt hij_lt.1, mem_evalFinOrd_of_lt hij_lt.2,
        isEqCode_evalFinOrd i j hA hle, ?_⟩)⟩
    simp only [realize_isNatConst_iff, hasPair_encodeTuple_iff]
    refine ⟨fun hb1 ↦ ⟨xs i, hxs i, rfl, ?_⟩, fun ⟨v, _, hvi, hv⟩ ↦ ?_⟩
    · dsimp only [b] at hb1; split_ifs at hb1 with h
      · exact h
      · exact absurd hb1 evalFinOrd_eq_zero_or_one_inj
    · dsimp only [b]; subst hvi; exact ite_eq_left hv
  | @rel k l R ts =>
    cases R; intro hle xs hxs
    obtain ⟨i, hts0⟩ := setTheory_term_eq_var (ts 0)
    obtain ⟨j, hts1⟩ := setTheory_term_eq_var (ts 1)
    have hts : ts = ![&i, &j] := funext fun r ↦ by fin_cases r <;> [exact hts0; exact hts1]
    rw [hts] at hle ⊢
    set c := encodeBoundedFormula (BoundedFormula.rel Language.setTheory.memSymb
      ![(&i : Language.setTheory.Term (Empty ⊕ Fin k)), (&j)])
    let b := by
      classical exact if memM (xs i) (xs j) then evalFinOrd M 1 else evalFinOrd M 0
    obtain ⟨q, hq⟩ := kp_quad (evalFinOrd M c) (evalFinOrd M k) (encodeTuple M xs) b
    obtain ⟨T, hT⟩ := kp_upair q q
    have hbc : b = evalFinOrd M 0 ∨ b = evalFinOrd M 1 := by
      dsimp only [b]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    refine ⟨T, b, ?_, hbc, (realize_hasQuadPairFormula_iff _ _ _ _ _).2
      ⟨q, (hT q).2 (Or.inl rfl), hq⟩⟩
    rw [realize_isSatTableFormula_iff]; intro q' c' k' e' b' hq' hqq'
    obtain rfl : q' = q := (hT q').1 hq' |>.elim id id
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj hqq' hq
    have hij_lt : i.val < c ∧ j.val < c := by
      have hi1 : i.val < varCode (2 * i.val + 1) := by rw [varCode_def, Nat.pair]; simp; nlinarith
      have hj1 : j.val < varCode (2 * j.val + 1) := by rw [varCode_def, Nat.pair]; simp; nlinarith
      have hcd : c = relCode 2 0 (Encodable.encode
          [varCode (2 * i.val + 1), varCode (2 * j.val + 1)]) := encode_memAtom i j
      rw [hcd]
      exact ⟨lt_trans hi1 (lt_relCode_of_mem (by simp)), lt_trans hj1 (lt_relCode_of_mem (by simp))⟩
    refine ⟨mem_evalFinOrd_of_lt (Nat.lt_succ_self c), encodeTuple_isFunction M xs,
      hbc.elim (fun h ↦ Or.inl ((realize_isNatConst_iff 0 _).2 h))
        (fun h ↦ Or.inr ((realize_isNatConst_iff 1 _).2 h)),
      Or.inr (Or.inr (Or.inl ⟨evalFinOrd M i.val, evalFinOrd M j.val,
        mem_evalFinOrd_of_lt hij_lt.1, mem_evalFinOrd_of_lt hij_lt.2,
        isMemCode_evalFinOrd i j hA hle, ?_⟩))⟩
    simp only [realize_isNatConst_iff, hasPair_encodeTuple_iff]
    refine ⟨fun hb1 ↦ ⟨xs i, hxs i, xs j, hxs j, rfl, rfl, ?_⟩,
      fun ⟨u, _, v, _, hu, hv, huv⟩ ↦ ?_⟩
    · dsimp only [b] at hb1; split_ifs at hb1 with h
      · exact h
      · exact absurd hb1 evalFinOrd_eq_zero_or_one_inj
    · dsimp only [b]; subst hu; subst hv; exact ite_eq_left huv
  | @imp k φ₁ φ₂ h₁ h₂ ih₁ ih₂ =>
    intro hle xs hxs
    set c₁ := encodeBoundedFormula φ₁; set c₂ := encodeBoundedFormula φ₂
    set c := encodeBoundedFormula (φ₁.imp φ₂)
    have hc_eq : c = impCode c₁ c₂ := encodeBoundedFormula_imp φ₁ φ₂
    have hlt₁ : c₁ < c := hc_eq ▸ lt_impCode_left c₁ c₂
    have hlt₂ : c₂ < c := hc_eq ▸ lt_impCode_right c₁ c₂
    obtain ⟨T₁, b₁, hT₁, hb₁, hq₁⟩ := ih₁ (le_trans (le_of_lt hlt₁) hle) xs hxs
    obtain ⟨T₂, b₂, hT₂, hb₂, hq₂⟩ := ih₂ (le_trans (le_of_lt hlt₂) hle) xs hxs
    obtain ⟨N₁, hN₁⟩ : ∃ N₁, c = N₁ + 1 := ⟨c - 1, by omega⟩
    have hsub₁ : ∀ x, memM x (evalFinOrd M (c₁ + 1)) → memM x (evalFinOrd M c) := fun x hx ↦ by
      obtain ⟨n, hn, rfl⟩ := (mem_evalFinOrd_iff M x (c₁ + 1)).1 hx
      exact mem_evalFinOrd_of_lt (by omega)
    have hsub₂ : ∀ x, memM x (evalFinOrd M (c₂ + 1)) → memM x (evalFinOrd M c) := fun x hx ↦ by
      obtain ⟨n, hn, rfl⟩ := (mem_evalFinOrd_iff M x (c₂ + 1)).1 hx
      exact mem_evalFinOrd_of_lt (by omega)
    obtain ⟨B₁₂, hB₁₂⟩ := kp_upair T₁ T₂; obtain ⟨U₁₂, hU₁₂⟩ := kp_union B₁₂
    have hU₁₂_sat : isSatTableFormula.Realize Empty.elim ![m, A, evalFinOrd M c, U₁₂] := hN₁ ▸
      isSatTableFormula_union (N := N₁) (fun T hTB ↦ (hB₁₂ T).1 hTB |>.elim
        (fun h ↦ h ▸ hN₁ ▸ isSatTableFormula_mono_cb hsub₁ hT₁)
        (fun h ↦ h ▸ hN₁ ▸ isSatTableFormula_mono_cb hsub₂ hT₂)) hU₁₂
    let b := by
      classical exact if b₁ = evalFinOrd M 0 ∨ b₂ = evalFinOrd M 1 then
        evalFinOrd M 1 else evalFinOrd M 0
    obtain ⟨q₀, hq₀⟩ := kp_quad (evalFinOrd M c) (evalFinOrd M k) (encodeTuple M xs) b
    obtain ⟨S₀, hS₀⟩ := kp_upair q₀ q₀; obtain ⟨T, hT⟩ := kp_binUnion U₁₂ S₀
    have hT_mem : ∀ q, memM q T ↔ memM q U₁₂ ∨ q = q₀ := fun q ↦
      (hT q).trans (or_congr_right (hS₀ q |>.trans ⟨fun h ↦ h.elim id id, Or.inl⟩))
    have hmono₁ : ∀ {d : M}, hasQuadPairFormula.Realize Empty.elim
        ![T₁, evalFinOrd M c₁, evalFinOrd M k, encodeTuple M xs, d] →
        hasQuadPairFormula.Realize Empty.elim
          ![T, evalFinOrd M c₁, evalFinOrd M k, encodeTuple M xs, d] := fun h ↦ by
      obtain ⟨p, hp, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 h
      exact (realize_hasQuadPairFormula_iff _ _ _ _ _).2
        ⟨p, (hT_mem p).2 (Or.inl ((hU₁₂ p).2 ⟨T₁, (hB₁₂ T₁).2 (Or.inl rfl), hp⟩)), hpq⟩
    have hmono₂ : ∀ {d : M}, hasQuadPairFormula.Realize Empty.elim
        ![T₂, evalFinOrd M c₂, evalFinOrd M k, encodeTuple M xs, d] →
        hasQuadPairFormula.Realize Empty.elim
          ![T, evalFinOrd M c₂, evalFinOrd M k, encodeTuple M xs, d] := fun h ↦ by
      obtain ⟨p, hp, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 h
      exact (realize_hasQuadPairFormula_iff _ _ _ _ _).2
        ⟨p, (hT_mem p).2 (Or.inl ((hU₁₂ p).2 ⟨T₂, (hB₁₂ T₂).2 (Or.inr rfl), hp⟩)), hpq⟩
    have hbc : b = evalFinOrd M 0 ∨ b = evalFinOrd M 1 := by
      dsimp only [b]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    refine ⟨T, b, ?_, hbc, (realize_hasQuadPairFormula_iff _ _ _ _ _).2
      ⟨q₀, (hT_mem q₀).2 (Or.inr rfl), hq₀⟩⟩
    refine isSatTableFormula_insert_max hU₁₂_sat hq₀ hT_mem
      ⟨mem_evalFinOrd_of_lt (Nat.lt_succ_self c),
      encodeTuple_isFunction M xs, hbc.elim (fun h ↦ Or.inl ((realize_isNatConst_iff 0 _).2 h))
        (fun h ↦ Or.inr ((realize_isNatConst_iff 1 _).2 h)), Or.inl ?_⟩
    have h3_lt : 3 < c := hc_eq ▸ (lt_impCode_body c₁ c₂).2
    refine ⟨evalFinOrd M c₁, evalFinOrd M c₂, evalFinOrd M 0, evalFinOrd M 1,
      mem_evalFinOrd_of_lt hlt₁, mem_evalFinOrd_of_lt hlt₂,
      mem_evalFinOrd_of_lt (by omega), mem_evalFinOrd_of_lt (by omega),
      isImpCode_evalFinOrd hA (hc_eq ▸ hle),
      (realize_isNatConst_iff 0 _).2 rfl, (realize_isNatConst_iff 1 _).2 rfl,
      hb₁.elim (fun h ↦ Or.inl (hmono₁ (h ▸ hq₁))) (fun h ↦ Or.inr (hmono₁ (h ▸ hq₁))),
      hb₂.elim (fun h ↦ Or.inl (hmono₂ (h ▸ hq₂))) (fun h ↦ Or.inr (hmono₂ (h ▸ hq₂))), ⟨?_, ?_⟩⟩
    · intro hb1; have hcond : b₁ = evalFinOrd M 0 ∨ b₂ = evalFinOrd M 1 := by
        dsimp only [b] at hb1; split_ifs at hb1 with hc
        · exact hc
        · exact absurd hb1 evalFinOrd_eq_zero_or_one_inj
      exact hcond.elim (fun h ↦ Or.inl (hmono₁ (h ▸ hq₁))) (fun h ↦ Or.inr (hmono₂ (h ▸ hq₂)))
    · rintro (h0 | h1)
      · obtain ⟨p, hpT, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 h0
        have hpU : memM p U₁₂ := (hT_mem p).1 hpT |>.resolve_right fun hpq0 ↦
          absurd (evalFinOrd_inj M (quad_inj (hpq0 ▸ hpq) hq₀).1) (by omega)
        obtain ⟨T', hT'B, hpT'⟩ := (hU₁₂ p).1 hpU
        have hsat' : isSatTableFormula.Realize Empty.elim ![m, A, evalFinOrd M c, T'] :=
          (hB₁₂ T').1 hT'B |>.elim (· ▸ isSatTableFormula_mono_cb hsub₁ hT₁)
            (· ▸ isSatTableFormula_mono_cb hsub₂ hT₂)
        have hb0 := satSet_table_unique hsat' (isSatTableFormula_mono_cb hsub₁ hT₁) c₁
          (evalFinOrd M k) (encodeTuple M xs) (evalFinOrd M 0) b₁
          ((realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨p, hpT', hpq⟩) hq₁
        dsimp only [b]; exact ite_eq_left (Or.inl hb0.symm)
      · obtain ⟨p, hpT, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 h1
        have hpU : memM p U₁₂ := (hT_mem p).1 hpT |>.resolve_right fun hpq0 ↦
          absurd (evalFinOrd_inj M (quad_inj (hpq0 ▸ hpq) hq₀).1) (by omega)
        obtain ⟨T', hT'B, hpT'⟩ := (hU₁₂ p).1 hpU
        have hsat' : isSatTableFormula.Realize Empty.elim ![m, A, evalFinOrd M c, T'] :=
          (hB₁₂ T').1 hT'B |>.elim (· ▸ isSatTableFormula_mono_cb hsub₁ hT₁)
            (· ▸ isSatTableFormula_mono_cb hsub₂ hT₂)
        have hb1 := satSet_table_unique hsat' (isSatTableFormula_mono_cb hsub₂ hT₂) c₂
          (evalFinOrd M k) (encodeTuple M xs) (evalFinOrd M 1) b₂
          ((realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨p, hpT', hpq⟩) hq₂
        dsimp only [b]; exact ite_eq_left (Or.inr hb1.symm)
  | @bdAllMem k t ψ hψ ih =>
    intro hle xs hxs
    obtain ⟨j, rfl⟩ := setTheory_term_eq_var t
    set c₀ := encodeBoundedFormula ψ; set c := encodeBoundedFormula (bdAllMem (&j) ψ)
    have hcode : c = allCode (impCode (relCode 2 0 (Encodable.encode
        [varCode (2 * k + 1), varCode (2 * j.val + 1)])) c₀) := encode_bdAllAtom j ψ
    have hlt_c0 : c₀ < c := hcode ▸ (lt_impCode_right _ c₀).trans (lt_allCode _)
    obtain ⟨N₁, hN₁⟩ : ∃ N₁, c = N₁ + 1 := ⟨c - 1, by omega⟩
    have hsub0 : ∀ x, memM x (evalFinOrd M (c₀ + 1)) → memM x (evalFinOrd M (N₁ + 1)) :=
      fun x hx ↦ by
        obtain ⟨n, hn, rfl⟩ := (mem_evalFinOrd_iff M x (c₀ + 1)).1 hx
        exact mem_evalFinOrd_of_lt (by omega)
    let p : Fin 9 → M := ![m, A, evalFinOrd M c, evalFinOrd M c₀, evalFinOrd M (k + 1),
      encodeTuple M xs, evalFinOrd M k, evalFinOrd M 0, evalFinOrd M 1]
    let colF : Language.setTheory.BoundedFormula Empty 12 :=
      isSatTableFormula.substBound ![&0, &1, &2, &11] ⊓
      existsQuadMem (&11) ((&12 =' &3) ⊓ (&13 =' &4) ⊓
        isExtendEnvFormula.substBound ![&5, &6, &10, &14] ⊓ ((&15 =' &7) ⊔ (&15 =' &8)))
    have hcolF : colF.IsLevyDelta0 :=
      (isLevyDelta0_substBound isLevyDelta0_isSatTableFormula _).inf
        (isLevyDelta0_existsQuadMem _
          ((((IsLevyDelta0.equal _ _).inf (.equal _ _)).inf
            (isLevyDelta0_substBound isLevyDelta0_isExtendEnvFormula _)).inf
            ((IsLevyDelta0.equal _ _).sup (.equal _ _))))
    have hsnoc_mem : ∀ x : M, memM x (xs j) → ∀ i : Fin (k + 1), memM (snocM xs x i) m := by
      intro x hxm i; refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simpa using (realize_isTransitiveFormula_iff m).1 hm (xs j) x (hxs j) hxm
      · simpa [Fin.snoc_castSucc] using hxs r
    obtain ⟨B, hB⟩ := kp_coll hcolF p (xs j) fun x hx ↦ by
      obtain ⟨Tx, bx, hTx, hbx, hqx⟩ :=
        ih (le_trans (le_of_lt hlt_c0) hle) (Fin.snoc xs x) (hsnoc_mem x hx)
      obtain ⟨qx, hqxT, hqqx⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hqx
      refine ⟨Tx, ?_⟩
      simp only [colF, BoundedFormula.realize_inf, realize_subst4, realize_existsQuadMem_iff,
        BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_bvar_M,
        fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
        dite_true, dite_false, vec_mk_zero, vec_mk_succ, and_assoc, p]
      exact ⟨isSatTableFormula_mono_cb (hN₁ ▸ hsub0) hTx, qx, evalFinOrd M c₀, evalFinOrd M (k + 1),
        encodeTuple M (Fin.snoc xs x), bx, hqxT, hqqx, rfl, rfl,
        (isExtendEnvFormula_encodeTuple_iff xs x _).2 rfl, hbx⟩
    obtain ⟨B', hB'⟩ := kp_sep
      (isLevyDelta0_substBound isLevyDelta0_isSatTableFormula ![&0, &1, &2, &4])
      ![m, A, evalFinOrd M c] B
    obtain ⟨U, hU⟩ := kp_union B'
    have hB'_sat : ∀ T' : M, memM T' B' →
        isSatTableFormula.Realize Empty.elim ![m, A, evalFinOrd M (N₁ + 1), T'] := fun T' hT' ↦ by
      have h := ((hB' T').1 hT').2
      simp only [realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
        vec_mk_zero, vec_mk_succ] at h
      exact hN₁ ▸ h
    have hU_sat : isSatTableFormula.Realize Empty.elim ![m, A, evalFinOrd M c, U] :=
      hN₁ ▸ isSatTableFormula_union hB'_sat hU
    have htotU : ∀ x : M, memM x (xs j) → ∃ qx cq kq eq bq : M, memM qx U ∧
        isQuadFormula.Realize Empty.elim ![cq, kq, eq, bq, qx] ∧
        cq = evalFinOrd M c₀ ∧ kq = evalFinOrd M (k + 1) ∧
        isExtendEnvFormula.Realize Empty.elim ![encodeTuple M xs, evalFinOrd M k, x, eq] ∧
        (bq = evalFinOrd M 0 ∨ bq = evalFinOrd M 1) := fun x hx ↦ by
      obtain ⟨Tx, hTxB, hcol⟩ := hB x hx
      simp only [colF, BoundedFormula.realize_inf, realize_subst4, realize_existsQuadMem_iff,
        BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_bvar_M,
        fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
        dite_true, dite_false, vec_mk_zero, vec_mk_succ, and_assoc, p] at hcol
      obtain ⟨hTx_sat, qx, cq, kq, eq, bq, hqx, hqq, hcq, hkq, hext, hbq⟩ := hcol
      subst hcq; subst hkq
      have hTxB' : memM Tx B' := (hB' Tx).2 ⟨hTxB, by
        simp only [realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
          vec_mk_zero, vec_mk_succ]; exact hTx_sat⟩
      exact ⟨qx, evalFinOrd M c₀, evalFinOrd M (k + 1), eq, bq, (hU qx).2 ⟨Tx, hTxB', hqx⟩,
        hqq, rfl, rfl, hext, hbq⟩
    let cond : Prop := ∀ x : M, memM x (xs j) → ∃ qx cq kq eq bq : M, memM qx U ∧
      isQuadFormula.Realize Empty.elim ![cq, kq, eq, bq, qx] ∧
      cq = evalFinOrd M c₀ ∧ kq = evalFinOrd M (k + 1) ∧
      isExtendEnvFormula.Realize Empty.elim ![encodeTuple M xs, evalFinOrd M k, x, eq] ∧
      bq = evalFinOrd M 1
    let b := by classical exact if cond then evalFinOrd M 1 else evalFinOrd M 0
    obtain ⟨q₀, hq₀⟩ := kp_quad (evalFinOrd M c) (evalFinOrd M k) (encodeTuple M xs) b
    obtain ⟨S₀, hS₀⟩ := kp_upair q₀ q₀; obtain ⟨T, hT⟩ := kp_binUnion U S₀
    have hT_mem : ∀ q, memM q T ↔ memM q U ∨ q = q₀ := fun q ↦
      (hT q).trans (or_congr_right (hS₀ q |>.trans ⟨fun h ↦ h.elim id id, Or.inl⟩))
    have hbc : b = evalFinOrd M 0 ∨ b = evalFinOrd M 1 := by
      dsimp only [b]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    refine ⟨T, b, ?_, hbc, (realize_hasQuadPairFormula_iff _ _ _ _ _).2
      ⟨q₀, (hT_mem q₀).2 (Or.inr rfl), hq₀⟩⟩
    refine isSatTableFormula_insert_max hU_sat hq₀ hT_mem
      ⟨mem_evalFinOrd_of_lt (Nat.lt_succ_self c),
      encodeTuple_isFunction M xs, hbc.elim (fun h ↦ Or.inl ((realize_isNatConst_iff 0 _).2 h))
        (fun h ↦ Or.inr ((realize_isNatConst_iff 1 _).2 h)), Or.inr ?_⟩
    have hj_lt : j.val < c := by
      have hj1 : j.val < varCode (2 * j.val + 1) := by
        rw [varCode_def, Nat.pair]; simp; nlinarith
      rw [hcode]
      exact lt_trans (lt_trans hj1 (lt_relCode_of_mem (by simp)))
        ((lt_impCode_left _ c₀).trans (lt_allCode _))
    have hk_lt : k + 1 < c := by
      have hk1 : k + 1 ≤ varCode (2 * k + 1) := by
        rw [varCode_def, Nat.pair]; simp; nlinarith
      rw [hcode]
      exact lt_trans (lt_of_le_of_lt hk1 (lt_relCode_of_mem (by simp)))
        ((lt_impCode_left _ c₀).trans (lt_allCode _))
    refine ⟨evalFinOrd M j.val, evalFinOrd M c₀, evalFinOrd M 0, evalFinOrd M 1,
      evalFinOrd M (k + 1), xs j, mem_evalFinOrd_of_lt hj_lt, mem_evalFinOrd_of_lt hlt_c0,
      mem_evalFinOrd_of_lt (by omega), mem_evalFinOrd_of_lt (by omega),
      mem_evalFinOrd_of_lt hk_lt, hxs j,
      isBdAllCode_evalFinOrd j ψ hA (by simpa [c] using hle),
      (realize_isNatConst_iff 0 _).2 rfl, (realize_isNatConst_iff 1 _).2 rfl,
      evalFinOrd_succ_spec M k, (hasPair_encodeTuple_iff M xs j (xs j)).2 rfl,
      fun x hx ↦ let ⟨qx, cq, kq, eq, bq, hqx, hqq, hcq, hkq, hext, hbq⟩ := htotU x hx
        ⟨qx, cq, kq, eq, bq, (hT_mem qx).2 (Or.inl hqx), hqq, hcq, hkq, hext, hbq⟩, ⟨?_, ?_⟩⟩
    · intro hb1 x hx
      have hc : cond := by
        dsimp only [b] at hb1; split_ifs at hb1 with hc
        · exact hc
        · exact absurd hb1 evalFinOrd_eq_zero_or_one_inj
      obtain ⟨qx, cq, kq, eq, bq, hqx, hqq, hcq, hkq, hext, hbq⟩ := hc x hx
      exact ⟨qx, cq, kq, eq, bq, (hT_mem qx).2 (Or.inl hqx), hqq, hcq, hkq, hext, hbq⟩
    · intro hall
      have hc : cond := fun x hx ↦ by
        obtain ⟨qx, cq, kq, eq, bq, hqxT, hqq, hcq, hkq, hext, hbq⟩ := hall x hx
        rcases (hT_mem qx).1 hqxT with hqxU | rfl
        · exact ⟨qx, cq, kq, eq, bq, hqxU, hqq, hcq, hkq, hext, hbq⟩
        · obtain ⟨hec, _⟩ := quad_inj hqq hq₀
          exact absurd (evalFinOrd_inj M (hcq.symm.trans hec)) (by omega)
      dsimp only [b]; exact ite_eq_left hc

/-- Internal $\Delta_0^{\mathrm{Levy}}$-satisfaction predicate `satSetFormula(m, c, k, e)` over
a transitive set `m`; proved `IsLevySigma 1` by `isLevySigma_satSetFormula`. -/
def satSetFormula : Language.setTheory.BoundedFormula Empty 4 :=
  ∃' ∃' ∃' ∃' ((isNatConst 1).substBound ![&7] ⊓ isSatTableFormula.substBound ![&0, &4, &5, &6] ⊓
    hasQuadPairFormula.substBound ![&6, &1, &2, &3, &7])

theorem isLevySigma_satSetFormula : satSetFormula.IsLevySigma 1 :=
  .ex (.ex (.ex (IsLevySigma.ex (n := 0)
    ((((isLevyDelta0_substBound (isLevyDelta0_isNatConst 1) _).inf
      (isLevyDelta0_substBound isLevyDelta0_isSatTableFormula _)).inf
      (isLevyDelta0_substBound isLevyDelta0_hasQuadPairFormula _)).isLevySigma 1))))

@[simp, grind =] theorem realize_satSetFormula_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {m : M} (hm : isTransitiveFormula.Realize Empty.elim ![m])
    {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty k} (hφ : φ.IsLevyDelta0)
    (xs : Fin k → M) (hxs : ∀ i : Fin k, Structure.RelMap Language.setTheory.memSymb ![xs i, m]) :
    satSetFormula.Realize Empty.elim
        ![m, evalFinOrd M (encodeBoundedFormula φ), evalFinOrd M k, encodeTuple M xs] ↔
      φ.Realize Empty.elim xs := by
  simp only [satSetFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
    realize_subst4, realize_subst5, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, vec_mk_zero, vec_mk_succ]
  refine ⟨fun ⟨A, cb, T, one, ⟨hone, hT⟩, hq⟩ ↦ ?_, fun hφx ↦ ?_⟩
  · obtain rfl := (realize_isNatConst_iff 1 one).1 hone
    exact (satSet_sound hm hT hφ xs hxs _ hq).1 rfl
  · obtain ⟨A, hA⟩ := exists_arithTableSet M (encodeBoundedFormula φ)
    obtain ⟨T, b, hT, _, hq⟩ := satSet_exists hm hA hφ le_rfl xs hxs
    obtain rfl : b = evalFinOrd M 1 := (satSet_sound hm hT hφ xs hxs b hq).2 hφx
    exact ⟨A, evalFinOrd M (encodeBoundedFormula φ + 1), T, evalFinOrd M 1,
      ⟨(realize_isNatConst_iff 1 _).2 rfl, hT⟩, hq⟩

/-- Bounded predicate asserting every pair value in environment `e` belongs to `m`,
`IsLevyDelta0`. -/
def ranInSetFormula : Language.setTheory.BoundedFormula Empty 2 :=
  bdAllMem (&0) (bdExMem (&2) (bdExMem (&3) (bdExMem (&2) (bdExMem (&5)
    (isKuratowskiPairFormula.substBound ![&4, &6, &2] ⊓ memFormula (&6) (&1))))))

theorem isLevyDelta0_ranInSetFormula : ranInSetFormula.IsLevyDelta0 :=
  .bdAllMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
    ((isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _).inf
      (isLevyDelta0_memFormula _ _))))))

private lemma realize_ranInSetFormula_encodeTuple_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {k : ℕ} (xs : Fin k → M) (m : M) :
    ranInSetFormula.Realize Empty.elim ![encodeTuple M xs, m] ↔
      ∀ i : Fin k, memM (xs i) m := by
  simp only [ranInSetFormula, realize_bdAllMem, realize_bdExMem, BoundedFormula.realize_inf,
    realize_subst3, realize_memFormula, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ]
  refine ⟨fun h i ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨p, hkp⟩ := kp_kuratowskiPair (evalFinOrd M i.val) (xs i)
    obtain ⟨_, _, _, _, _, _, _, _, hkp', hvm⟩ := h p ((mem_encodeTuple_iff M xs p).2 ⟨i, hkp⟩)
    obtain ⟨_, rfl⟩ := kuratowskiPair_inj hkp hkp'; exact hvm
  · obtain ⟨i, hkp⟩ := (mem_encodeTuple_iff M xs p).1 hp
    obtain ⟨u₁, u₂, hu₁, hu₂, hp'⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp
    exact ⟨u₁, (hp' u₁).2 (Or.inl rfl), evalFinOrd M i.val, (hu₁ _).2 rfl,
      u₂, (hp' u₂).2 (Or.inr rfl), xs i, (hu₂ _).2 (Or.inr rfl), hkp, h i⟩

/-- Absolute $\Delta_0^{\mathrm{Levy}}$-satisfaction predicate `satSetAtTransFormula(c, k, e)`
quantifying over a transitive superset `m`, `IsLevySigma 1`. -/
def satSetAtTransFormula : Language.setTheory.BoundedFormula Empty 3 :=
  ∃' (isTransitiveFormula.substBound ![&3] ⊓ ranInSetFormula.substBound ![&2, &3] ⊓
    satSetFormula.substBound ![&3, &0, &1, &2])

theorem isLevySigma_satSetAtTransFormula : satSetAtTransFormula.IsLevySigma 1 :=
  .ex (((isLevyDelta0_substBound isLevyDelta0_isTransitiveFormula _).inf
    (isLevyDelta0_substBound isLevyDelta0_ranInSetFormula _)).isLevySigma 1 |>.inf
    (isLevySigma_substBound isLevySigma_satSetFormula _))

@[simp, grind =] theorem realize_satSetAtTransFormula_iff
    {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory] {k : ℕ}
    {φ : Language.setTheory.BoundedFormula Empty k} (hφ : φ.IsLevyDelta0) (xs : Fin k → M) :
    satSetAtTransFormula.Realize Empty.elim
        ![evalFinOrd M (encodeBoundedFormula φ), evalFinOrd M k, encodeTuple M xs] ↔
      φ.Realize Empty.elim xs := by
  simp only [satSetAtTransFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst1, realize_subst2, realize_subst4, realize_bvar_M, fin_snoc_eq_ite,
    Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
    vec_mk_zero, vec_mk_succ]
  refine ⟨fun ⟨m, ⟨hm, hran⟩, hsat⟩ ↦ ?_, fun hφx ↦ ?_⟩
  · have hxs := (realize_ranInSetFormula_encodeTuple_iff xs m).1 hran
    exact (realize_satSetFormula_iff hm hφ xs hxs).1 hsat
  · obtain ⟨m, hm, hxs⟩ := exists_isTransitive_superset_tuple M xs
    exact ⟨m, ⟨hm, (realize_ranInSetFormula_encodeTuple_iff xs m).2 hxs⟩,
      (realize_satSetFormula_iff hm hφ xs hxs).2 hφx⟩

end InternalSetSatisfaction

end FirstOrder.SetTheory

end
