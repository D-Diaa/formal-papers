module

public import PaperLib.ModelTheory.SequentialTheory.KripkePlatekSat
public import PaperLib.ModelTheory.SequentialTheory.HierarchyCoding

import TauCeti.ModelTheory.Semantics

/-!
# Definable $\Sigma_n^{\mathrm{Levy}}$ Partial Truth Predicates in $\mathsf{KP}$

This module constructs uniform definable partial satisfaction and truth predicates for the Lévy
hierarchy (`FirstOrder.Language.BoundedFormula.IsLevySigma`) inside models of
`FirstOrder.SetTheory.kripkePlatekTheory`:

1. **Computable Lévy-complexity and negation-code formulas**: `isLevySigmaCodeFormula`,
   `isLevyPiCodeFormula`, and `negCodeFormula` over `evalFinOrd`.
2. **Uniform $\Sigma_n^{\mathrm{Levy}}$ partial satisfaction (`levySatSigmaFormula`)**:
   built inductively from `satSetAtTransFormula` (`n = 0`) using finite witness tables
   `isLevyWitnessTableFormula` for `Σ_{n+1}` / `Π_{n+1}` Boolean and universal-quantifier
   decompositions (`realize_levySatSigmaFormula_iff`).
3. **Uniform $\Sigma_n^{\mathrm{Levy}}$ partial truth (`levyTrueFormula`)**:
   satisfies `finOrdinalInterp.IsExtensional` (`isExtensional_levyTrueFormula`) and the
   biconditional `σ ⇔ finOrdinalInterp.atNumeral (levyTrueFormula n) (encodeSentence σ)` in
   every model and extension of `kripkePlatekTheory` (`models_iff_atNumeral_levyTrueFormula`,
   `entails_iff_atNumeral_levyTrueFormula`), together with `[Nontrivial]` positive and negative
   witnesses in $V_\omega = H_{\aleph_0}$.

## Main declarations

- `FirstOrder.SetTheory.isLevySigmaCodeFormula`, `FirstOrder.SetTheory.isLevyPiCodeFormula`,
  `FirstOrder.SetTheory.negCodeFormula`: finite-ordinal representability of Lévy depth and
  negation coding.
- `FirstOrder.SetTheory.levySatSigmaFormula`,
  `FirstOrder.SetTheory.realize_levySatSigmaFormula_iff`:
  uniform $\Sigma_n^{\mathrm{Levy}}$ partial satisfaction in $\mathsf{KP}$.
- `FirstOrder.SetTheory.levyTrueFormula`, `FirstOrder.SetTheory.realize_levyTrueFormula_iff`,
  `FirstOrder.SetTheory.realize_atNumeral_finOrdinalInterp_iff`,
  `FirstOrder.SetTheory.isExtensional_levyTrueFormula`,
  `FirstOrder.SetTheory.models_iff_atNumeral_levyTrueFormula`,
  `FirstOrder.SetTheory.entails_iff_atNumeral_levyTrueFormula`:
  uniform $\Sigma_n^{\mathrm{Levy}}$ partial truth predicate for
  $\Sigma_n^{\mathrm{Levy}}$-sentences in $\mathsf{KP}$.
-/

@[expose] public section

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula

section TruthHelpers

private abbrev memM {M : Type*} [Language.setTheory.Structure M] (x y : M) : Prop :=
  Structure.RelMap Language.setTheory.memSymb ![x, y]

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_eq_ite {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) xs a i = if h : i.1 < n then xs ⟨i.1, h⟩ else a :=
  Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc, j.isLt]) i

private lemma vec_mk_zero {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (h : 0 < n + 1) :
    Matrix.vecCons a v ⟨0, h⟩ = a := rfl

private lemma vec_mk_succ {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) {i : ℕ}
    (h : i + 1 < n + 1) : Matrix.vecCons a v ⟨i + 1, h⟩ = v ⟨i, Nat.lt_of_succ_lt_succ h⟩ := rfl

private lemma vec_eval8 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) :
    (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] 0 = a₀) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] 1 = a₁) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] 2 = a₂) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] 3 = a₃) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] 4 = a₄) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] 5 = a₅) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] 6 = a₆) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] 7 = a₇) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

private lemma evalFinOrd_eq_zero_or_one_inj {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] : evalFinOrd M 0 ≠ evalFinOrd M 1 :=
  fun h ↦ by have := evalFinOrd_inj M h; omega

private lemma encodeTuple_empty_eq_evalFinOrd_zero (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] :
    encodeTuple M (default : Fin 0 → M) = evalFinOrd M 0 := by
  refine kp_ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ absurd hp (evalFinOrd_zero_empty M p)⟩
  obtain ⟨i, _⟩ := (mem_encodeTuple_iff M (default : Fin 0 → M) p).1 hp
  exact Fin.elim0 i

private lemma isLevyPi_of_isLevySigma_all {k n : ℕ}
    {ψ : Language.setTheory.BoundedFormula Empty (k + 1)}
    (hψ : ψ.all.IsLevySigma (n + 1)) :
    ψ.all.IsLevySigma n ∨ ψ.all.IsLevyPi n := by
  by_cases h : ψ.all.IsLevyDelta0
  · exact Or.inl (h.isLevySigma n)
  · refine Or.inr ?_
    rw [BoundedFormula.isLevySigma_iff, BoundedFormula.levySigmaDepth_all_of_not h] at hψ
    rw [BoundedFormula.isLevyPi_iff, BoundedFormula.levyPiDepth_all_of_not h]
    omega

private lemma isLevyPi_of_all {k m : ℕ} {ψ : Language.setTheory.BoundedFormula Empty (k + 1)}
    (hψ : ψ.all.IsLevyPi m) : ψ.IsLevyPi m := by
  by_cases h : ψ.all.IsLevyDelta0
  · generalize hθ : ψ.all = θ at h
    cases h with
    | falsum | equal _ _ | rel _ _ | imp _ _ => cases hθ
    | @bdAllMem _ t θ' hθ' =>
      rw [bdAllMem_def, BoundedFormula.all.injEq] at hθ
      subst hθ
      exact (IsLevyDelta0.imp (.rel _ _) hθ').isLevyPi m
  · rw [BoundedFormula.isLevyPi_iff, BoundedFormula.levyPiDepth_all_of_not h] at hψ
    rw [BoundedFormula.isLevyPi_iff]
    omega

end TruthHelpers

/-! ### 4. Uniform $\Sigma_n^{\mathrm{Levy}}$ Partial Truth Predicates in $\mathsf{KP}$ -/

section LevyPartialTruth

/-- Computability of `(k, c)` coding a $\Sigma_n^{\mathrm{Levy}}$-formula in
`Language.setTheory`. -/
theorem computablePred_isLevySigmaCode (n : ℕ) :
    ComputablePred (fun p : ℕ × ℕ ↦
      isBoundedFormulaCode Language.setTheory p.1 p.2 ∧ levySigmaDepthCode p.1 p.2 ≤ n) := by
  classical
  have hvalid := computablePred_isBoundedFormulaCode Language.setTheory
  have hle : Computable (fun p : ℕ × ℕ ↦ decide (levySigmaDepthCode p.1 p.2 ≤ n)) :=
    (Primrec.nat_le.decide.comp (Primrec.fst.comp primrec₂_levyDepthCode)
      (Primrec.const n)).to_comp
  exact Computable.computablePred
    ((Primrec.and.to_comp.comp hvalid.decide hle).of_eq fun p ↦ by simp)

/-- Computability of `(k, c)` coding a $\Pi_n^{\mathrm{Levy}}$-formula in `Language.setTheory`. -/
theorem computablePred_isLevyPiCode (n : ℕ) :
    ComputablePred (fun p : ℕ × ℕ ↦
      isBoundedFormulaCode Language.setTheory p.1 p.2 ∧ levyPiDepthCode p.1 p.2 ≤ n) := by
  classical
  have hvalid := computablePred_isBoundedFormulaCode Language.setTheory
  have hle : Computable (fun p : ℕ × ℕ ↦ decide (levyPiDepthCode p.1 p.2 ≤ n)) :=
    (Primrec.nat_le.decide.comp (Primrec.snd.comp primrec₂_levyDepthCode)
      (Primrec.const n)).to_comp
  exact Computable.computablePred
    ((Primrec.and.to_comp.comp hvalid.decide hle).of_eq fun p ↦ by simp)

/-- Formula in `Language.setTheory` strongly representing `(k, c)` being the code of a
$\Sigma_n^{\mathrm{Levy}}$-formula in `k` free variables over `evalFinOrd`. -/
noncomputable def isLevySigmaCodeFormula (n : ℕ) : Language.setTheory.BoundedFormula Empty 2 :=
  repPred2 (computablePred_isLevySigmaCode n)

/-- Formula in `Language.setTheory` strongly representing `(k, c)` being the code of a
$\Pi_n^{\mathrm{Levy}}$-formula in `k` free variables over `evalFinOrd`. -/
noncomputable def isLevyPiCodeFormula (n : ℕ) : Language.setTheory.BoundedFormula Empty 2 :=
  repPred2 (computablePred_isLevyPiCode n)

/-- Formula in `Language.setTheory` strongly representing the syntactic negation-code function
`negCode` over `evalFinOrd`. -/
noncomputable def negCodeFormula : Language.setTheory.BoundedFormula Empty 2 :=
  repFun1 primrec_negCode.to_comp

theorem realize_isLevySigmaCodeFormula_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (n k c : ℕ) :
    (isLevySigmaCodeFormula n).Realize Empty.elim ![evalFinOrd M k, evalFinOrd M c] ↔
      ∃ φ : Language.setTheory.BoundedFormula Empty k,
        encodeBoundedFormula φ = c ∧ φ.IsLevySigma n := by
  rw [isLevySigmaCodeFormula, realize_repPred2_iff, isBoundedFormulaCode_iff]
  refine ⟨fun ⟨⟨φ, hφ⟩, hle⟩ ↦ ⟨φ, hφ, ?_⟩, fun ⟨φ, hφ, hsig⟩ ↦ ⟨⟨φ, hφ⟩, ?_⟩⟩
  · dsimp only at hφ hle; rwa [← hφ, levySigmaDepthCode_encodeBoundedFormula] at hle
  · dsimp only at hφ ⊢; rwa [← hφ, levySigmaDepthCode_encodeBoundedFormula]

theorem realize_isLevyPiCodeFormula_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (n k c : ℕ) :
    (isLevyPiCodeFormula n).Realize Empty.elim ![evalFinOrd M k, evalFinOrd M c] ↔
      ∃ φ : Language.setTheory.BoundedFormula Empty k,
        encodeBoundedFormula φ = c ∧ φ.IsLevyPi n := by
  rw [isLevyPiCodeFormula, realize_repPred2_iff, isBoundedFormulaCode_iff]
  refine ⟨fun ⟨⟨φ, hφ⟩, hle⟩ ↦ ⟨φ, hφ, ?_⟩, fun ⟨φ, hφ, hpi⟩ ↦ ⟨⟨φ, hφ⟩, ?_⟩⟩
  · dsimp only at hφ hle; rwa [← hφ, levyPiDepthCode_encodeBoundedFormula] at hle
  · dsimp only at hφ ⊢; rwa [← hφ, levyPiDepthCode_encodeBoundedFormula]

theorem realize_negCodeFormula_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (c : ℕ) (y : M) :
    negCodeFormula.Realize Empty.elim ![evalFinOrd M c, y] ↔ y = evalFinOrd M (negCode c) :=
  realize_repFun1_iff primrec_negCode.to_comp M c y

/-- Positive clause of `isLevyWitnessTableFormula`. -/
noncomputable def levyPosClause (n : ℕ)
    (sat : Language.setTheory.BoundedFormula Empty 3) :
    Language.setTheory.BoundedFormula Empty 8 :=
  (&7 =' &3) ⊓ (
    ((isLevySigmaCodeFormula n).substBound ![&5, &4] ⊓ sat.substBound ![&4, &5, &6]) ⊔
    ((isLevyPiCodeFormula n).substBound ![&5, &4] ⊓
      ∃' (negCodeFormula.substBound ![&4, &8] ⊓ ∼(sat.substBound ![&8, &5, &6]))) ⊔
    bdExMem (&4) (bdExMem (&4)
      (isImpCodeFormula.substBound ![&0, &4, &8, &9] ⊓
        (hasQuadPairFormula.substBound ![&1, &8, &5, &6, &2] ⊔
         hasQuadPairFormula.substBound ![&1, &9, &5, &6, &3]))))

/-- Negative clause of `isLevyWitnessTableFormula`. -/
noncomputable def levyNegClause (n : ℕ)
    (sat : Language.setTheory.BoundedFormula Empty 3) :
    Language.setTheory.BoundedFormula Empty 8 :=
  (&7 =' &2) ⊓ (
    ((isLevyPiCodeFormula n).substBound ![&5, &4] ⊓
      ∃' (negCodeFormula.substBound ![&4, &8] ⊓ sat.substBound ![&8, &5, &6])) ⊔
    ((isLevySigmaCodeFormula n).substBound ![&5, &4] ⊓ ∼(sat.substBound ![&4, &5, &6])) ⊔
    bdExMem (&4) (bdExMem (&4)
      (isImpCodeFormula.substBound ![&0, &4, &8, &9] ⊓
        hasQuadPairFormula.substBound ![&1, &8, &5, &6, &3] ⊓
        hasQuadPairFormula.substBound ![&1, &9, &5, &6, &2])) ⊔
    bdExMem (&4) (∃' (isSuccFormula.substBound ![&5, &9] ⊓
      isAllCodeFormula.substBound ![&0, &4, &8] ⊓
      ∃' ∃' (isExtendEnvFormula.substBound ![&6, &5, &10, &11] ⊓
        hasQuadPairFormula.substBound ![&1, &8, &9, &11, &2]))))

/-- Witness-table admissibility predicate `isLevyWitnessTableFormula n sat(A, W, zero, one)`
checking that every `(c', k', e', pol') ∈ W` is justified by a $\Sigma_n/\Pi_n$ oracle leaf via
`sat` or by `Σ_{n+1}` / `Π_{n+1}` implication/universal witness decomposition inside `W`. -/
noncomputable def isLevyWitnessTableFormula (n : ℕ)
    (sat : Language.setTheory.BoundedFormula Empty 3) :
    Language.setTheory.BoundedFormula Empty 4 :=
  forallQuadMem (&1) (levyPosClause n sat ⊔ levyNegClause n sat)

private lemma realize_levyPosClause_iff {M : Type*} [Language.setTheory.Structure M]
    (n : ℕ) (sat : Language.setTheory.BoundedFormula Empty 3)
    (A W zero one c' k' e' pol' : M) :
    (levyPosClause n sat).Realize Empty.elim ![A, W, zero, one, c', k', e', pol'] ↔
      pol' = one ∧
        (((isLevySigmaCodeFormula n).Realize Empty.elim ![k', c'] ∧
            sat.Realize Empty.elim ![c', k', e']) ∨
         ((isLevyPiCodeFormula n).Realize Empty.elim ![k', c'] ∧
            ∃ nc : M, negCodeFormula.Realize Empty.elim ![c', nc] ∧
              ¬ sat.Realize Empty.elim ![nc, k', e']) ∨
         (∃ c₁ c₂ : M, memM c₁ c' ∧ memM c₂ c' ∧
            isImpCodeFormula.Realize Empty.elim ![A, c', c₁, c₂] ∧
            (hasQuadPairFormula.Realize Empty.elim ![W, c₁, k', e', zero] ∨
             hasQuadPairFormula.Realize Empty.elim ![W, c₂, k', e', one]))) := by
  have ⟨_, _, _, v3, v4, v5, v6, v7⟩ := vec_eval8 A W zero one c' k' e' pol'
  simp only [levyPosClause, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    realize_bdExMem, realize_subst2, realize_subst3, realize_subst4, realize_subst5,
    realize_bvar_M, v3, v4, v5, v6, v7, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ,
    or_assoc]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rcases h with h | h | ⟨c₁, hc₁, c₂, hc₂, himp, hq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c₁, c₂, hc₁, hc₂, himp, hq⟩)
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rcases h with h | h | ⟨c₁, c₂, hc₁, hc₂, himp, hq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c₁, hc₁, c₂, hc₂, himp, hq⟩)

private lemma realize_levyNegClause_iff {M : Type*} [Language.setTheory.Structure M]
    (n : ℕ) (sat : Language.setTheory.BoundedFormula Empty 3)
    (A W zero one c' k' e' pol' : M) :
    (levyNegClause n sat).Realize Empty.elim ![A, W, zero, one, c', k', e', pol'] ↔
      pol' = zero ∧
        (((isLevyPiCodeFormula n).Realize Empty.elim ![k', c'] ∧
            ∃ nc : M, negCodeFormula.Realize Empty.elim ![c', nc] ∧
              sat.Realize Empty.elim ![nc, k', e']) ∨
         ((isLevySigmaCodeFormula n).Realize Empty.elim ![k', c'] ∧
            ¬ sat.Realize Empty.elim ![c', k', e']) ∨
         (∃ c₁ c₂ : M, memM c₁ c' ∧ memM c₂ c' ∧
            isImpCodeFormula.Realize Empty.elim ![A, c', c₁, c₂] ∧
            hasQuadPairFormula.Realize Empty.elim ![W, c₁, k', e', one] ∧
            hasQuadPairFormula.Realize Empty.elim ![W, c₂, k', e', zero]) ∨
         (∃ c₀ : M, memM c₀ c' ∧ ∃ s : M,
            isSuccFormula.Realize Empty.elim ![k', s] ∧
            isAllCodeFormula.Realize Empty.elim ![A, c', c₀] ∧
            ∃ x eq : M, isExtendEnvFormula.Realize Empty.elim ![e', k', x, eq] ∧
              hasQuadPairFormula.Realize Empty.elim ![W, c₀, s, eq, zero])) := by
  have ⟨_, _, v2, _, v4, v5, v6, v7⟩ := vec_eval8 A W zero one c' k' e' pol'
  simp only [levyNegClause, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    realize_bdExMem, realize_subst2, realize_subst3, realize_subst4, realize_subst5,
    realize_bvar_M, v2, v4, v5, v6, v7, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ,
    and_assoc, or_assoc]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rcases h with h | h | ⟨c₁, hc₁, c₂, hc₂, himp, hq₁, hq₂⟩ |
        ⟨c₀, hc₀, s, hs, hall, x, eq, hext, hq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨c₁, c₂, hc₁, hc₂, himp, hq₁, hq₂⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c₀, hc₀, s, hs, hall, x, eq, hext, hq⟩))
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rcases h with h | h | ⟨c₁, c₂, hc₁, hc₂, himp, hq₁, hq₂⟩ |
        ⟨c₀, hc₀, s, hs, hall, x, eq, hext, hq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨c₁, hc₁, c₂, hc₂, himp, hq₁, hq₂⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c₀, hc₀, s, hs, hall, x, eq, hext, hq⟩))

private lemma snoc4_vec4 {α : Type*} (A W zero one c' k' e' pol' : α) :
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![A, W, zero, one] c') k') e') pol' =
      ![A, W, zero, one, c', k', e', pol'] := by
  ext i; fin_cases i <;> rfl

private lemma realize_isLevyWitnessTableFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (n : ℕ) (sat : Language.setTheory.BoundedFormula Empty 3) (A W zero one : M) :
    (isLevyWitnessTableFormula n sat).Realize Empty.elim ![A, W, zero, one] ↔
      ∀ q c' k' e' pol' : M, memM q W →
        isQuadFormula.Realize Empty.elim ![c', k', e', pol', q] →
        (levyPosClause n sat).Realize Empty.elim ![A, W, zero, one, c', k', e', pol'] ∨
        (levyNegClause n sat).Realize Empty.elim ![A, W, zero, one, c', k', e', pol'] := by
  simp only [isLevyWitnessTableFormula, realize_forallQuadMem_iff, snoc4_vec4,
    BoundedFormula.realize_sup, realize_bvar_M]
  rfl

private lemma levyWitnessClause_mono {M : Type*} [Language.setTheory.Structure M]
    {n : ℕ} {sat : Language.setTheory.BoundedFormula Empty 3}
    {A W₁ W₂ zero one c' k' e' pol' : M}
    (hsub : ∀ q : M, memM q W₁ → memM q W₂)
    (h : (levyPosClause n sat).Realize Empty.elim ![A, W₁, zero, one, c', k', e', pol'] ∨
      (levyNegClause n sat).Realize Empty.elim ![A, W₁, zero, one, c', k', e', pol']) :
    (levyPosClause n sat).Realize Empty.elim ![A, W₂, zero, one, c', k', e', pol'] ∨
      (levyNegClause n sat).Realize Empty.elim ![A, W₂, zero, one, c', k', e', pol'] := by
  have hmono : ∀ {a b c d : M}, hasQuadPairFormula.Realize Empty.elim ![W₁, a, b, c, d] →
      hasQuadPairFormula.Realize Empty.elim ![W₂, a, b, c, d] := fun hq ↦ by
    obtain ⟨p, hp₁, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hq
    exact (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨p, hsub p hp₁, hpq⟩
  rcases h with hp | hn
  · left; rw [realize_levyPosClause_iff] at hp ⊢
    rcases hp with ⟨rfl, h | h | ⟨c₁, c₂, hc₁, hc₂, hi, hq⟩⟩
    · exact ⟨rfl, Or.inl h⟩
    · exact ⟨rfl, Or.inr (Or.inl h)⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨c₁, c₂, hc₁, hc₂, hi, hq.elim (Or.inl ∘ hmono) (Or.inr ∘ hmono)⟩)⟩
  · right; rw [realize_levyNegClause_iff] at hn ⊢
    rcases hn with ⟨rfl, h | h | ⟨c₁, c₂, hc₁, hc₂, hi, hq₁, hq₂⟩ |
        ⟨c₀, hc₀, s, hs, ha, x, eq, hext, hq⟩⟩
    · exact ⟨rfl, Or.inl h⟩
    · exact ⟨rfl, Or.inr (Or.inl h)⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨c₁, c₂, hc₁, hc₂, hi, hmono hq₁, hmono hq₂⟩))⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨c₀, hc₀, s, hs, ha, x, eq, hext, hmono hq⟩))⟩

private lemma isLevyWitnessTableFormula_binUnion {M : Type*} [Language.setTheory.Structure M]
    {n : ℕ} {sat : Language.setTheory.BoundedFormula Empty 3} {A W₁ W₂ W zero one : M}
    (hW₁ : (isLevyWitnessTableFormula n sat).Realize Empty.elim ![A, W₁, zero, one])
    (hW₂ : (isLevyWitnessTableFormula n sat).Realize Empty.elim ![A, W₂, zero, one])
    (hU : ∀ q : M, memM q W ↔ memM q W₁ ∨ memM q W₂) :
    (isLevyWitnessTableFormula n sat).Realize Empty.elim ![A, W, zero, one] := by
  rw [realize_isLevyWitnessTableFormula_iff] at hW₁ hW₂ ⊢
  intro q c' k' e' pol' hq hqq
  rcases (hU q).1 hq with hq₁ | hq₂
  · exact levyWitnessClause_mono (fun p hp ↦ (hU p).2 (Or.inl hp))
      (hW₁ q c' k' e' pol' hq₁ hqq)
  · exact levyWitnessClause_mono (fun p hp ↦ (hU p).2 (Or.inr hp))
      (hW₂ q c' k' e' pol' hq₂ hqq)

private lemma isLevyWitnessTableFormula_insert {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory]
    {n : ℕ} {sat : Language.setTheory.BoundedFormula Empty 3} {A W₀ W q₀ c₀ k₀ e₀ pol₀ zero one : M}
    (hW₀ : (isLevyWitnessTableFormula n sat).Realize Empty.elim ![A, W₀, zero, one])
    (hq₀ : isQuadFormula.Realize Empty.elim ![c₀, k₀, e₀, pol₀, q₀])
    (hW : ∀ q : M, memM q W ↔ memM q W₀ ∨ q = q₀)
    (hbr : (levyPosClause n sat).Realize Empty.elim ![A, W, zero, one, c₀, k₀, e₀, pol₀] ∨
      (levyNegClause n sat).Realize Empty.elim ![A, W, zero, one, c₀, k₀, e₀, pol₀]) :
    (isLevyWitnessTableFormula n sat).Realize Empty.elim ![A, W, zero, one] := by
  rw [realize_isLevyWitnessTableFormula_iff] at hW₀ ⊢
  intro q c' k' e' pol' hq hqq
  rcases (hW q).1 hq with hq₀' | rfl
  · exact levyWitnessClause_mono (fun p hp ↦ (hW p).2 (Or.inl hp))
      (hW₀ q c' k' e' pol' hq₀' hqq)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj hqq hq₀
    exact hbr

/-- Uniform $\Sigma_n^{\mathrm{Levy}}$ partial satisfaction formula `levySatSigmaFormula n(c, k, e)`
in `Language.setTheory`. -/
noncomputable def levySatSigmaFormula : ℕ → Language.setTheory.BoundedFormula Empty 3
  | 0 => satSetAtTransFormula
  | n + 1 =>
    ∃' ∃' ∃' ∃' ((isNatConst 0).substBound ![&5] ⊓ (isNatConst 1).substBound ![&6] ⊓
      (isLevyWitnessTableFormula n (levySatSigmaFormula n)).substBound ![&3, &4, &5, &6] ⊓
      hasQuadPairFormula.substBound ![&4, &0, &1, &2, &6])

/-- Base-level unfolding of `levySatSigmaFormula 0`. -/
@[simp, grind =] theorem levySatSigmaFormula_zero :
    levySatSigmaFormula 0 = satSetAtTransFormula := rfl

/-- Uniform $\Sigma_n^{\mathrm{Levy}}$ partial satisfaction theorem in `kripkePlatekTheory`. -/
@[grind =] theorem realize_levySatSigmaFormula_iff
    {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory] :
    ∀ (n : ℕ) {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty k},
      φ.IsLevySigma n → ∀ (xs : Fin k → M),
      (levySatSigmaFormula n).Realize Empty.elim
          ![evalFinOrd M (encodeBoundedFormula φ), evalFinOrd M k, encodeTuple M xs] ↔
        φ.Realize Empty.elim xs
  | 0, k, φ, hφ, xs => by
    rw [levySatSigmaFormula,
      realize_satSetAtTransFormula_iff ((BoundedFormula.isLevySigma_zero_iff φ).1 hφ) xs]
  | n + 1, k, φ, hφ, xs => by
    have ih : ∀ {k' : ℕ} {ψ : Language.setTheory.BoundedFormula Empty k'}, ψ.IsLevySigma n →
        ∀ (ys : Fin k' → M), (levySatSigmaFormula n).Realize Empty.elim
          ![evalFinOrd M (encodeBoundedFormula ψ), evalFinOrd M k', encodeTuple M ys] ↔
          ψ.Realize Empty.elim ys :=
      fun hψ ys ↦ realize_levySatSigmaFormula_iff n hψ ys
    have ih_pi : ∀ {k' : ℕ} {ψ : Language.setTheory.BoundedFormula Empty k'}, ψ.IsLevyPi n →
        ∀ (ys : Fin k' → M), (levySatSigmaFormula n).Realize Empty.elim
          ![evalFinOrd M (negCode (encodeBoundedFormula ψ)), evalFinOrd M k', encodeTuple M ys] ↔
          ¬ ψ.Realize Empty.elim ys := fun {k'} {ψ} hψ ys ↦ by
      rw [← encodeBoundedFormula_not,
        ih ((BoundedFormula.isLevySigma_not_iff n ψ).2 hψ) ys, BoundedFormula.realize_not]
    have hsound : ∀ {A W : M},
        (isLevyWitnessTableFormula n (levySatSigmaFormula n)).Realize Empty.elim
          ![A, W, evalFinOrd M 0, evalFinOrd M 1] →
        ∀ (C : ℕ) {k' : ℕ} {ψ : Language.setTheory.BoundedFormula Empty k'} (ys : Fin k' → M),
          encodeBoundedFormula ψ = C →
          (ψ.IsLevySigma (n + 1) → hasQuadPairFormula.Realize Empty.elim
            ![W, evalFinOrd M C, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 1] →
            ψ.Realize Empty.elim ys) ∧
          (ψ.IsLevyPi (n + 1) → hasQuadPairFormula.Realize Empty.elim
            ![W, evalFinOrd M C, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 0] →
            ¬ ψ.Realize Empty.elim ys) := by
      intro A W hW C
      induction C using Nat.strong_induction_on with
      | ind C ihC =>
        intro k' ψ ys hC
        have step_pos : ∀ {q : M}, memM q W → isQuadFormula.Realize Empty.elim
            ![evalFinOrd M C, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 1, q] →
            ψ.IsLevySigma (n + 1) → ψ.Realize Empty.elim ys := by
          intro q hqW hqq hsig
          rcases (realize_isLevyWitnessTableFormula_iff n _ A W _ _).1 hW q _ _ _ _ hqW hqq with
              hp | hn
          · rw [realize_levyPosClause_iff] at hp
            rcases hp.2 with ⟨hsig', hsat⟩ | ⟨hpi', nc, hnc, hnsat⟩ |
                ⟨c₁, c₂, _, _, himp, hor⟩
            · obtain ⟨ψ', hψ', hψ's⟩ := (realize_isLevySigmaCodeFormula_iff n k' C).1 hsig'
              obtain rfl : ψ' = ψ := encodeBoundedFormula_injective (hψ'.trans hC.symm)
              exact (ih hψ's ys).1 (by rwa [hC])
            · obtain ⟨ψ', hψ', hψ'p⟩ := (realize_isLevyPiCodeFormula_iff n k' C).1 hpi'
              obtain rfl : ψ' = ψ := encodeBoundedFormula_injective (hψ'.trans hC.symm)
              obtain rfl := (realize_negCodeFormula_iff C nc).1 hnc
              exact by_contra fun hnot ↦
                hnsat (by have h := (ih_pi hψ'p ys).2 hnot; rwa [hC] at h)
            · obtain ⟨a, b, rfl, rfl, hCa⟩ := isImpCode_evalFinOrd_inv himp
              cases ψ with
              | falsum =>
                have h3 := (lt_impCode_body a b).2
                rw [← hCa, ← hC, encodeBoundedFormula_falsum, falsumCode_def] at h3
                exact absurd h3 (by decide)
              | equal _ _ =>
                have h1 : C.unpair.1 = 1 := by
                  rw [← hC, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, impCode_def, Nat.unpair_pair]
                omega
              | rel _ _ =>
                have h2 : C.unpair.1 = 2 := by
                  rw [← hC, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, impCode_def, Nat.unpair_pair]
                omega
              | all _ =>
                have h4 : C.unpair.1 = 4 := by
                  rw [← hC, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, impCode_def, Nat.unpair_pair]
                omega
              | imp ψ₁ ψ₂ =>
                rw [encodeBoundedFormula_imp, impCode_def] at hC
                rw [hCa, impCode_def, Nat.pair_eq_pair] at hC
                obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hC.2
                rw [BoundedFormula.isLevySigma_iff, BoundedFormula.levySigmaDepth_imp] at hsig
                have h1 : ψ₁.IsLevyPi (n + 1) := le_trans (le_max_left _ _) hsig
                have h2 : ψ₂.IsLevySigma (n + 1) := le_trans (le_max_right _ _) hsig
                rw [BoundedFormula.realize_imp]
                rcases hor with hq₁ | hq₂
                · exact fun hψ₁ ↦ False.elim
                    ((ihC _ (hCa ▸ lt_impCode_left _ _) ys rfl).2 h1 hq₁ hψ₁)
                · exact fun _ ↦ (ihC _ (hCa ▸ lt_impCode_right _ _) ys rfl).1 h2 hq₂
          · rw [realize_levyNegClause_iff] at hn
            exact absurd hn.1.symm evalFinOrd_eq_zero_or_one_inj
        have step_neg : ∀ {q : M}, memM q W → isQuadFormula.Realize Empty.elim
            ![evalFinOrd M C, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 0, q] →
            ψ.IsLevyPi (n + 1) → ¬ ψ.Realize Empty.elim ys := by
          intro q hqW hqq hpi
          rcases (realize_isLevyWitnessTableFormula_iff n _ A W _ _).1 hW q _ _ _ _ hqW hqq with
              hp | hn
          · rw [realize_levyPosClause_iff] at hp
            exact absurd hp.1 evalFinOrd_eq_zero_or_one_inj
          · rw [realize_levyNegClause_iff] at hn
            rcases hn.2 with ⟨hpi', nc, hnc, hsat⟩ | ⟨hsig', hnsat⟩ |
                ⟨c₁, c₂, _, _, himp, hq₁, hq₂⟩ | ⟨c₀, _, s, hs, hall, x, eq, hext, hq₀⟩
            · obtain ⟨ψ', hψ', hψ'p⟩ := (realize_isLevyPiCodeFormula_iff n k' C).1 hpi'
              obtain rfl : ψ' = ψ := encodeBoundedFormula_injective (hψ'.trans hC.symm)
              obtain rfl := (realize_negCodeFormula_iff C nc).1 hnc
              exact (ih_pi hψ'p ys).1 (by rwa [hC])
            · obtain ⟨ψ', hψ', hψ's⟩ := (realize_isLevySigmaCodeFormula_iff n k' C).1 hsig'
              obtain rfl : ψ' = ψ := encodeBoundedFormula_injective (hψ'.trans hC.symm)
              exact fun hψy ↦ hnsat (by have h := (ih hψ's ys).2 hψy; rwa [hC] at h)
            · obtain ⟨a, b, rfl, rfl, hCa⟩ := isImpCode_evalFinOrd_inv himp
              cases ψ with
              | falsum =>
                have h3 := (lt_impCode_body a b).2
                rw [← hCa, ← hC, encodeBoundedFormula_falsum, falsumCode_def] at h3
                exact absurd h3 (by decide)
              | equal _ _ =>
                have h1 : C.unpair.1 = 1 := by
                  rw [← hC, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, impCode_def, Nat.unpair_pair]
                omega
              | rel _ _ =>
                have h2 : C.unpair.1 = 2 := by
                  rw [← hC, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, impCode_def, Nat.unpair_pair]
                omega
              | all _ =>
                have h4 : C.unpair.1 = 4 := by
                  rw [← hC, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, impCode_def, Nat.unpair_pair]
                omega
              | imp ψ₁ ψ₂ =>
                rw [encodeBoundedFormula_imp, impCode_def] at hC
                rw [hCa, impCode_def, Nat.pair_eq_pair] at hC
                obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hC.2
                rw [BoundedFormula.isLevyPi_iff, BoundedFormula.levyPiDepth_imp] at hpi
                have h1 : ψ₁.IsLevySigma (n + 1) := le_trans (le_max_left _ _) hpi
                have h2 : ψ₂.IsLevyPi (n + 1) := le_trans (le_max_right _ _) hpi
                rw [BoundedFormula.realize_imp]
                intro himp'
                exact (ihC _ (hCa ▸ lt_impCode_right _ _) ys rfl).2 h2 hq₂
                  (himp' ((ihC _ (hCa ▸ lt_impCode_left _ _) ys rfl).1 h1 hq₁))
            · obtain ⟨a, rfl, hCa⟩ := isAllCode_evalFinOrd_inv hall
              cases ψ with
              | falsum =>
                have h0 : C.unpair.1 = 0 := by rw [← hC]; rfl
                have h4 : C.unpair.1 = 4 := by rw [hCa, allCode_def, Nat.unpair_pair]
                omega
              | equal _ _ =>
                have h1 : C.unpair.1 = 1 := by
                  rw [← hC, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
                have h4 : C.unpair.1 = 4 := by rw [hCa, allCode_def, Nat.unpair_pair]
                omega
              | rel _ _ =>
                have h2 : C.unpair.1 = 2 := by
                  rw [← hC, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
                have h4 : C.unpair.1 = 4 := by rw [hCa, allCode_def, Nat.unpair_pair]
                omega
              | imp _ _ =>
                have h3 : C.unpair.1 = 3 := by
                  rw [← hC, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
                have h4 : C.unpair.1 = 4 := by rw [hCa, allCode_def, Nat.unpair_pair]
                omega
              | all ψ₀ =>
                rw [encodeBoundedFormula_all, allCode_def] at hC
                rw [hCa, allCode_def, Nat.pair_eq_pair] at hC
                obtain rfl : encodeBoundedFormula ψ₀ = a := hC.2
                obtain rfl : s = evalFinOrd M (k' + 1) :=
                  (realize_isSucc_evalFinOrd_iff k' s).1 hs
                obtain rfl : eq = encodeTuple M (Fin.snoc ys x) :=
                  (isExtendEnvFormula_encodeTuple_iff ys x eq).1 hext
                have h0 : ψ₀.IsLevyPi (n + 1) := isLevyPi_of_all hpi
                rw [BoundedFormula.realize_all]
                intro hall'
                exact (ihC _ (hCa ▸ lt_allCode _) (Fin.snoc ys x) rfl).2 h0 hq₀ (hall' x)
        refine ⟨fun hsig hq ↦ ?_, fun hpi hq ↦ ?_⟩
        · obtain ⟨q, hqW, hqq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hq
          exact step_pos hqW hqq hsig
        · obtain ⟨q, hqW, hqq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hq
          exact step_neg hqW hqq hpi
    have hcompl : ∀ {A : M} {N : ℕ}, arithTableCovers M A N →
        ∀ (C : ℕ) {k' : ℕ} {ψ : Language.setTheory.BoundedFormula Empty k'} (ys : Fin k' → M),
          encodeBoundedFormula ψ = C → C ≤ N →
          (ψ.IsLevySigma (n + 1) → ψ.Realize Empty.elim ys → ∃ W : M,
            (isLevyWitnessTableFormula n (levySatSigmaFormula n)).Realize Empty.elim
              ![A, W, evalFinOrd M 0, evalFinOrd M 1] ∧
            hasQuadPairFormula.Realize Empty.elim
              ![W, evalFinOrd M C, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 1]) ∧
          (ψ.IsLevyPi (n + 1) → ¬ ψ.Realize Empty.elim ys → ∃ W : M,
            (isLevyWitnessTableFormula n (levySatSigmaFormula n)).Realize Empty.elim
              ![A, W, evalFinOrd M 0, evalFinOrd M 1] ∧
            hasQuadPairFormula.Realize Empty.elim
              ![W, evalFinOrd M C, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 0]) := by
      intro A N hA C
      induction C using Nat.strong_induction_on with
      | ind C ihC =>
        intro k' ψ ys hC hCN
        let mkLeafPos : ψ.IsLevySigma n → ψ.Realize Empty.elim ys → ∃ W : M,
            (isLevyWitnessTableFormula n (levySatSigmaFormula n)).Realize Empty.elim
              ![A, W, evalFinOrd M 0, evalFinOrd M 1] ∧
            hasQuadPairFormula.Realize Empty.elim
              ![W, evalFinOrd M C, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 1] :=
          fun hsig hys ↦ by
            obtain ⟨q, hq⟩ :=
              kp_quad (evalFinOrd M C) (evalFinOrd M k') (encodeTuple M ys) (evalFinOrd M 1)
            obtain ⟨W, hW⟩ := kp_upair q q
            refine ⟨W, ?_, (realize_hasQuadPairFormula_iff _ _ _ _ _).2
              ⟨q, (hW q).2 (Or.inl rfl), hq⟩⟩
            rw [realize_isLevyWitnessTableFormula_iff]; intro q' c' k'' e' pol' hq' hqq'
            obtain rfl : q' = q := (hW q').1 hq' |>.elim id id
            obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj hqq' hq
            left; rw [realize_levyPosClause_iff]
            exact ⟨rfl, Or.inl ⟨(realize_isLevySigmaCodeFormula_iff n k' C).2 ⟨ψ, hC, hsig⟩,
              hC ▸ (ih hsig ys).2 hys⟩⟩
        let mkLeafNeg : ψ.IsLevyPi n → ¬ ψ.Realize Empty.elim ys → ∃ W : M,
            (isLevyWitnessTableFormula n (levySatSigmaFormula n)).Realize Empty.elim
              ![A, W, evalFinOrd M 0, evalFinOrd M 1] ∧
            hasQuadPairFormula.Realize Empty.elim
              ![W, evalFinOrd M C, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 0] :=
          fun hpi hnys ↦ by
            obtain ⟨q, hq⟩ :=
              kp_quad (evalFinOrd M C) (evalFinOrd M k') (encodeTuple M ys) (evalFinOrd M 0)
            obtain ⟨W, hW⟩ := kp_upair q q
            refine ⟨W, ?_, (realize_hasQuadPairFormula_iff _ _ _ _ _).2
              ⟨q, (hW q).2 (Or.inl rfl), hq⟩⟩
            rw [realize_isLevyWitnessTableFormula_iff]; intro q' c' k'' e' pol' hq' hqq'
            obtain rfl : q' = q := (hW q').1 hq' |>.elim id id
            obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj hqq' hq
            right; rw [realize_levyNegClause_iff]
            exact ⟨rfl, Or.inl ⟨(realize_isLevyPiCodeFormula_iff n k' C).2 ⟨ψ, hC, hpi⟩,
              evalFinOrd M (negCode C), (realize_negCodeFormula_iff C _).2 rfl,
              hC ▸ (ih_pi hpi ys).2 hnys⟩⟩
        cases ψ with
        | falsum =>
          exact ⟨fun _ h ↦ mkLeafPos (IsLevyDelta0.falsum.isLevySigma n) h,
            fun _ h ↦ mkLeafNeg (IsLevyDelta0.falsum.isLevyPi n) h⟩
        | equal t₁ t₂ =>
          exact ⟨fun _ h ↦ mkLeafPos ((IsLevyDelta0.equal t₁ t₂).isLevySigma n) h,
            fun _ h ↦ mkLeafNeg ((IsLevyDelta0.equal t₁ t₂).isLevyPi n) h⟩
        | rel R ts =>
          exact ⟨fun _ h ↦ mkLeafPos ((IsLevyDelta0.rel R ts).isLevySigma n) h,
            fun _ h ↦ mkLeafNeg ((IsLevyDelta0.rel R ts).isLevyPi n) h⟩
        | imp ψ₁ ψ₂ =>
          set c₁ := encodeBoundedFormula ψ₁; set c₂ := encodeBoundedFormula ψ₂
          have hCimp : C = impCode c₁ c₂ := hC.symm.trans (encodeBoundedFormula_imp ψ₁ ψ₂)
          have hlt₁ : c₁ < C := hCimp ▸ lt_impCode_left c₁ c₂
          have hlt₂ : c₂ < C := hCimp ▸ lt_impCode_right c₁ c₂
          have himp_code : isImpCodeFormula.Realize Empty.elim
              ![A, evalFinOrd M C, evalFinOrd M c₁, evalFinOrd M c₂] := by
            rw [hCimp]; exact isImpCode_evalFinOrd hA (hCimp ▸ hCN)
          refine ⟨fun hsig hys ↦ ?_, fun hpi hnys ↦ ?_⟩
          · rw [BoundedFormula.isLevySigma_iff, BoundedFormula.levySigmaDepth_imp] at hsig
            have h1 : ψ₁.IsLevyPi (n + 1) := le_trans (le_max_left _ _) hsig
            have h2 : ψ₂.IsLevySigma (n + 1) := le_trans (le_max_right _ _) hsig
            rw [BoundedFormula.realize_imp, imp_iff_not_or] at hys
            obtain ⟨q₀, hq₀⟩ :=
              kp_quad (evalFinOrd M C) (evalFinOrd M k') (encodeTuple M ys) (evalFinOrd M 1)
            obtain ⟨S₀, hS₀⟩ := kp_upair q₀ q₀
            rcases hys with hn₁ | h₂
            · obtain ⟨W₀, hW₀, hqW₀⟩ := (ihC c₁ hlt₁ ys rfl (le_trans (le_of_lt hlt₁) hCN)).2 h1 hn₁
              obtain ⟨W, hW⟩ := kp_binUnion W₀ S₀
              have hW_mem : ∀ q, memM q W ↔ memM q W₀ ∨ q = q₀ := fun q ↦
                (hW q).trans (or_congr_right (hS₀ q |>.trans ⟨fun h ↦ h.elim id id, Or.inl⟩))
              obtain ⟨p, hp₀, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hqW₀
              have hq₁ : hasQuadPairFormula.Realize Empty.elim
                  ![W, evalFinOrd M c₁, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 0] :=
                (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨p, (hW_mem p).2 (Or.inl hp₀), hpq⟩
              refine ⟨W, isLevyWitnessTableFormula_insert hW₀ hq₀ hW_mem ?_,
                (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨q₀, (hW_mem q₀).2 (Or.inr rfl), hq₀⟩⟩
              left; rw [realize_levyPosClause_iff]
              exact ⟨rfl, Or.inr (Or.inr ⟨evalFinOrd M c₁, evalFinOrd M c₂,
                mem_evalFinOrd_of_lt hlt₁, mem_evalFinOrd_of_lt hlt₂, himp_code, Or.inl hq₁⟩)⟩
            · obtain ⟨W₀, hW₀, hqW₀⟩ := (ihC c₂ hlt₂ ys rfl (le_trans (le_of_lt hlt₂) hCN)).1 h2 h₂
              obtain ⟨W, hW⟩ := kp_binUnion W₀ S₀
              have hW_mem : ∀ q, memM q W ↔ memM q W₀ ∨ q = q₀ := fun q ↦
                (hW q).trans (or_congr_right (hS₀ q |>.trans ⟨fun h ↦ h.elim id id, Or.inl⟩))
              obtain ⟨p, hp₀, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hqW₀
              have hq₂ : hasQuadPairFormula.Realize Empty.elim
                  ![W, evalFinOrd M c₂, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 1] :=
                (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨p, (hW_mem p).2 (Or.inl hp₀), hpq⟩
              refine ⟨W, isLevyWitnessTableFormula_insert hW₀ hq₀ hW_mem ?_,
                (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨q₀, (hW_mem q₀).2 (Or.inr rfl), hq₀⟩⟩
              left; rw [realize_levyPosClause_iff]
              exact ⟨rfl, Or.inr (Or.inr ⟨evalFinOrd M c₁, evalFinOrd M c₂,
                mem_evalFinOrd_of_lt hlt₁, mem_evalFinOrd_of_lt hlt₂, himp_code, Or.inr hq₂⟩)⟩
          · rw [BoundedFormula.isLevyPi_iff, BoundedFormula.levyPiDepth_imp] at hpi
            have h1 : ψ₁.IsLevySigma (n + 1) := le_trans (le_max_left _ _) hpi
            have h2 : ψ₂.IsLevyPi (n + 1) := le_trans (le_max_right _ _) hpi
            rw [BoundedFormula.realize_imp, not_imp] at hnys
            obtain ⟨W₁, hW₁, hqW₁⟩ :=
              (ihC c₁ hlt₁ ys rfl (le_trans (le_of_lt hlt₁) hCN)).1 h1 hnys.1
            obtain ⟨W₂, hW₂, hqW₂⟩ :=
              (ihC c₂ hlt₂ ys rfl (le_trans (le_of_lt hlt₂) hCN)).2 h2 hnys.2
            obtain ⟨W₁₂, hW₁₂⟩ := kp_binUnion W₁ W₂
            have hW₁₂_sat := isLevyWitnessTableFormula_binUnion hW₁ hW₂ hW₁₂
            obtain ⟨q₀, hq₀⟩ :=
              kp_quad (evalFinOrd M C) (evalFinOrd M k') (encodeTuple M ys) (evalFinOrd M 0)
            obtain ⟨S₀, hS₀⟩ := kp_upair q₀ q₀
            obtain ⟨W, hW⟩ := kp_binUnion W₁₂ S₀
            have hW_mem : ∀ q, memM q W ↔ memM q W₁₂ ∨ q = q₀ := fun q ↦
              (hW q).trans (or_congr_right (hS₀ q |>.trans ⟨fun h ↦ h.elim id id, Or.inl⟩))
            obtain ⟨p₁, hp₁, hpq₁⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hqW₁
            obtain ⟨p₂, hp₂, hpq₂⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hqW₂
            have hq₁ : hasQuadPairFormula.Realize Empty.elim
                ![W, evalFinOrd M c₁, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 1] :=
              (realize_hasQuadPairFormula_iff _ _ _ _ _).2
                ⟨p₁, (hW_mem p₁).2 (Or.inl ((hW₁₂ p₁).2 (Or.inl hp₁))), hpq₁⟩
            have hq₂ : hasQuadPairFormula.Realize Empty.elim
                ![W, evalFinOrd M c₂, evalFinOrd M k', encodeTuple M ys, evalFinOrd M 0] :=
              (realize_hasQuadPairFormula_iff _ _ _ _ _).2
                ⟨p₂, (hW_mem p₂).2 (Or.inl ((hW₁₂ p₂).2 (Or.inr hp₂))), hpq₂⟩
            refine ⟨W, isLevyWitnessTableFormula_insert hW₁₂_sat hq₀ hW_mem ?_,
              (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨q₀, (hW_mem q₀).2 (Or.inr rfl), hq₀⟩⟩
            right; rw [realize_levyNegClause_iff]
            exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨evalFinOrd M c₁, evalFinOrd M c₂,
              mem_evalFinOrd_of_lt hlt₁, mem_evalFinOrd_of_lt hlt₂, himp_code, hq₁, hq₂⟩))⟩
        | all ψ₀ =>
          refine ⟨fun hsig hys ↦ ?_, fun hpi hnys ↦ ?_⟩
          · rcases isLevyPi_of_isLevySigma_all hsig with hsig_n | hpi_n
            · exact mkLeafPos hsig_n hys
            · obtain ⟨q, hq⟩ :=
                kp_quad (evalFinOrd M C) (evalFinOrd M k') (encodeTuple M ys) (evalFinOrd M 1)
              obtain ⟨W, hW⟩ := kp_upair q q
              refine ⟨W, ?_, (realize_hasQuadPairFormula_iff _ _ _ _ _).2
                ⟨q, (hW q).2 (Or.inl rfl), hq⟩⟩
              rw [realize_isLevyWitnessTableFormula_iff]; intro q' c' k'' e' pol' hq' hqq'
              obtain rfl : q' = q := (hW q').1 hq' |>.elim id id
              obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj hqq' hq
              left; rw [realize_levyPosClause_iff]
              exact ⟨rfl, Or.inr (Or.inl ⟨(realize_isLevyPiCodeFormula_iff n k' C).2
                ⟨ψ₀.all, hC, hpi_n⟩, evalFinOrd M (negCode C),
                (realize_negCodeFormula_iff C _).2 rfl,
                fun hnot ↦ ((hC ▸ ih_pi hpi_n ys).1 hnot) hys⟩)⟩
          · set c₀ := encodeBoundedFormula ψ₀
            have hCall : C = allCode c₀ := hC.symm.trans (encodeBoundedFormula_all ψ₀)
            have hlt₀ : c₀ < C := hCall ▸ lt_allCode c₀
            rw [BoundedFormula.realize_all, not_forall] at hnys
            obtain ⟨x, hnx⟩ := hnys
            obtain ⟨W₀, hW₀, hqW₀⟩ := (ihC c₀ hlt₀ (Fin.snoc ys x) rfl
              (le_trans (le_of_lt hlt₀) hCN)).2 (isLevyPi_of_all hpi) hnx
            obtain ⟨q₀, hq₀⟩ :=
              kp_quad (evalFinOrd M C) (evalFinOrd M k') (encodeTuple M ys) (evalFinOrd M 0)
            obtain ⟨S₀, hS₀⟩ := kp_upair q₀ q₀
            obtain ⟨W, hW⟩ := kp_binUnion W₀ S₀
            have hW_mem : ∀ q, memM q W ↔ memM q W₀ ∨ q = q₀ := fun q ↦
              (hW q).trans (or_congr_right (hS₀ q |>.trans ⟨fun h ↦ h.elim id id, Or.inl⟩))
            obtain ⟨p, hp₀, hpq⟩ := (realize_hasQuadPairFormula_iff _ _ _ _ _).1 hqW₀
            have hqp : hasQuadPairFormula.Realize Empty.elim ![W, evalFinOrd M c₀,
                evalFinOrd M (k' + 1), encodeTuple M (Fin.snoc ys x), evalFinOrd M 0] :=
              (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨p, (hW_mem p).2 (Or.inl hp₀), hpq⟩
            refine ⟨W, isLevyWitnessTableFormula_insert hW₀ hq₀ hW_mem ?_,
              (realize_hasQuadPairFormula_iff _ _ _ _ _).2 ⟨q₀, (hW_mem q₀).2 (Or.inr rfl), hq₀⟩⟩
            right; rw [realize_levyNegClause_iff]
            exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨evalFinOrd M c₀, mem_evalFinOrd_of_lt hlt₀,
              evalFinOrd M (k' + 1), evalFinOrd_succ_spec M k',
              hCall ▸ isAllCode_evalFinOrd hA (hCall ▸ hCN), x, encodeTuple M (Fin.snoc ys x),
              (isExtendEnvFormula_encodeTuple_iff ys x _).2 rfl, hqp⟩))⟩
    simp only [levySatSigmaFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_subst1, realize_subst4, realize_subst5, realize_bvar_M, fin_snoc_eq_ite,
      Fin.coe_ofNat_eq_mod, Nat.reduceAdd, vec_mk_zero, vec_mk_succ]
    refine ⟨fun ⟨A, W, zero, one, ⟨⟨h0, h1⟩, hW⟩, hq⟩ ↦ ?_, fun hxs ↦ ?_⟩
    · obtain rfl := (realize_isNatConst_iff 0 zero).1 h0
      obtain rfl := (realize_isNatConst_iff 1 one).1 h1
      exact (hsound hW (encodeBoundedFormula φ) xs rfl).1 hφ hq
    · obtain ⟨A, hA⟩ := exists_arithTableSet M (encodeBoundedFormula φ)
      obtain ⟨W, hW, hq⟩ := (hcompl hA (encodeBoundedFormula φ) xs rfl le_rfl).1 hφ hxs
      exact ⟨A, W, evalFinOrd M 0, evalFinOrd M 1,
        ⟨⟨(realize_isNatConst_iff 0 _).2 rfl, (realize_isNatConst_iff 1 _).2 rfl⟩, hW⟩, hq⟩

/-- Uniform $\Sigma_n^{\mathrm{Levy}}$ partial truth predicate `levyTrueFormula n(c)` for
sentences in `Language.setTheory`. -/
noncomputable def levyTrueFormula (n : ℕ) : Language.setTheory.BoundedFormula Empty 1 :=
  ∃' ((isNatConst 0).substBound ![&1] ⊓ (levySatSigmaFormula n).substBound ![&0, &1, &1])

/-- Realization of `levyTrueFormula n` at `evalFinOrd M (encodeSentence σ)` matches `M ⊨ σ` for
every $\Sigma_n^{\mathrm{Levy}}$-sentence `σ` and every model `M ⊨ kripkePlatekTheory`. -/
@[grind =] theorem realize_levyTrueFormula_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {n : ℕ} {σ : Language.setTheory.Sentence} (hσ : σ.IsLevySigma n) :
    (levyTrueFormula n).Realize Empty.elim ![evalFinOrd M (encodeSentence σ)] ↔ M ⊨ σ := by
  simp only [levyTrueFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst1, realize_subst3, realize_bvar_M, fin_snoc_single, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hcode : encodeSentence σ = encodeBoundedFormula σ := rfl
  have hsent : (M ⊨ σ) ↔ BoundedFormula.Realize σ Empty.elim (default : Fin 0 → M) := by
    simp only [Sentence.Realize, Formula.Realize]
    exact iff_of_eq (congrArg (fun f ↦ BoundedFormula.Realize σ f default) (Subsingleton.elim _ _))
  have hsat_iff : (levySatSigmaFormula n).Realize Empty.elim
      ![evalFinOrd M (encodeBoundedFormula σ), evalFinOrd M 0, evalFinOrd M 0] ↔
      BoundedFormula.Realize σ Empty.elim (default : Fin 0 → M) := by
    have hvec : ![evalFinOrd M (encodeBoundedFormula σ), evalFinOrd M 0, evalFinOrd M 0] =
        ![evalFinOrd M (encodeBoundedFormula σ), evalFinOrd M 0,
          encodeTuple M (default : Fin 0 → M)] := by
      rw [encodeTuple_empty_eq_evalFinOrd_zero M]
    rw [hvec, realize_levySatSigmaFormula_iff n hσ default]
  rw [hcode, hsent]
  refine ⟨fun ⟨z, hz0, hsat⟩ ↦ ?_, fun hσm ↦ ?_⟩
  · obtain rfl := (realize_isNatConst_iff 0 z).1 hz0
    exact hsat_iff.1 hsat
  · exact ⟨evalFinOrd M 0, (realize_isNatConst_iff 0 _).2 rfl, hsat_iff.2 hσm⟩

/-- Evaluation of `finOrdinalInterp.atNumeral φ m` in any model `M ⊨ kripkePlatekTheory` reduces
to realization of `φ` at the canonical finite ordinal `evalFinOrd M m`. -/
theorem realize_atNumeral_finOrdinalInterp_iff (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (φ : Language.setTheory.BoundedFormula Empty 1) (m : ℕ) :
    (M ⊨ finOrdinalInterp.atNumeral φ m) ↔ φ.Realize Empty.elim ![evalFinOrd M m] := by
  let hV := finOrdinalInterp_validIn M
  let _ := hV.quotientStructure
  have hI : finOrdinalInterp.Interprets M (finOrdinalInterp.InterpretedQuotient M hV.equivalence)
      hV.proj := hV.interprets_quotient
  rw [finOrdinalInterp.realize_atNumeral_iff hI φ m]
  refine ⟨fun ⟨x, hx, hpx, hφx⟩ ↦ ?_, fun hφm ↦ ?_⟩
  · rw [← proj_evalFinOrd_eq_evalNumeral M m] at hpx
    have heq := (hI.eqFormula_iff hx
      ((mem_domSet_finOrdinalInterp_iff _).2 (isFiniteOrdinal_evalFinOrd M m))).2 hpx
    simp only [finOrdinalInterp_eqFormula, BoundedFormula.realize_bdEqual, Term.realize_var,
      Sum.elim_inl, Fin.cases_zero] at heq
    change x = evalFinOrd M m at heq
    exact heq ▸ hφx
  · exact ⟨evalFinOrd M m, (mem_domSet_finOrdinalInterp_iff _).2 (isFiniteOrdinal_evalFinOrd M m),
      proj_evalFinOrd_eq_evalNumeral M m, hφm⟩

/-- Every unary `Language.setTheory`-formula is `finOrdinalInterp`-extensional over any theory. -/
theorem isExtensional_finOrdinalInterp (T : Language.setTheory.Theory)
    (φ : Language.setTheory.BoundedFormula Empty 1) :
    finOrdinalInterp.IsExtensional T φ := by
  rw [SyntacticInterpretation.isExtensional_iff, Theory.models_sentence_iff]
  intro M
  rw [SyntacticInterpretation.realize_extensionalitySentence_iff]
  intro x y _ _ heq
  simp only [finOrdinalInterp_eqFormula, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inl, Fin.cases_zero] at heq
  change x = y at heq
  rw [heq]

/-- `levyTrueFormula n` is `finOrdinalInterp`-extensional over `kripkePlatekTheory` (and over any
extension `T`). -/
theorem isExtensional_levyTrueFormula (T : Language.setTheory.Theory) (n : ℕ) :
    finOrdinalInterp.IsExtensional T (levyTrueFormula n) :=
  isExtensional_finOrdinalInterp T (levyTrueFormula n)

/-- In every model `M ⊨ kripkePlatekTheory`, `finOrdinalInterp.atNumeral (levyTrueFormula n)
(encodeSentence σ)` is equivalent to `σ` for every `σ : Language.setTheory.Sentence` with
`σ.IsLevySigma n`. -/
theorem models_iff_atNumeral_levyTrueFormula (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {n : ℕ} {σ : Language.setTheory.Sentence} (hσ : σ.IsLevySigma n) :
    (M ⊨ finOrdinalInterp.atNumeral (levyTrueFormula n) (encodeSentence σ)) ↔ M ⊨ σ := by
  rw [realize_atNumeral_finOrdinalInterp_iff M (levyTrueFormula n) (encodeSentence σ),
    realize_levyTrueFormula_iff hσ]

/-- Every theory `T` extending `kripkePlatekTheory` proves `σ ⇔ finOrdinalInterp.atNumeral
(levyTrueFormula n) (encodeSentence σ)` for every $\Sigma_n^{\mathrm{Levy}}$-sentence `σ`. -/
theorem entails_iff_atNumeral_levyTrueFormula {T : Language.setTheory.Theory}
    (hT : ∀ τ ∈ kripkePlatekTheory, T ⊨ᵇ τ) {n : ℕ} {σ : Language.setTheory.Sentence}
    (hσ : σ.IsLevySigma n) :
    T ⊨ᵇ (σ ⇔ finOrdinalInterp.atNumeral (levyTrueFormula n) (encodeSentence σ)) := by
  rw [Theory.models_sentence_iff]
  intro M
  have hKP : M ⊨ kripkePlatekTheory :=
    (Theory.model_iff kripkePlatekTheory).2 fun τ hτ ↦ (hT τ hτ).realize_sentence M
  rw [Sentence.realize_iff]
  exact (models_iff_atNumeral_levyTrueFormula M hσ).symm

/-- Positive `[Nontrivial]` witness: the hereditarily finite sets $H_{\aleph_0} = V_\omega$
satisfy `finOrdinalInterp.atNumeral (levyTrueFormula n) (encodeSentence ⊤)` for every `n : ℕ`. -/
theorem hf_models_atNumeral_levyTrueFormula_top (n : ℕ) :
    Nontrivial (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) ∧
      (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) ⊨
        finOrdinalInterp.atNumeral (levyTrueFormula n)
          (encodeSentence (⊤ : Language.setTheory.Sentence)) := by
  have _ := hereditarilyFinite_models_kripkePlatekTheory
  refine ⟨⟨⟨evalFinOrd _ 0, evalFinOrd _ 1, evalFinOrd_eq_zero_or_one_inj⟩⟩, ?_⟩
  rw [models_iff_atNumeral_levyTrueFormula _
    (IsLevyDelta0.top.isLevySigma n : (⊤ : Language.setTheory.Sentence).IsLevySigma n)]
  simp [Sentence.Realize, Formula.Realize]

/-- Negative `[Nontrivial]` witness: $H_{\aleph_0} = V_\omega$ rejects
`finOrdinalInterp.atNumeral (levyTrueFormula n) (encodeSentence ⊥)` for every `n : ℕ`. -/
theorem hf_not_models_atNumeral_levyTrueFormula_bot (n : ℕ) :
    Nontrivial (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) ∧
      ¬ ((ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) ⊨
        finOrdinalInterp.atNumeral (levyTrueFormula n)
          (encodeSentence (⊥ : Language.setTheory.Sentence))) := by
  have _ := hereditarilyFinite_models_kripkePlatekTheory
  refine ⟨⟨⟨evalFinOrd _ 0, evalFinOrd _ 1, evalFinOrd_eq_zero_or_one_inj⟩⟩, ?_⟩
  rw [models_iff_atNumeral_levyTrueFormula _
    (isLevyDelta0_bot.isLevySigma n : (⊥ : Language.setTheory.Sentence).IsLevySigma n)]
  simp [Sentence.Realize, Formula.Realize]

end LevyPartialTruth

end FirstOrder.SetTheory

end
