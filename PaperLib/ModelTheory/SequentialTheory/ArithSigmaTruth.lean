module

public import PaperLib.ModelTheory.SequentialTheory.ArithDelta0Sat
public import PaperLib.ModelTheory.SequentialTheory.HierarchyCoding
public import PaperLib.ModelTheory.SequentialTheory.TarskiRosser

import TauCeti.ModelTheory.Semantics

/-!
# Definable $\Sigma_n$ Partial Truth Predicates in $\mathrm{I}\Delta_0 + \mathsf{Exp}$

This module constructs uniform definable partial satisfaction and truth predicates for the
arithmetical hierarchy (`FirstOrder.Language.BoundedFormula.IsArithSigma`) over `IsOrderDelta0`
inside models of `FirstOrder.Arithmetic.iDelta0ExpTheory`:

1. **Base-$2^m$ sequence concatenation and quadruple lookup**: `exists_base2mSeqFormula_concat`
   and `hasArithQuadFormula` (`realize_hasArithQuadFormula_iff`) over `base2mSeqFormula` and
   `quadPackFormula`.
2. **Computable $\Sigma_n / \Pi_n$ code recognizers and negation code**: universe-polymorphic
   `isArithSigmaCodeFormula`, `isArithPiCodeFormula`, and `negArithCodeFormula` over `theoryR`
   (and hence in all models of `iDelta0ExpTheory`).
3. **Uniform $\Sigma_n$ partial satisfaction (`arithSigmaSatFormula`)**: built inductively from
   `arithDelta0SatFormula` (`n = 0`) using bounded base-$2^m$ witness tables
   `isArithWitnessTableFormula` for $\Sigma_{n+1} / \Pi_{n+1}$ implication and universal-quantifier
   decompositions (`realize_arithSigmaSatFormula_iff`).
4. **Uniform $\Sigma_n$ partial truth (`arithTrueSigmaFormula`)**: satisfies
   `(SyntacticInterpretation.id Language.arithmetic).IsExtensional`
   (`isExtensional_arithTrueSigmaFormula`), the Tarski biconditional across all models and
   extensions of `iDelta0ExpTheory` (`models_iff_atNumeral_arithTrueSigmaFormula`,
   `entails_iff_atNumeral_arithTrueSigmaFormula`), `Theory.HasTruthPredicateFor`
   (`hasTruthPredicateFor_isArithSigma_of_entails_iDelta0Exp`,
   `iDelta0ExpTheory_hasTruthPredicateFor_isArithSigma`), and `[Nontrivial]` positive and negative
   witnesses on `ℕ` and `NonnegIntPoly`.

## Main declarations

- `FirstOrder.Arithmetic.hasArithQuadFormula`,
  `FirstOrder.Arithmetic.realize_hasArithQuadFormula_iff`:
  quadruple membership predicate over `base2mSeqFormula` and `quadPackFormula`.
- `FirstOrder.Arithmetic.isArithSigmaCodeFormula`, `FirstOrder.Arithmetic.isArithPiCodeFormula`,
  `FirstOrder.Arithmetic.negArithCodeFormula`: representability of $\Sigma_n / \Pi_n$ depth and
  negation coding.
- `FirstOrder.Arithmetic.arithSigmaSatFormula`,
  `FirstOrder.Arithmetic.realize_arithSigmaSatFormula_iff`:
  uniform $\Sigma_n$ partial satisfaction over `IsArithEnv` in `iDelta0ExpTheory`.
- `FirstOrder.Arithmetic.arithTrueSigmaFormula`,
  `FirstOrder.Arithmetic.realize_arithTrueSigmaFormula_iff`,
  `FirstOrder.Arithmetic.realize_atNumeral_id_arith_iff`,
  `FirstOrder.Arithmetic.isExtensional_arithTrueSigmaFormula`,
  `FirstOrder.Arithmetic.models_iff_atNumeral_arithTrueSigmaFormula`,
  `FirstOrder.Arithmetic.entails_iff_atNumeral_arithTrueSigmaFormula`,
  `FirstOrder.Arithmetic.hasTruthPredicateFor_isArithSigma_of_entails_iDelta0Exp`,
  `FirstOrder.Arithmetic.iDelta0ExpTheory_hasTruthPredicateFor_isArithSigma`:
  uniform $\Sigma_n$ partial truth predicate for arithmetical $\Sigma_n$-sentences in
  $\mathrm{I}\Delta_0 + \mathsf{Exp}$.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language Structure BoundedFormula

section SigmaTruthHelpers

private lemma fin_snoc_eq_ite {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) xs a i = if h : i.1 < n then xs ⟨i.1, h⟩ else a :=
  Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc, j.isLt]) i

private lemma vec_mk_zero {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (h : 0 < n + 1) :
    Matrix.vecCons a v ⟨0, h⟩ = a := rfl

private lemma vec_mk_succ {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) {i : ℕ}
    (h : i + 1 < n + 1) : Matrix.vecCons a v ⟨i + 1, h⟩ = v ⟨i, Nat.lt_of_succ_lt_succ h⟩ := rfl

private lemma vec_eval6 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    (![a₀, a₁, a₂, a₃, a₄, a₅] 0 = a₀) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] 1 = a₁) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] 2 = a₂) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] 3 = a₃) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] 4 = a₄) ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] 5 = a₅) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma realize_subst5_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 5)
    (t₀ t₁ t₂ t₃ t₄ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs),
        t₄.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

private lemma realize_subst6_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 6)
    (t₀ t₁ t₂ t₃ t₄ t₅ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄, t₅]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs),
        t₄.realize (Sum.elim Empty.elim xs), t₅.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

private lemma models_theoryR_of_models_paMinus (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] : M ⊨ theoryR := by
  have _ : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
  exact models_theoryR_of_models_robinsonQ M

private lemma realize_pairFormula_evalNumeral {M : Type*} [Language.arithmetic.Structure M]
    [M ⊨ theoryR] (m n : ℕ) (p : M) :
    pairFormula.Realize Empty.elim ![evalNumeral M m, evalNumeral M n, p] ↔
      p = evalNumeral M (Nat.pair m n) := by
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M; let _ := compatibleArithmeticOfStructure M
  have hlt : (evalNumeral M m ≤ evalNumeral M n ∧ ¬ evalNumeral M n ≤ evalNumeral M m) ↔
      m < n := by
    rw [leOfStructure_le_iff, leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff,
      evalNumeral_le_evalNumeral_iff]
    omega
  have hle : evalNumeral M n ≤ evalNumeral M m ↔ n ≤ m := by
    rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]
  rw [pairFormula_def]
  simp only [Term.lt, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, Term.realize_le, BoundedFormula.realize_bdEqual, realize_add,
    realize_mul, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hm : ∀ a b : ℕ, evalNumeral M a * evalNumeral M b = evalNumeral M (a * b) := evalNumeral_mul
  have ha : ∀ a b : ℕ, evalNumeral M a + evalNumeral M b = evalNumeral M (a + b) := evalNumeral_add
  rw [hlt, hle, hm, ha, hm, ha, ha, Nat.pair]
  split_ifs with h
  · exact ⟨fun h1 ↦ h1.elim And.right fun ⟨hl, _⟩ ↦ absurd hl (Nat.not_le_of_lt h),
      fun hp ↦ Or.inl ⟨h, hp⟩⟩
  · exact ⟨fun h1 ↦ h1.elim (fun ⟨hl, _⟩ ↦ (h hl).elim) And.right,
      fun hp ↦ Or.inr ⟨Nat.le_of_not_lt h, hp⟩⟩

/-- Strongly represents a unary computable predicate in `Language.arithmetic` over `theoryR`. -/
noncomputable def arithRepPred1 {P : ℕ → Prop} (hP : ComputablePred P) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  (exists_strong_rep_entails_of_computablePred hP).choose

private lemma realize_arithRepPred1 {P : ℕ → Prop} (hP : ComputablePred P)
    (M : Type*) [Language.arithmetic.Structure M] [M ⊨ theoryR] (n : ℕ) :
    (arithRepPred1 hP).Realize Empty.elim ![evalNumeral M n] ↔ P n := by
  have h := (exists_strong_rep_entails_of_computablePred hP).choose_spec
  let _ : Nonempty M := ⟨evalNumeral M 0⟩
  refine ⟨fun hφ ↦ by_contra fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have hM := (h.2 n hn).realize_sentence M
    rw [Sentence.realize_not, Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim, realize_subst1_M,
      realize_natCast_eq_evalNumeral] at hM
    exact hM hφ
  · have hM := (h.1 n hn).realize_sentence M
    rwa [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      realize_subst1_M, realize_natCast_eq_evalNumeral] at hM

/-- Strongly represents a binary computable predicate in `Language.arithmetic` over `theoryR`. -/
noncomputable def arithRepPred2 {P : ℕ × ℕ → Prop} (hP : ComputablePred P) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  let _ : DecidablePred P := hP.choose
  ∃' (pairFormula ⊓
    (arithRepPred1 (Computable.computablePred
      (hP.decide.comp Primrec.unpair.to_comp))).substBound ![&2])

private lemma realize_arithRepPred2 {P : ℕ × ℕ → Prop} (hP : ComputablePred P)
    (M : Type*) [Language.arithmetic.Structure M] [M ⊨ theoryR] (m n : ℕ) :
    (arithRepPred2 hP).Realize Empty.elim ![evalNumeral M m, evalNumeral M n] ↔ P (m, n) := by
  let _ : DecidablePred P := hP.choose
  simp only [arithRepPred2, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst1_M, fin_snoc_2, realize_bvar_M, Matrix.cons_val_two, Matrix.tail_cons,
    realize_pairFormula_evalNumeral]
  exact ⟨by rintro ⟨_, rfl, hψ⟩; simpa [Nat.unpair_pair] using
      (realize_arithRepPred1 _ M (Nat.pair m n)).mp hψ,
    fun hmn ↦ ⟨_, rfl, (realize_arithRepPred1 _ M (Nat.pair m n)).mpr
      (by simpa [Nat.unpair_pair])⟩⟩

/-- Strongly represents the graph of a unary computable function in `Language.arithmetic` over
`theoryR`. -/
noncomputable def arithRepFun1 {f : ℕ → ℕ} (hf : Computable f) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  let ψ := arithRepPred2 (Computable.computablePred
    (Primrec.eq.decide.to_comp.comp (hf.comp Computable.fst) Computable.snd))
  ψ ⊓ bdAllLe (&1) ((&2 =' &1) ⊔ (ψ.substBound ![&0, &2]).not)

private lemma realize_arithRepFun1 {f : ℕ → ℕ} (hf : Computable f)
    (M : Type*) [Language.arithmetic.Structure M] [M ⊨ theoryR] (n : ℕ) (y : M) :
    (arithRepFun1 hf).Realize Empty.elim ![evalNumeral M n, y] ↔ y = evalNumeral M (f n) := by
  let _ := leOfStructure M
  let ψ := arithRepPred2 (Computable.computablePred
    (Primrec.eq.decide.to_comp.comp (hf.comp Computable.fst) Computable.snd))
  simp only [arithRepFun1, BoundedFormula.realize_inf, realize_bdAllLe,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, BoundedFormula.realize_not,
    realize_subst2_M, fin_snoc_2, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_⟩
  · rintro ⟨hPy, hmin⟩
    rcases relMap_le_evalNumeral_or y (f n) with hle | hge
    · obtain ⟨k, _, rfl⟩ := (relMap_le_evalNumeral_iff y (f n)).mp hle
      exact congrArg (evalNumeral M) ((realize_arithRepPred2 _ M n k).mp hPy).symm
    · exact (hmin (evalNumeral M (f n)) (by rw [leOfStructure_le_iff]; exact hge)).elim Eq.symm
        fun hn ↦ False.elim (hn ((realize_arithRepPred2 _ M n (f n)).mpr rfl))
  · rintro rfl
    refine ⟨(realize_arithRepPred2 _ M n (f n)).mpr rfl, fun z hz ↦ ?_⟩
    obtain ⟨k, _, rfl⟩ := (relMap_le_evalNumeral_iff z (f n)).mp
      (by rw [← leOfStructure_le_iff]; exact hz)
    by_cases hkf : k = f n
    · exact Or.inl (congrArg _ hkf)
    · exact Or.inr fun hPk ↦ hkf ((realize_arithRepPred2 _ M n k).mp hPk).symm

private lemma isArithPi_of_isArithSigma_all {k n : ℕ}
    {ψ : Language.arithmetic.BoundedFormula Empty (k + 1)}
    (hψ : ψ.all.IsArithSigma (n + 1)) :
    ψ.all.IsArithSigma n ∨ ψ.all.IsArithPi n := by
  by_cases h : ψ.all.IsOrderDelta0
  · exact Or.inl (h.isArithSigma n)
  · refine Or.inr ?_
    rw [isArithSigma_iff, arithSigmaDepth_all_of_not h] at hψ
    rw [isArithPi_iff, arithPiDepth_all_of_not h]
    omega

private lemma isArithPi_of_all {k m : ℕ}
    {ψ : Language.arithmetic.BoundedFormula Empty (k + 1)}
    (hψ : ψ.all.IsArithPi m) : ψ.IsArithPi m := by
  by_cases h : ψ.all.IsOrderDelta0
  · generalize hθ : ψ.all = θ at h
    cases h with
    | falsum | imp _ _ | bdExLe _ _ => cases hθ
    | of_isAtomic ha => cases ha <;> cases hθ
    | @bdAllLe _ t θ' hθ' =>
      rw [bdAllLe_def, BoundedFormula.all.injEq] at hθ
      subst hθ
      exact (IsOrderDelta0.imp (.of_isAtomic (.rel _ _)) hθ').isArithPi m
  · rw [isArithPi_iff, arithPiDepth_all_of_not h] at hψ
    rw [isArithPi_iff]
    omega

private lemma arithDepth_bdExLe_all_le {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    {ψ₀ : Language.arithmetic.BoundedFormula Empty (k + 1)} (hψ₀ : ψ₀.IsOrderDelta0) :
    let θ := ∀' (((Term.var (Sum.inr (Fin.last k))).le
      (t.relabel (Sum.map id Fin.castSucc))) ⊓ ψ₀).not
    arithSigmaDepth θ ≤ 2 ∧ arithPiDepth θ ≤ 1 := by
  intro θ
  by_cases ha : θ.IsOrderDelta0
  · simp [arithSigmaDepth_of_isOrderDelta0 ha, arithPiDepth_of_isOrderDelta0 ha]
  · have hatm : ((Term.var (Sum.inr (Fin.last k))).le
        (t.relabel (Sum.map id Fin.castSucc))).IsOrderDelta0 :=
      (IsAtomic.rel leSymb _).isOrderDelta0
    have h0 := arithSigmaDepth_of_isOrderDelta0 (hatm.inf hψ₀)
    have hpi : arithPiDepth (((Term.var (Sum.inr (Fin.last k))).le
        (t.relabel (Sum.map id Fin.castSucc))) ⊓ ψ₀).not ≤ 0 :=
      (arithPiDepth_not_le _).trans (by rw [h0])
    rw [arithSigmaDepth_all_of_not ha, arithPiDepth_all_of_not ha]
    exact ⟨by omega, by omega⟩

private lemma isArithSigma_imp_split {k n : ℕ}
    {ψ₁ ψ₂ : Language.arithmetic.BoundedFormula Empty k}
    (h : (ψ₁.imp ψ₂).IsArithSigma (n + 1)) :
    ψ₁.IsArithPi (n + 1) ∧ ψ₂.IsArithSigma (n + 1) := by
  by_cases hd : (ψ₁.imp ψ₂).IsOrderDelta0
  · generalize hθ : ψ₁.imp ψ₂ = θ at hd
    cases hd with
    | falsum | bdAllLe _ _ => cases hθ
    | of_isAtomic ha => cases ha <;> cases hθ
    | imp h₁ h₂ =>
      simp only [BoundedFormula.imp.injEq] at hθ
      obtain ⟨rfl, rfl⟩ := hθ
      exact ⟨h₁.isArithPi (n + 1), h₂.isArithSigma (n + 1)⟩
    | @bdExLe _ t ψ₀ hψ₀ =>
      rw [bdExLe_def, BoundedFormula.ex, BoundedFormula.not, BoundedFormula.imp.injEq] at hθ
      obtain ⟨rfl, rfl⟩ := hθ
      have hpi : (∀' (((Term.var (Sum.inr (Fin.last k))).le
          (t.relabel (Sum.map id Fin.castSucc))) ⊓ ψ₀).not).IsArithPi (n + 1) := by
        have := (arithDepth_bdExLe_all_le t hψ₀).2
        rw [isArithPi_iff]
        omega
      exact ⟨hpi, IsOrderDelta0.falsum.isArithSigma (n + 1)⟩
  · rw [isArithSigma_iff, arithSigmaDepth_imp_of_not hd] at h
    exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩

private lemma isArithPi_imp_split {k n : ℕ}
    {ψ₁ ψ₂ : Language.arithmetic.BoundedFormula Empty k}
    (h : (ψ₁.imp ψ₂).IsArithPi (n + 1)) :
    (ψ₁.IsArithSigma (n + 1) ∧ ψ₂.IsArithPi (n + 1)) ∨
      (n = 0 ∧ ¬ ψ₁.IsOrderDelta0 ∧
        ∃ θ : Language.arithmetic.BoundedFormula Empty (k + 1), ψ₁ = θ.all) := by
  by_cases hd : (ψ₁.imp ψ₂).IsOrderDelta0
  · generalize hθ : ψ₁.imp ψ₂ = θ at hd
    cases hd with
    | falsum | bdAllLe _ _ => cases hθ
    | of_isAtomic ha => cases ha <;> cases hθ
    | imp h₁ h₂ =>
      simp only [BoundedFormula.imp.injEq] at hθ
      obtain ⟨rfl, rfl⟩ := hθ
      exact Or.inl ⟨h₁.isArithSigma (n + 1), h₂.isArithPi (n + 1)⟩
    | @bdExLe _ t ψ₀ hψ₀ =>
      rw [bdExLe_def, BoundedFormula.ex, BoundedFormula.not, BoundedFormula.imp.injEq] at hθ
      obtain ⟨rfl, rfl⟩ := hθ
      by_cases hn : n = 0
      · refine Or.inr ⟨hn, fun hbd ↦ ?_, _, rfl⟩
        generalize hα : (∀' _) = α at hbd
        cases hbd with
        | falsum | imp _ _ | bdExLe _ _ => cases hα
        | of_isAtomic ha => cases ha <;> cases hα
        | @bdAllLe _ t' ψ' _ =>
          rw [bdAllLe_def, BoundedFormula.all.injEq, BoundedFormula.not,
            BoundedFormula.imp.injEq] at hα
          cases hα.1
      · refine Or.inl ⟨?_, IsOrderDelta0.falsum.isArithPi (n + 1)⟩
        have := (arithDepth_bdExLe_all_le t hψ₀).1
        rw [isArithSigma_iff]
        omega
  · rw [isArithPi_iff, arithPiDepth_imp_of_not hd] at h
    exact Or.inl ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩

end SigmaTruthHelpers

/-! ### 1. Base-$2^m$ Concatenation and Quadruple Lookup -/

section QuadLookupAndConcat

private lemma exists_base2mSeqFormula_repack {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] (m code L m' : M) (hm : m ≤ m') :
    ∃ code' < pow2 (m' * L), ∀ i < L,
      modM (divM code' (pow2 (m' * i))) (pow2 m') =
        modM (divM code (pow2 (m * i))) (pow2 m) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hBB' : pow2 m ≤ pow2 m' := pow2_mono hm
  obtain ⟨c₁, d₁, hw₁⟩ := (realize_expGraphFormula_iff (m * L) (pow2 (m * L))).mp (pow2_spec _)
  obtain ⟨c₂, d₂, hw₂⟩ := (realize_expGraphFormula_iff (m' * L) (pow2 (m' * L))).mp (pow2_spec _)
  let B : M := pow2 m
  let B' : M := pow2 m'
  let P : M := pow2 (m' * L)
  let u : Fin 11 → M := ![m, code, m', L, c₁, d₁, c₂, d₂, B, B', P]
  let ψ : Language.arithmetic.BoundedFormula Empty 12 :=
    Term.le (L := Language.arithmetic) (&11) (&3) ⟹ bdExLe (&10)
      (bdExLe (&6) (betaRemFormula.substBound ![&6, &7, &2 * &11, &13] ⊓
          Term.lt (L := Language.arithmetic) (&12) (&13)) ⊓
      bdAllLe (&11) (Term.lt (L := Language.arithmetic) (&13) (&11) ⟹
        bdExLe (&4) (bdExLe (&6) (bdExLe (&8)
          (betaRemFormula.substBound ![&4, &5, &0 * &13, &14] ⊓
            betaRemFormula.substBound ![&6, &7, &2 * &13, &15] ⊓
            digitAtFormula.substBound ![&1, &14, &8, &16] ⊓
            digitAtFormula.substBound ![&12, &15, &9, &16])))))
  have hψ_d0 : ψ.IsOrderDelta0 := (isOrderDelta0_term_le_M _ _).imp (.bdExLe _
    ((IsOrderDelta0.bdExLe _ ((isOrderDelta0_betaRemFormula.substBound _).inf
      (isOrderDelta0_term_lt_M _ _))).inf (.bdAllLe _ ((isOrderDelta0_term_lt_M _ _).imp
        (.bdExLe _ (.bdExLe _ (.bdExLe _ ((((isOrderDelta0_betaRemFormula.substBound _).inf
          (isOrderDelta0_betaRemFormula.substBound _)).inf
          (isOrderDelta0_digitAtFormula.substBound _)).inf
          (isOrderDelta0_digitAtFormula.substBound _)))))))))
  have hψ : ∀ j : M, ψ.Realize Empty.elim (Fin.snoc u j) ↔
      j ≤ L → ∃ acc ≤ P,
        (∃ pj ≤ c₂, betaRemFormula.Realize Empty.elim ![c₂, d₂, m' * j, pj] ∧ acc < pj) ∧
        ∀ i ≤ j, i < j → ∃ p ≤ c₁, ∃ p' ≤ c₂, ∃ y ≤ B,
          betaRemFormula.Realize Empty.elim ![c₁, d₁, m * i, p] ∧
          betaRemFormula.Realize Empty.elim ![c₂, d₂, m' * i, p'] ∧
          digitAtFormula.Realize Empty.elim ![code, p, B, y] ∧
          digitAtFormula.Realize Empty.elim ![acc, p', B', y] := fun j ↦ by
    simp only [ψ, u, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
      BoundedFormula.realize_inf, realize_bdAllLe, Term.realize_lt, realize_subst4_M,
      realize_mul, realize_bvar_M]
    refine imp_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr Iff.rfl (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
          exists_congr fun _ ↦ and_congr_right fun _ ↦
            ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
             fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩)
  have hbr₁ : ∀ i ≤ L, pow2 (m * i) ≤ c₁ ∧
      betaRemFormula.Realize Empty.elim ![c₁, d₁, m * i, pow2 (m * i)] := fun i hi ↦
    pow2_le_of_expWitness hw₁ (mul_le_mul_of_nonneg_left hi zero_le)
  have hbr₂ : ∀ i ≤ L, pow2 (m' * i) ≤ c₂ ∧
      betaRemFormula.Realize Empty.elim ![c₂, d₂, m' * i, pow2 (m' * i)] := fun i hi ↦
    pow2_le_of_expWitness hw₂ (mul_le_mul_of_nonneg_left hi zero_le)
  have hbase : ψ.Realize Empty.elim (Fin.snoc u 0) := (hψ 0).mpr fun _ ↦ by
    obtain ⟨hc0, hbr0⟩ := hbr₂ 0 zero_le
    exact ⟨0, zero_le, ⟨pow2 (m' * 0), hc0, hbr0, pow2_pos _⟩,
      fun _ _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hstep : ∀ j : M, ψ.Realize Empty.elim (Fin.snoc u j) →
      ψ.Realize Empty.elim (Fin.snoc u (j + 1)) := fun j hj ↦ (hψ (j + 1)).mpr fun hj1 ↦ by
    have hjL : j < L := Order.add_one_le_iff.mp hj1
    obtain ⟨acc, _, ⟨pj, _, hbr_pj, hacc_pj⟩, hagree⟩ := (hψ j).mp hj hjL.le
    rw [betaRemFormula_unique hbr_pj (hbr₂ j hjL.le).2] at hacc_pj
    let yj : M := modM (divM code (pow2 (m * j))) B
    have hyj_lt : yj < B' :=
      (divMod_spec (a := divM code (pow2 (m * j))) (pow2_pos m)).1.trans_le hBB'
    let acc' : M := acc + yj * pow2 (m' * j)
    have hacc'_lt : acc' < pow2 (m' * (j + 1)) := calc
      acc' < pow2 (m' * j) + yj * pow2 (m' * j) := add_lt_add_of_lt_of_le hacc_pj le_rfl
      _ = (yj + 1) * pow2 (m' * j) := by ring
      _ ≤ B' * pow2 (m' * j) :=
          mul_le_mul_of_nonneg_right (Order.add_one_le_iff.mpr hyj_lt) (pow2_pos _).le
      _ = pow2 (m' * (j + 1)) := by rw [← pow2_add, mul_add, mul_one, add_comm m']
    obtain ⟨hcj1, hbrj1⟩ := hbr₂ (j + 1) hj1
    refine ⟨acc', hacc'_lt.le.trans (pow2_mono (mul_le_mul_of_nonneg_left hj1 zero_le)),
      ⟨pow2 (m' * (j + 1)), hcj1, hbrj1, hacc'_lt⟩, fun i _ hi ↦ ?_⟩
    obtain ⟨hc₁i, hbr₁i⟩ := hbr₁ i (hi.le.trans hj1)
    obtain ⟨hc₂i, hbr₂i⟩ := hbr₂ i (hi.le.trans hj1)
    refine ⟨pow2 (m * i), hc₁i, pow2 (m' * i), hc₂i, modM (divM code (pow2 (m * i))) B,
      (divMod_spec (a := divM code (pow2 (m * i))) (pow2_pos m)).1.le, hbr₁i, hbr₂i,
      (realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)).mpr rfl, ?_⟩
    rw [realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)]
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hi) with hlt | hij
    · obtain ⟨p, _, p', _, y, _, hp, hp', hdc, hda⟩ := hagree i hlt.le hlt
      rw [betaRemFormula_unique hp hbr₁i,
        realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)] at hdc
      rw [betaRemFormula_unique hp' hbr₂i,
        realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)] at hda
      have hsub := digit_concat_lt (m := m') (L₁ := j) (code₁ := acc) (code₂ := yj) hlt
      simpa only [acc'] using hsub.trans (hda.trans hdc.symm)
    · have hself := digit_concat_ge (m := m') (L₁ := j) (code₁ := acc) (code₂ := yj) (j := 0)
        hacc_pj
      simp only [add_zero, mul_zero, pow2_zero, divM_one_M] at hself
      rw [modM_of_lt hyj_lt] at hself
      rw [hij]
      exact hself
  obtain ⟨acc, _, ⟨pL, _, hbr_pL, hacc_lt⟩, hagree⟩ :=
    (hψ L).mp (realize_delta0_induction hψ_d0 u hbase hstep L) le_rfl
  rw [betaRemFormula_unique hbr_pL (hbr₂ L le_rfl).2] at hacc_lt
  refine ⟨acc, hacc_lt, fun i hi ↦ ?_⟩
  obtain ⟨p, _, p', _, y, _, hp, hp', hdc, hda⟩ := hagree i hi.le hi
  rw [betaRemFormula_unique hp (hbr₁ i hi.le).2,
    realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)] at hdc
  rw [betaRemFormula_unique hp' (hbr₂ i hi.le).2,
    realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)] at hda
  exact hda.trans hdc.symm

private lemma exists_base2mSeqFormula_concat {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] (L₁ w₁ L₂ w₂ : M) :
    ∃ w : M,
      (∀ i < L₁, ∀ y : M, base2mSeqFormula.Realize Empty.elim ![y, i, w] ↔
        base2mSeqFormula.Realize Empty.elim ![y, i, w₁]) ∧
      (∀ i < L₂, ∀ y : M, base2mSeqFormula.Realize Empty.elim ![y, L₁ + i, w] ↔
        base2mSeqFormula.Realize Empty.elim ![y, i, w₂]) := by
  obtain ⟨⟨m₁, code₁⟩, ⟨hp₁, _, _⟩, _⟩ := existsUnique_unpair_of_models_iDelta0 w₁
  obtain ⟨⟨m₂, code₂⟩, ⟨hp₂, _, _⟩, _⟩ := existsUnique_unpair_of_models_iDelta0 w₂
  let m' : M := max m₁ m₂
  obtain ⟨c₁', hc₁', hdig₁⟩ := exists_base2mSeqFormula_repack m₁ code₁ L₁ m' (le_max_left m₁ m₂)
  obtain ⟨c₂', _, hdig₂⟩ := exists_base2mSeqFormula_repack m₂ code₂ L₂ m' (le_max_right m₁ m₂)
  let code := c₁' + c₂' * pow2 (m' * L₁)
  obtain ⟨w, hpw⟩ := exists_pair_M m' code
  have hdec : ∀ (m₀ c₀ w₀ i y : M), pairFormula.Realize Empty.elim ![m₀, c₀, w₀] →
      (base2mSeqFormula.Realize Empty.elim ![y, i, w₀] ↔
        modM (divM c₀ (pow2 (m₀ * i))) (pow2 m₀) = y) := fun m₀ c₀ w₀ i y hp ↦
    ⟨fun h ↦ (base2mSeqFormula_unique h
        ((realize_base2mSeqFormula_iff _ i w₀).mpr ⟨m₀, c₀, hp, rfl⟩)).symm,
      fun h ↦ (realize_base2mSeqFormula_iff y i w₀).mpr ⟨m₀, c₀, hp, h⟩⟩
  refine ⟨w, fun i hi y ↦ ?_, fun i hi y ↦ ?_⟩
  · rw [hdec m' code w i y hpw, hdec m₁ code₁ w₁ i y hp₁,
      digit_concat_lt hi, hdig₁ i hi]
  · rw [hdec m' code w (L₁ + i) y hpw, hdec m₂ code₂ w₂ i y hp₂,
      digit_concat_ge hc₁', hdig₂ i hi]

/-- Quadruple lookup predicate `hasArithQuadFormula` (`&0 = L, &1 = W, &2 = c, &3 = k, &4 = e,
&5 = pol`) asserting that `(c, k, e, pol)` is packed via `quadPackFormula` at some index `i < L`
of the base-$2^m$ sequence `W`. -/
def hasArithQuadFormula : Language.arithmetic.BoundedFormula Empty 6 :=
  bdExLe (&0) (Term.lt (L := Language.arithmetic) (&6) (&0) ⊓
    bdExLe (&1) (
      base2mSeqFormula.substBound ![&7, &6, &1] ⊓
      quadPackFormula.substBound ![&2, &3, &4, &5, &7]))

theorem hasArithQuadFormula_def :
    hasArithQuadFormula =
      bdExLe (&0) (Term.lt (L := Language.arithmetic) (&6) (&0) ⊓
        bdExLe (&1) (
          base2mSeqFormula.substBound ![&7, &6, &1] ⊓
          quadPackFormula.substBound ![&2, &3, &4, &5, &7])) :=
  rfl

/-- Realization equivalence for `hasArithQuadFormula` in models of `iDelta0ExpTheory`. -/
@[simp, grind =] theorem realize_hasArithQuadFormula_iff {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    (L W c k e pol : M) :
    hasArithQuadFormula.Realize Empty.elim ![L, W, c, k, e, pol] ↔
      ∃ i < L, ∃ entry : M,
        base2mSeqFormula.Realize Empty.elim ![entry, i, W] ∧
        quadPackFormula.Realize Empty.elim ![c, k, e, pol, entry] := by
  have hb : ∀ i entry : M,
      (base2mSeqFormula.substBound ![&7, &6, &1]).Realize Empty.elim
          ![L, W, c, k, e, pol, i, entry] ∧
      (quadPackFormula.substBound ![&2, &3, &4, &5, &7]).Realize Empty.elim
          ![L, W, c, k, e, pol, i, entry] ↔
        base2mSeqFormula.Realize Empty.elim ![entry, i, W] ∧
        quadPackFormula.Realize Empty.elim ![c, k, e, pol, entry] := fun i entry ↦ by
    rw [realize_subst3_M, realize_subst5_M]
    rfl
  rw [hasArithQuadFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, Term.realize_lt, realize_bvar_M,
    snoc_vecCons_M, snoc_vecEmpty_M, hb]
  refine ⟨fun ⟨i, _, hi, entry, _, hseq, hq⟩ ↦ ⟨i, hi, entry, hseq, hq⟩,
    fun ⟨i, hi, entry, hseq, hq⟩ ↦
      ⟨i, hi.le, hi, entry, base2mSeqFormula_le hseq, hseq, hq⟩⟩

end QuadLookupAndConcat

/-! ### 2. Computable $\Sigma_n / \Pi_n$ Code Recognizers and Negation Code -/

section ArithHierarchyCoding

/-- Effective relation tag of `leSymb` in `Language.arithmetic`. -/
abbrev arithLeRelTag : ℕ :=
  ComputableLanguage.encodeRel (leSymb : Language.arithmetic.Relations 2)

/-- Computability of `(k, c)` coding a $\Sigma_n$-formula over `IsOrderDelta0` in
`Language.arithmetic`. -/
theorem computablePred_isArithSigmaCode (n : ℕ) :
    ComputablePred (fun p : ℕ × ℕ ↦
      isBoundedFormulaCode Language.arithmetic p.1 p.2 ∧
        arithSigmaDepthCode arithLeRelTag p.1 p.2 ≤ n) := by
  classical
  have hvalid := computablePred_isBoundedFormulaCode Language.arithmetic
  have hle : Computable (fun p : ℕ × ℕ ↦
      decide (arithSigmaDepthCode arithLeRelTag p.1 p.2 ≤ n)) :=
    (Primrec.nat_le.decide.comp (Primrec.fst.comp (primrec₂_arithDepthCode arithLeRelTag))
      (Primrec.const n)).to_comp
  exact Computable.computablePred
    ((Primrec.and.to_comp.comp hvalid.decide hle).of_eq fun p ↦ by simp)

/-- Computability of `(k, c)` coding a $\Pi_n$-formula over `IsOrderDelta0` in
`Language.arithmetic`. -/
theorem computablePred_isArithPiCode (n : ℕ) :
    ComputablePred (fun p : ℕ × ℕ ↦
      isBoundedFormulaCode Language.arithmetic p.1 p.2 ∧
        arithPiDepthCode arithLeRelTag p.1 p.2 ≤ n) := by
  classical
  have hvalid := computablePred_isBoundedFormulaCode Language.arithmetic
  have hle : Computable (fun p : ℕ × ℕ ↦
      decide (arithPiDepthCode arithLeRelTag p.1 p.2 ≤ n)) :=
    (Primrec.nat_le.decide.comp (Primrec.snd.comp (primrec₂_arithDepthCode arithLeRelTag))
      (Primrec.const n)).to_comp
  exact Computable.computablePred
    ((Primrec.and.to_comp.comp hvalid.decide hle).of_eq fun p ↦ by simp)

/-- Formula in `Language.arithmetic` strongly representing `(k, c)` being the Gödel code of a
$\Sigma_n$-formula over `IsOrderDelta0` in `k` free variables. -/
noncomputable def isArithSigmaCodeFormula (n : ℕ) : Language.arithmetic.BoundedFormula Empty 2 :=
  arithRepPred2 (computablePred_isArithSigmaCode n)

/-- Formula in `Language.arithmetic` strongly representing `(k, c)` being the Gödel code of a
$\Pi_n$-formula over `IsOrderDelta0` in `k` free variables. -/
noncomputable def isArithPiCodeFormula (n : ℕ) : Language.arithmetic.BoundedFormula Empty 2 :=
  arithRepPred2 (computablePred_isArithPiCode n)

/-- Formula in `Language.arithmetic` strongly representing the syntactic negation-code function
`Language.negCode`. -/
noncomputable def negArithCodeFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  arithRepFun1 primrec_negCode.to_comp

theorem realize_isArithSigmaCodeFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] (n k c : ℕ) :
    (isArithSigmaCodeFormula n).Realize Empty.elim ![(k : M), (c : M)] ↔
      ∃ φ : Language.arithmetic.BoundedFormula Empty k,
        Language.encodeBoundedFormula φ = c ∧ φ.IsArithSigma n := by
  have _ : M ⊨ theoryR := models_theoryR_of_models_paMinus M
  rw [isArithSigmaCodeFormula, ← evalNumeral_eq_natCast (M := M) k,
    ← evalNumeral_eq_natCast (M := M) c, realize_arithRepPred2, isBoundedFormulaCode_iff]
  refine ⟨fun ⟨⟨φ, hφ⟩, hle⟩ ↦ ⟨φ, hφ, ?_⟩, fun ⟨φ, hφ, hsig⟩ ↦ ⟨⟨φ, hφ⟩, ?_⟩⟩
  · dsimp only at hφ hle
    rwa [← hφ, arithSigmaDepthCode_encodeBoundedFormula] at hle
  · dsimp only at hφ ⊢
    rwa [← hφ, arithSigmaDepthCode_encodeBoundedFormula]

theorem realize_isArithPiCodeFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] (n k c : ℕ) :
    (isArithPiCodeFormula n).Realize Empty.elim ![(k : M), (c : M)] ↔
      ∃ φ : Language.arithmetic.BoundedFormula Empty k,
        Language.encodeBoundedFormula φ = c ∧ φ.IsArithPi n := by
  have _ : M ⊨ theoryR := models_theoryR_of_models_paMinus M
  rw [isArithPiCodeFormula, ← evalNumeral_eq_natCast (M := M) k,
    ← evalNumeral_eq_natCast (M := M) c, realize_arithRepPred2, isBoundedFormulaCode_iff]
  refine ⟨fun ⟨⟨φ, hφ⟩, hle⟩ ↦ ⟨φ, hφ, ?_⟩, fun ⟨φ, hφ, hpi⟩ ↦ ⟨⟨φ, hφ⟩, ?_⟩⟩
  · dsimp only at hφ hle
    rwa [← hφ, arithPiDepthCode_encodeBoundedFormula] at hle
  · dsimp only at hφ ⊢
    rwa [← hφ, arithPiDepthCode_encodeBoundedFormula]

theorem realize_negArithCodeFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] (c : ℕ) (y : M) :
    negArithCodeFormula.Realize Empty.elim ![(c : M), y] ↔ y = (Language.negCode c : M) := by
  have _ : M ⊨ theoryR := models_theoryR_of_models_paMinus M
  rw [negArithCodeFormula, ← evalNumeral_eq_natCast (M := M) c,
    ← evalNumeral_eq_natCast (M := M) (Language.negCode c),
    realize_arithRepFun1 primrec_negCode.to_comp M c y]

end ArithHierarchyCoding

/-! ### 3. Uniform $\Sigma_n$ Partial Satisfaction and Truth Predicates -/

section ArithPartialTruth

/-- Positive clause of `isArithWitnessTableFormula`
(`&0 = L, &1 = W, &2 = c', &3 = k', &4 = e', &5 = pol'`). -/
noncomputable def arithPosClause (n : ℕ)
    (sat : Language.arithmetic.BoundedFormula Empty 3) :
    Language.arithmetic.BoundedFormula Empty 6 :=
  (&5 =' 1) ⊓ (
    ((isArithSigmaCodeFormula n).substBound ![&3, &2] ⊓ sat.substBound ![&2, &3, &4]) ⊔
    ((isArithPiCodeFormula n).substBound ![&3, &2] ⊓
      ∃' (negArithCodeFormula.substBound ![&2, &6] ⊓ ∼(sat.substBound ![&6, &3, &4]))) ⊔
    bdExLe (&2) (bdExLe (&2)
      (isImpCodeArithFormula.substBound ![&2, &6, &7] ⊓
        (hasArithQuadFormula.substBound ![&0, &1, &6, &3, &4, 0] ⊔
         hasArithQuadFormula.substBound ![&0, &1, &7, &3, &4, 1]))))

/-- Negative clause of `isArithWitnessTableFormula`
(`&0 = L, &1 = W, &2 = c', &3 = k', &4 = e', &5 = pol'`). -/
noncomputable def arithNegClause (n : ℕ)
    (sat : Language.arithmetic.BoundedFormula Empty 3) :
    Language.arithmetic.BoundedFormula Empty 6 :=
  (&5 =' 0) ⊓ (
    ((isArithPiCodeFormula n).substBound ![&3, &2] ⊓
      ∃' (negArithCodeFormula.substBound ![&2, &6] ⊓ sat.substBound ![&6, &3, &4])) ⊔
    ((isArithSigmaCodeFormula n).substBound ![&3, &2] ⊓ ∼(sat.substBound ![&2, &3, &4])) ⊔
    bdExLe (&2) (bdExLe (&2)
      (isImpCodeArithFormula.substBound ![&2, &6, &7] ⊓
        hasArithQuadFormula.substBound ![&0, &1, &6, &3, &4, 1] ⊓
        hasArithQuadFormula.substBound ![&0, &1, &7, &3, &4, 0])) ⊔
    bdExLe (&2)
      (isAllCodeArithFormula.substBound ![&2, &6] ⊓
        ∃' ∃' (arithExtendEnvFormula.substBound ![&4, &7, &8] ⊓
          hasArithQuadFormula.substBound ![&0, &1, &6, &3 + 1, &8, 0])))

/-- Witness-table admissibility predicate `isArithWitnessTableFormula n sat(L, W)` checking
that every index `i < L` of the base-$2^m$ sequence `W` encodes a quadruple `(c', k', e', pol')`
justified by a $\Sigma_n / \Pi_n$ oracle leaf via `sat` or by $\Sigma_{n+1} / \Pi_{n+1}$
implication/universal witness decomposition inside `(L, W)`. -/
noncomputable def isArithWitnessTableFormula (n : ℕ)
    (sat : Language.arithmetic.BoundedFormula Empty 3) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  bdAllLe (&0) (Term.lt (L := Language.arithmetic) (&2) (&0) ⟹
    bdExLe (&1) (
      base2mSeqFormula.substBound ![&3, &2, &1] ⊓
      bdExLe (&3) (bdExLe (&3) (bdExLe (&3) (bdExLe (&3) (
        quadPackFormula.substBound ![&4, &5, &6, &7, &3] ⊓
        ((arithPosClause n sat).substBound ![&0, &1, &4, &5, &6, &7] ⊔
         (arithNegClause n sat).substBound ![&0, &1, &4, &5, &6, &7])))))))

private lemma realize_arithPosClause_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (n : ℕ) (sat : Language.arithmetic.BoundedFormula Empty 3)
    (L W c' k' e' pol' : M) :
    (arithPosClause n sat).Realize Empty.elim ![L, W, c', k', e', pol'] ↔
      pol' = 1 ∧
        (((isArithSigmaCodeFormula n).Realize Empty.elim ![k', c'] ∧
            sat.Realize Empty.elim ![c', k', e']) ∨
         ((isArithPiCodeFormula n).Realize Empty.elim ![k', c'] ∧
            ∃ nc : M, negArithCodeFormula.Realize Empty.elim ![c', nc] ∧
              ¬ sat.Realize Empty.elim ![nc, k', e']) ∨
         (∃ c₁ ≤ c', ∃ c₂ ≤ c',
            isImpCodeArithFormula.Realize Empty.elim ![c', c₁, c₂] ∧
            (hasArithQuadFormula.Realize Empty.elim ![L, W, c₁, k', e', 0] ∨
             hasArithQuadFormula.Realize Empty.elim ![L, W, c₂, k', e', 1]))) := by
  have ⟨_, _, v2, v3, v4, v5⟩ := vec_eval6 L W c' k' e' pol'
  simp only [arithPosClause, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    realize_bdExLe, realize_subst2_M, realize_subst3_M, realize_subst6_M, realize_zero,
    realize_one, realize_bvar_M, v2, v3, v4, v5, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ,
    or_assoc]

private lemma realize_arithNegClause_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (n : ℕ) (sat : Language.arithmetic.BoundedFormula Empty 3)
    (L W c' k' e' pol' : M) :
    (arithNegClause n sat).Realize Empty.elim ![L, W, c', k', e', pol'] ↔
      pol' = 0 ∧
        (((isArithPiCodeFormula n).Realize Empty.elim ![k', c'] ∧
            ∃ nc : M, negArithCodeFormula.Realize Empty.elim ![c', nc] ∧
              sat.Realize Empty.elim ![nc, k', e']) ∨
         ((isArithSigmaCodeFormula n).Realize Empty.elim ![k', c'] ∧
            ¬ sat.Realize Empty.elim ![c', k', e']) ∨
         (∃ c₁ ≤ c', ∃ c₂ ≤ c',
            isImpCodeArithFormula.Realize Empty.elim ![c', c₁, c₂] ∧
            hasArithQuadFormula.Realize Empty.elim ![L, W, c₁, k', e', 1] ∧
            hasArithQuadFormula.Realize Empty.elim ![L, W, c₂, k', e', 0]) ∨
         (∃ c₀ ≤ c',
            isAllCodeArithFormula.Realize Empty.elim ![c', c₀] ∧
            ∃ x e'' : M, arithExtendEnvFormula.Realize Empty.elim ![e', x, e''] ∧
              hasArithQuadFormula.Realize Empty.elim ![L, W, c₀, k' + 1, e'', 0])) := by
  have ⟨_, _, v2, v3, v4, v5⟩ := vec_eval6 L W c' k' e' pol'
  simp only [arithNegClause, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    realize_bdExLe, realize_subst2_M, realize_subst3_M, realize_subst6_M, realize_zero,
    realize_one, realize_add, realize_bvar_M, v2, v3, v4, v5, fin_snoc_eq_ite,
    Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
    vec_mk_zero, vec_mk_succ, and_assoc, or_assoc]
  rfl

private lemma realize_isArithWitnessTableFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    (n : ℕ) (sat : Language.arithmetic.BoundedFormula Empty 3) (L W : M) :
    (isArithWitnessTableFormula n sat).Realize Empty.elim ![L, W] ↔
      ∀ i < L, ∃ entry : M,
        base2mSeqFormula.Realize Empty.elim ![entry, i, W] ∧
        ∃ c' k' e' pol' : M,
          quadPackFormula.Realize Empty.elim ![c', k', e', pol', entry] ∧
          ((arithPosClause n sat).Realize Empty.elim ![L, W, c', k', e', pol'] ∨
           (arithNegClause n sat).Realize Empty.elim ![L, W, c', k', e', pol']) := by
  have hbody : ∀ i entry c' k' e' pol' : M,
      (quadPackFormula.substBound ![&4, &5, &6, &7, &3]).Realize Empty.elim
          ![L, W, i, entry, c', k', e', pol'] ∧
      (((arithPosClause n sat).substBound ![&0, &1, &4, &5, &6, &7]).Realize Empty.elim
          ![L, W, i, entry, c', k', e', pol'] ∨
       ((arithNegClause n sat).substBound ![&0, &1, &4, &5, &6, &7]).Realize Empty.elim
          ![L, W, i, entry, c', k', e', pol']) ↔
        quadPackFormula.Realize Empty.elim ![c', k', e', pol', entry] ∧
        ((arithPosClause n sat).Realize Empty.elim ![L, W, c', k', e', pol'] ∨
         (arithNegClause n sat).Realize Empty.elim ![L, W, c', k', e', pol']) := by
    intro i entry c' k' e' pol'
    rw [realize_subst5_M, realize_subst6_M, realize_subst6_M]
    rfl
  simp only [isArithWitnessTableFormula, realize_bdAllLe, BoundedFormula.realize_imp,
    Term.realize_lt, realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_subst3_M, realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  refine ⟨fun h i hi ↦ ?_, fun h i hiL hi ↦ ?_⟩
  · obtain ⟨entry, _, hseq, c', _, k', _, e', _, pol', _, hrest⟩ := h i hi.le hi
    obtain ⟨hq, hcl⟩ := (hbody i entry c' k' e' pol').mp hrest
    exact ⟨entry, hseq, c', k', e', pol', hq, hcl⟩
  · obtain ⟨entry, hseq, c', k', e', pol', hq, hcl⟩ := h i hi
    have hle := quadPack_le_M hq
    refine ⟨entry, base2mSeqFormula_le hseq, hseq, c', hle.1, k', hle.2.1, e', hle.2.2.1,
      pol', hle.2.2.2, (hbody i entry c' k' e' pol').mpr ⟨hq, hcl⟩⟩

private lemma arithWitnessClause_mono {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {n : ℕ} {sat : Language.arithmetic.BoundedFormula Empty 3}
    {L₁ W₁ L₂ W₂ c' k' e' pol' : M}
    (hsub : ∀ a b c d : M,
      hasArithQuadFormula.Realize Empty.elim ![L₁, W₁, a, b, c, d] →
      hasArithQuadFormula.Realize Empty.elim ![L₂, W₂, a, b, c, d])
    (h : (arithPosClause n sat).Realize Empty.elim ![L₁, W₁, c', k', e', pol'] ∨
      (arithNegClause n sat).Realize Empty.elim ![L₁, W₁, c', k', e', pol']) :
    (arithPosClause n sat).Realize Empty.elim ![L₂, W₂, c', k', e', pol'] ∨
      (arithNegClause n sat).Realize Empty.elim ![L₂, W₂, c', k', e', pol'] := by
  rcases h with hp | hn
  · left; rw [realize_arithPosClause_iff] at hp ⊢
    rcases hp with ⟨rfl, h | h | ⟨c₁, hc₁, c₂, hc₂, hi, hq⟩⟩
    · exact ⟨rfl, Or.inl h⟩
    · exact ⟨rfl, Or.inr (Or.inl h)⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨c₁, hc₁, c₂, hc₂, hi,
        hq.elim (Or.inl ∘ hsub _ _ _ _) (Or.inr ∘ hsub _ _ _ _)⟩)⟩
  · right; rw [realize_arithNegClause_iff] at hn ⊢
    rcases hn with ⟨rfl, h | h | ⟨c₁, hc₁, c₂, hc₂, hi, hq₁, hq₂⟩ |
        ⟨c₀, hc₀, ha, x, e'', hext, hq⟩⟩
    · exact ⟨rfl, Or.inl h⟩
    · exact ⟨rfl, Or.inr (Or.inl h)⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl
        ⟨c₁, hc₁, c₂, hc₂, hi, hsub _ _ _ _ hq₁, hsub _ _ _ _ hq₂⟩))⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨c₀, hc₀, ha, x, e'', hext, hsub _ _ _ _ hq⟩))⟩

private lemma isArithWitnessTableFormula_concat {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {n : ℕ} {sat : Language.arithmetic.BoundedFormula Empty 3} {L₁ W₁ L₂ W₂ : M}
    (hW₁ : (isArithWitnessTableFormula n sat).Realize Empty.elim ![L₁, W₁])
    (hW₂ : (isArithWitnessTableFormula n sat).Realize Empty.elim ![L₂, W₂]) :
    ∃ W : M,
      (isArithWitnessTableFormula n sat).Realize Empty.elim ![L₁ + L₂, W] ∧
      (∀ a b c d : M, hasArithQuadFormula.Realize Empty.elim ![L₁, W₁, a, b, c, d] →
        hasArithQuadFormula.Realize Empty.elim ![L₁ + L₂, W, a, b, c, d]) ∧
      (∀ a b c d : M, hasArithQuadFormula.Realize Empty.elim ![L₂, W₂, a, b, c, d] →
        hasArithQuadFormula.Realize Empty.elim ![L₁ + L₂, W, a, b, c, d]) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨W, hW_lt, hW_ge⟩ := exists_base2mSeqFormula_concat L₁ W₁ L₂ W₂
  have hsub₁ : ∀ a b c d : M, hasArithQuadFormula.Realize Empty.elim ![L₁, W₁, a, b, c, d] →
      hasArithQuadFormula.Realize Empty.elim ![L₁ + L₂, W, a, b, c, d] := fun a b c d hq ↦ by
    obtain ⟨i, hi, entry, hseq, hqp⟩ := (realize_hasArithQuadFormula_iff L₁ W₁ a b c d).mp hq
    exact (realize_hasArithQuadFormula_iff (L₁ + L₂) W a b c d).mpr
      ⟨i, hi.trans_le le_self_add, entry, (hW_lt i hi entry).mpr hseq, hqp⟩
  have hsub₂ : ∀ a b c d : M, hasArithQuadFormula.Realize Empty.elim ![L₂, W₂, a, b, c, d] →
      hasArithQuadFormula.Realize Empty.elim ![L₁ + L₂, W, a, b, c, d] := fun a b c d hq ↦ by
    obtain ⟨i, hi, entry, hseq, hqp⟩ := (realize_hasArithQuadFormula_iff L₂ W₂ a b c d).mp hq
    exact (realize_hasArithQuadFormula_iff (L₁ + L₂) W a b c d).mpr
      ⟨L₁ + i, add_lt_add_right hi L₁, entry, (hW_ge i hi entry).mpr hseq, hqp⟩
  refine ⟨W, (realize_isArithWitnessTableFormula_iff n sat (L₁ + L₂) W).mpr fun i hi ↦ ?_,
    hsub₁, hsub₂⟩
  rcases lt_or_ge i L₁ with hlt | hge
  · obtain ⟨entry, hseq, c', k', e', pol', hqp, hcl⟩ :=
      (realize_isArithWitnessTableFormula_iff n sat L₁ W₁).mp hW₁ i hlt
    exact ⟨entry, (hW_lt i hlt entry).mpr hseq, c', k', e', pol', hqp,
      arithWitnessClause_mono hsub₁ hcl⟩
  · obtain ⟨d, rfl⟩ := exists_add_of_le hge
    have hd : d < L₂ := lt_of_add_lt_add_left hi
    obtain ⟨entry, hseq, c', k', e', pol', hqp, hcl⟩ :=
      (realize_isArithWitnessTableFormula_iff n sat L₂ W₂).mp hW₂ d hd
    exact ⟨entry, (hW_ge d hd entry).mpr hseq, c', k', e', pol', hqp,
      arithWitnessClause_mono hsub₂ hcl⟩

private lemma isArithWitnessTableFormula_extend {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {n : ℕ} {sat : Language.arithmetic.BoundedFormula Empty 3}
    {L₀ W₀ c₀ k₀ e₀ pol₀ : M}
    (hW₀ : (isArithWitnessTableFormula n sat).Realize Empty.elim ![L₀, W₀])
    (hcl : ∀ W : M,
      (∀ a b c d : M, hasArithQuadFormula.Realize Empty.elim ![L₀, W₀, a, b, c, d] →
        hasArithQuadFormula.Realize Empty.elim ![L₀ + 1, W, a, b, c, d]) →
      (arithPosClause n sat).Realize Empty.elim ![L₀ + 1, W, c₀, k₀, e₀, pol₀] ∨
      (arithNegClause n sat).Realize Empty.elim ![L₀ + 1, W, c₀, k₀, e₀, pol₀]) :
    ∃ W : M,
      (isArithWitnessTableFormula n sat).Realize Empty.elim ![L₀ + 1, W] ∧
      hasArithQuadFormula.Realize Empty.elim ![L₀ + 1, W, c₀, k₀, e₀, pol₀] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨q₀, hq₀⟩ := exists_quadPack_M c₀ k₀ e₀ pol₀
  obtain ⟨W, hW⟩ := exists_base2mSeqFormula_extend W₀ q₀ L₀
  have hsub : ∀ a b c d : M, hasArithQuadFormula.Realize Empty.elim ![L₀, W₀, a, b, c, d] →
      hasArithQuadFormula.Realize Empty.elim ![L₀ + 1, W, a, b, c, d] := fun a b c d hq ↦ by
    obtain ⟨i, hi, entry, hseq, hqp⟩ := (realize_hasArithQuadFormula_iff L₀ W₀ a b c d).mp hq
    exact (realize_hasArithQuadFormula_iff (L₀ + 1) W a b c d).mpr
      ⟨i, hi.trans_le le_self_add, entry, (hW i hi.le entry).mpr (Or.inl ⟨hi, hseq⟩), hqp⟩
  refine ⟨W, (realize_isArithWitnessTableFormula_iff n sat (L₀ + 1) W).mpr fun i hi ↦ ?_,
    (realize_hasArithQuadFormula_iff (L₀ + 1) W c₀ k₀ e₀ pol₀).mpr
      ⟨L₀, lt_add_of_pos_right _ zero_lt_one, q₀,
        (hW L₀ le_rfl q₀).mpr (Or.inr ⟨rfl, rfl⟩), hq₀⟩⟩
  rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hi) with hlt | hiL
  · obtain ⟨entry, hseq, c', k', e', pol', hqp, hcl'⟩ :=
      (realize_isArithWitnessTableFormula_iff n sat L₀ W₀).mp hW₀ i hlt
    exact ⟨entry, (hW i hlt.le entry).mpr (Or.inl ⟨hlt, hseq⟩), c', k', e', pol', hqp,
      arithWitnessClause_mono hsub hcl'⟩
  · rw [hiL]
    exact ⟨q₀, (hW L₀ le_rfl q₀).mpr (Or.inr ⟨rfl, rfl⟩), c₀, k₀, e₀, pol₀, hq₀, hcl W hsub⟩

private lemma isArithWitnessTableFormula_singleton {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {n : ℕ} {sat : Language.arithmetic.BoundedFormula Empty 3} {c₀ k₀ e₀ pol₀ : M}
    (hcl : ∀ W : M,
      (arithPosClause n sat).Realize Empty.elim ![1, W, c₀, k₀, e₀, pol₀] ∨
      (arithNegClause n sat).Realize Empty.elim ![1, W, c₀, k₀, e₀, pol₀]) :
    ∃ W : M,
      (isArithWitnessTableFormula n sat).Realize Empty.elim ![1, W] ∧
      hasArithQuadFormula.Realize Empty.elim ![1, W, c₀, k₀, e₀, pol₀] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hW0 : (isArithWitnessTableFormula n sat).Realize Empty.elim ![(0 : M), (0 : M)] :=
    (realize_isArithWitnessTableFormula_iff n sat 0 0).mpr fun _ hi ↦
      absurd hi (not_lt_of_ge zero_le)
  obtain ⟨W, hW, hq⟩ := isArithWitnessTableFormula_extend (L₀ := (0 : M)) (W₀ := (0 : M)) hW0
    (c₀ := c₀) (k₀ := k₀) (e₀ := e₀) (pol₀ := pol₀)
    fun W _ ↦ by simpa only [zero_add] using hcl W
  exact ⟨W, by simpa only [zero_add] using hW, by simpa only [zero_add] using hq⟩

/-- Uniform $\Sigma_n$ partial satisfaction formula `arithSigmaSatFormula n(c, k, e)` in
`Language.arithmetic` over `IsArithEnv` environments. -/
noncomputable def arithSigmaSatFormula : ℕ → Language.arithmetic.BoundedFormula Empty 3
  | 0 => arithDelta0SatFormula.substBound ![&0, &2]
  | n + 1 =>
    ∃' ∃' (
      (isArithWitnessTableFormula n (arithSigmaSatFormula n)).substBound ![&3, &4] ⊓
      hasArithQuadFormula.substBound ![&3, &4, &0, &1, &2, 1])

@[simp] theorem arithSigmaSatFormula_zero :
    arithSigmaSatFormula 0 = arithDelta0SatFormula.substBound ![&0, &2] :=
  rfl

theorem arithSigmaSatFormula_succ (n : ℕ) :
    arithSigmaSatFormula (n + 1) =
      ∃' ∃' (
        (isArithWitnessTableFormula n (arithSigmaSatFormula n)).substBound ![&3, &4] ⊓
        hasArithQuadFormula.substBound ![&3, &4, &0, &1, &2, 1]) :=
  rfl

/-- Uniform $\Sigma_n$ partial satisfaction theorem in `iDelta0ExpTheory`. -/
theorem realize_arithSigmaSatFormula_iff
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ iDelta0ExpTheory] :
    ∀ (n : ℕ) {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k},
      φ.IsArithSigma n → ∀ {xs : Fin k → M} {e : M}, IsArithEnv xs e →
      ((arithSigmaSatFormula n).Realize Empty.elim
          ![((Language.encodeBoundedFormula φ : ℕ) : M), (k : M), e] ↔
        φ.Realize Empty.elim xs)
  | 0, k, φ, hφ, xs, e, he => by
    rw [arithSigmaSatFormula_zero, realize_subst2_M]
    exact realize_arithDelta0SatFormula_iff ((isArithSigma_zero_iff φ).1 hφ) he
  | n + 1, k, φ, hφ, xs, e, he => by
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    have ih : ∀ {k' : ℕ} {ψ : Language.arithmetic.BoundedFormula Empty k'}, ψ.IsArithSigma n →
        ∀ {ys : Fin k' → M} {e' : M}, IsArithEnv ys e' →
        ((arithSigmaSatFormula n).Realize Empty.elim
            ![((Language.encodeBoundedFormula ψ : ℕ) : M), (k' : M), e'] ↔
          ψ.Realize Empty.elim ys) := by
      intro k' ψ hψ ys e' he'
      exact realize_arithSigmaSatFormula_iff n hψ he'
    have ih_pi : ∀ {k' : ℕ} {ψ : Language.arithmetic.BoundedFormula Empty k'}, ψ.IsArithPi n →
        ∀ {ys : Fin k' → M} {e' : M}, IsArithEnv ys e' →
        ((arithSigmaSatFormula n).Realize Empty.elim
            ![((Language.negCode (Language.encodeBoundedFormula ψ) : ℕ) : M), (k' : M), e'] ↔
          ¬ ψ.Realize Empty.elim ys) := by
      intro k' ψ hψ ys e' he'
      rw [← Language.encodeBoundedFormula_not, ih hψ.not he', BoundedFormula.realize_not]
    have hsound : ∀ {L W : M},
        (isArithWitnessTableFormula n (arithSigmaSatFormula n)).Realize Empty.elim ![L, W] →
        ∀ (C : ℕ) {k' : ℕ} {ψ : Language.arithmetic.BoundedFormula Empty k'}
          (ys : Fin k' → M) {e' : M}, IsArithEnv ys e' →
          Language.encodeBoundedFormula ψ = C →
          (ψ.IsArithSigma (n + 1) →
            hasArithQuadFormula.Realize Empty.elim ![L, W, (C : M), (k' : M), e', 1] →
            ψ.Realize Empty.elim ys) ∧
          (ψ.IsArithPi (n + 1) →
            hasArithQuadFormula.Realize Empty.elim ![L, W, (C : M), (k' : M), e', 0] →
            ¬ ψ.Realize Empty.elim ys) := by
      intro L W hW C
      induction C using Nat.strong_induction_on with
      | ind C ihC =>
        intro k' ψ ys e' he' hC
        have hstep_clause : ∀ {pol : M},
            hasArithQuadFormula.Realize Empty.elim ![L, W, (C : M), (k' : M), e', pol] →
            (arithPosClause n (arithSigmaSatFormula n)).Realize Empty.elim
              ![L, W, (C : M), (k' : M), e', pol] ∨
            (arithNegClause n (arithSigmaSatFormula n)).Realize Empty.elim
              ![L, W, (C : M), (k' : M), e', pol] := fun hq ↦ by
          obtain ⟨i, hi, entry, hseq, hqp⟩ := (realize_hasArithQuadFormula_iff _ _ _ _ _ _).mp hq
          obtain ⟨entry', hseq', c', k'', e'', pol', hqp', hcl⟩ :=
            (realize_isArithWitnessTableFormula_iff n _ L W).mp hW i hi
          obtain rfl : entry' = entry := base2mSeqFormula_unique hseq' hseq
          obtain ⟨rfl, rfl, rfl, rfl⟩ := quadPack_inj_M hqp' hqp
          exact hcl
        have step_pos :
            ψ.IsArithSigma (n + 1) →
            hasArithQuadFormula.Realize Empty.elim ![L, W, (C : M), (k' : M), e', 1] →
            ψ.Realize Empty.elim ys := by
          intro hsig hq
          rcases hstep_clause hq with hp | hn
          · rw [realize_arithPosClause_iff] at hp
            rcases hp.2 with ⟨hsig', _⟩ | ⟨hpi', nc, hnc, hnsat⟩ |
                ⟨c₁, _, c₂, _, himp, hor⟩
            · obtain ⟨ψ', hψ', hψ's⟩ := (realize_isArithSigmaCodeFormula_iff n k' C).mp hsig'
              obtain rfl : ψ' = ψ := Language.encodeBoundedFormula_injective (hψ'.trans hC.symm)
              exact (ih hψ's he').mp (by rwa [hC])
            · obtain ⟨ψ', hψ', hψ'p⟩ := (realize_isArithPiCodeFormula_iff n k' C).mp hpi'
              obtain rfl : ψ' = ψ := Language.encodeBoundedFormula_injective (hψ'.trans hC.symm)
              obtain rfl := (realize_negArithCodeFormula_iff C nc).mp hnc
              exact by_contra fun hnot ↦
                hnsat (by have h := (ih_pi hψ'p he').mpr hnot; rwa [hC] at h)
            · obtain ⟨a, b, rfl, rfl, hCa⟩ := isImpCodeArith_iff.mp himp
              cases ψ with
              | falsum =>
                have h0 : C.unpair.1 = 0 := by rw [← hC]; rfl
                have h3 : C.unpair.1 = 3 := by rw [hCa, Language.impCode_def, Nat.unpair_pair]
                omega
              | equal _ _ =>
                have h1 : C.unpair.1 = 1 := by
                  rw [← hC, Language.encodeBoundedFormula_equal, Language.equalCode_def,
                    Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, Language.impCode_def, Nat.unpair_pair]
                omega
              | rel _ _ =>
                have h2 : C.unpair.1 = 2 := by
                  rw [← hC, Language.encodeBoundedFormula_rel, Language.relCode_def,
                    Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, Language.impCode_def, Nat.unpair_pair]
                omega
              | all _ =>
                have h4 : C.unpair.1 = 4 := by
                  rw [← hC, Language.encodeBoundedFormula_all, Language.allCode_def,
                    Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, Language.impCode_def, Nat.unpair_pair]
                omega
              | imp ψ₁ ψ₂ =>
                rw [Language.encodeBoundedFormula_imp, Language.impCode_def] at hC
                rw [hCa, Language.impCode_def, Nat.pair_eq_pair] at hC
                obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hC.2
                obtain ⟨h1, h2⟩ := isArithSigma_imp_split hsig
                rw [BoundedFormula.realize_imp]
                rcases hor with hq₁ | hq₂
                · exact fun hψ₁ ↦ False.elim
                    ((ihC _ (hCa ▸ Language.lt_impCode_left _ _) ys he' rfl).2 h1 hq₁ hψ₁)
                · exact fun _ ↦
                    (ihC _ (hCa ▸ Language.lt_impCode_right _ _) ys he' rfl).1 h2 hq₂
          · rw [realize_arithNegClause_iff] at hn
            exact absurd hn.1 one_ne_zero
        have step_neg :
            ψ.IsArithPi (n + 1) →
            hasArithQuadFormula.Realize Empty.elim ![L, W, (C : M), (k' : M), e', 0] →
            ¬ ψ.Realize Empty.elim ys := by
          intro hpi hq
          rcases hstep_clause hq with hp | hn
          · rw [realize_arithPosClause_iff] at hp
            exact absurd hp.1 zero_ne_one
          · rw [realize_arithNegClause_iff] at hn
            rcases hn.2 with ⟨hpi', nc, hnc, _⟩ | ⟨hsig', hnsat⟩ |
                ⟨c₁, _, c₂, _, himp, hq₁, hq₂⟩ | ⟨c₀, _, hall, x, e'', hext, hq₀⟩
            · obtain ⟨ψ', hψ', hψ'p⟩ := (realize_isArithPiCodeFormula_iff n k' C).mp hpi'
              obtain rfl : ψ' = ψ := Language.encodeBoundedFormula_injective (hψ'.trans hC.symm)
              obtain rfl := (realize_negArithCodeFormula_iff C nc).mp hnc
              exact (ih_pi hψ'p he').mp (by rwa [hC])
            · obtain ⟨ψ', hψ', hψ's⟩ := (realize_isArithSigmaCodeFormula_iff n k' C).mp hsig'
              obtain rfl : ψ' = ψ := Language.encodeBoundedFormula_injective (hψ'.trans hC.symm)
              exact fun hψy ↦ hnsat (by have h := (ih hψ's he').mpr hψy; rwa [hC] at h)
            · obtain ⟨a, b, rfl, rfl, hCa⟩ := isImpCodeArith_iff.mp himp
              cases ψ with
              | falsum =>
                have h0 : C.unpair.1 = 0 := by rw [← hC]; rfl
                have h3 : C.unpair.1 = 3 := by rw [hCa, Language.impCode_def, Nat.unpair_pair]
                omega
              | equal _ _ =>
                have h1 : C.unpair.1 = 1 := by
                  rw [← hC, Language.encodeBoundedFormula_equal, Language.equalCode_def,
                    Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, Language.impCode_def, Nat.unpair_pair]
                omega
              | rel _ _ =>
                have h2 : C.unpair.1 = 2 := by
                  rw [← hC, Language.encodeBoundedFormula_rel, Language.relCode_def,
                    Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, Language.impCode_def, Nat.unpair_pair]
                omega
              | all _ =>
                have h4 : C.unpair.1 = 4 := by
                  rw [← hC, Language.encodeBoundedFormula_all, Language.allCode_def,
                    Nat.unpair_pair]
                have h3 : C.unpair.1 = 3 := by rw [hCa, Language.impCode_def, Nat.unpair_pair]
                omega
              | imp ψ₁ ψ₂ =>
                rw [Language.encodeBoundedFormula_imp, Language.impCode_def] at hC
                rw [hCa, Language.impCode_def, Nat.pair_eq_pair] at hC
                obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hC.2
                rw [BoundedFormula.realize_imp]
                rcases isArithPi_imp_split hpi with ⟨h1, h2⟩ | ⟨rfl, hnd0, θ, hθ⟩
                · intro himp'
                  exact (ihC _ (hCa ▸ Language.lt_impCode_right _ _) ys he' rfl).2 h2 hq₂
                    (himp' ((ihC _ (hCa ▸ Language.lt_impCode_left _ _) ys he' rfl).1 h1 hq₁))
                · exfalso
                  obtain ⟨i₁, hi₁, entry₁, hseq₁, hqp₁⟩ :=
                    (realize_hasArithQuadFormula_iff _ _ _ _ _ _).mp hq₁
                  obtain ⟨entry₁', hseq₁', c₁', k₁', e₁', pol₁', hqp₁', hcl₁⟩ :=
                    (realize_isArithWitnessTableFormula_iff 0 _ L W).mp hW i₁ hi₁
                  obtain rfl : entry₁' = entry₁ := base2mSeqFormula_unique hseq₁' hseq₁
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := quadPack_inj_M hqp₁' hqp₁
                  rcases hcl₁ with hp₁ | hn₁
                  · rw [realize_arithPosClause_iff] at hp₁
                    rcases hp₁.2 with ⟨hsig₁, _⟩ | ⟨hpi₁, _⟩ | ⟨_, _, _, _, himp₁, _⟩
                    · obtain ⟨ψ₁', hψ₁', hψ₁'s⟩ :=
                        (realize_isArithSigmaCodeFormula_iff 0 k' _).mp hsig₁
                      have hψ₁_eq : ψ₁' = ψ₁ := Language.encodeBoundedFormula_injective hψ₁'
                      exact hnd0 (hψ₁_eq ▸ (isArithSigma_zero_iff ψ₁').1 hψ₁'s)
                    · obtain ⟨ψ₁', hψ₁', hψ₁'p⟩ :=
                        (realize_isArithPiCodeFormula_iff 0 k' _).mp hpi₁
                      have hψ₁_eq : ψ₁' = ψ₁ := Language.encodeBoundedFormula_injective hψ₁'
                      exact hnd0 (hψ₁_eq ▸ (isArithPi_zero_iff ψ₁').1 hψ₁'p)
                    · obtain ⟨u, v, _, _, hCu⟩ := isImpCodeArith_iff.mp himp₁
                      have h4 : (Language.encodeBoundedFormula ψ₁).unpair.1 = 4 := by
                        rw [hθ, Language.encodeBoundedFormula_all, Language.allCode_def,
                          Nat.unpair_pair]
                      have h3 : (Language.encodeBoundedFormula ψ₁).unpair.1 = 3 := by
                        rw [hCu, Language.impCode_def, Nat.unpair_pair]
                      omega
                  · rw [realize_arithNegClause_iff] at hn₁
                    exact absurd hn₁.1 one_ne_zero
            · obtain ⟨a, rfl, hCa⟩ := isAllCodeArith_iff.mp hall
              cases ψ with
              | falsum =>
                have h0 : C.unpair.1 = 0 := by rw [← hC]; rfl
                have h4 : C.unpair.1 = 4 := by rw [hCa, Language.allCode_def, Nat.unpair_pair]
                omega
              | equal _ _ =>
                have h1 : C.unpair.1 = 1 := by
                  rw [← hC, Language.encodeBoundedFormula_equal, Language.equalCode_def,
                    Nat.unpair_pair]
                have h4 : C.unpair.1 = 4 := by rw [hCa, Language.allCode_def, Nat.unpair_pair]
                omega
              | rel _ _ =>
                have h2 : C.unpair.1 = 2 := by
                  rw [← hC, Language.encodeBoundedFormula_rel, Language.relCode_def,
                    Nat.unpair_pair]
                have h4 : C.unpair.1 = 4 := by rw [hCa, Language.allCode_def, Nat.unpair_pair]
                omega
              | imp _ _ =>
                have h3 : C.unpair.1 = 3 := by
                  rw [← hC, Language.encodeBoundedFormula_imp, Language.impCode_def,
                    Nat.unpair_pair]
                have h4 : C.unpair.1 = 4 := by rw [hCa, Language.allCode_def, Nat.unpair_pair]
                omega
              | all ψ₀ =>
                rw [Language.encodeBoundedFormula_all, Language.allCode_def] at hC
                rw [hCa, Language.allCode_def, Nat.pair_eq_pair] at hC
                obtain rfl : Language.encodeBoundedFormula ψ₀ = a := hC.2
                have he'' : IsArithEnv (Fin.snoc ys x) e'' :=
                  (realize_arithExtendEnvFormula_iff he').mp hext
                have h0 : ψ₀.IsArithPi (n + 1) := isArithPi_of_all hpi
                rw [BoundedFormula.realize_all]
                intro hall'
                exact (ihC _ (hCa ▸ Language.lt_allCode _) (Fin.snoc ys x) he'' rfl).2 h0
                  (by simpa [Nat.cast_add, Nat.cast_one] using hq₀) (hall' x)
        exact ⟨step_pos, step_neg⟩
    have hcompl : ∀ (C : ℕ) {k' : ℕ} {ψ : Language.arithmetic.BoundedFormula Empty k'}
        (ys : Fin k' → M) {e' : M}, IsArithEnv ys e' →
        Language.encodeBoundedFormula ψ = C →
        (ψ.IsArithSigma (n + 1) → ψ.Realize Empty.elim ys → ∃ L W : M,
          (isArithWitnessTableFormula n (arithSigmaSatFormula n)).Realize Empty.elim ![L, W] ∧
          hasArithQuadFormula.Realize Empty.elim ![L, W, (C : M), (k' : M), e', 1]) ∧
        (ψ.IsArithPi (n + 1) → ¬ ψ.Realize Empty.elim ys → ∃ L W : M,
          (isArithWitnessTableFormula n (arithSigmaSatFormula n)).Realize Empty.elim ![L, W] ∧
          hasArithQuadFormula.Realize Empty.elim ![L, W, (C : M), (k' : M), e', 0]) := by
      intro C
      induction C using Nat.strong_induction_on with
      | ind C ihC =>
        intro k' ψ ys e' he' hC
        let mkLeafPos : ψ.IsArithSigma n → ψ.Realize Empty.elim ys → ∃ L W : M,
            (isArithWitnessTableFormula n (arithSigmaSatFormula n)).Realize Empty.elim ![L, W] ∧
            hasArithQuadFormula.Realize Empty.elim ![L, W, (C : M), (k' : M), e', 1] :=
          fun hsig hys ↦ by
            obtain ⟨W, hW, hq⟩ := isArithWitnessTableFormula_singleton
              (n := n) (sat := arithSigmaSatFormula n)
              (c₀ := (C : M)) (k₀ := (k' : M)) (e₀ := e') (pol₀ := 1) fun W ↦ by
                left; rw [realize_arithPosClause_iff]
                exact ⟨rfl, Or.inl ⟨(realize_isArithSigmaCodeFormula_iff n k' C).mpr ⟨ψ, hC, hsig⟩,
                  hC ▸ (ih hsig he').mpr hys⟩⟩
            exact ⟨1, W, hW, hq⟩
        let mkLeafNeg : ψ.IsArithPi n → ¬ ψ.Realize Empty.elim ys → ∃ L W : M,
            (isArithWitnessTableFormula n (arithSigmaSatFormula n)).Realize Empty.elim ![L, W] ∧
            hasArithQuadFormula.Realize Empty.elim ![L, W, (C : M), (k' : M), e', 0] :=
          fun hpi hnys ↦ by
            obtain ⟨W, hW, hq⟩ := isArithWitnessTableFormula_singleton
              (n := n) (sat := arithSigmaSatFormula n)
              (c₀ := (C : M)) (k₀ := (k' : M)) (e₀ := e') (pol₀ := 0) fun W ↦ by
                right; rw [realize_arithNegClause_iff]
                exact ⟨rfl, Or.inl ⟨(realize_isArithPiCodeFormula_iff n k' C).mpr ⟨ψ, hC, hpi⟩,
                  (Language.negCode C : M), (realize_negArithCodeFormula_iff C _).mpr rfl,
                  hC ▸ (ih_pi hpi he').mpr hnys⟩⟩
            exact ⟨1, W, hW, hq⟩
        cases ψ with
        | falsum =>
          exact ⟨fun _ h ↦ mkLeafPos (IsOrderDelta0.falsum.isArithSigma n) h,
            fun _ h ↦ mkLeafNeg (IsOrderDelta0.falsum.isArithPi n) h⟩
        | equal t₁ t₂ =>
          exact ⟨fun _ h ↦ mkLeafPos ((IsAtomic.equal t₁ t₂).isOrderDelta0.isArithSigma n) h,
            fun _ h ↦ mkLeafNeg ((IsAtomic.equal t₁ t₂).isOrderDelta0.isArithPi n) h⟩
        | rel R ts =>
          exact ⟨fun _ h ↦ mkLeafPos ((IsAtomic.rel R ts).isOrderDelta0.isArithSigma n) h,
            fun _ h ↦ mkLeafNeg ((IsAtomic.rel R ts).isOrderDelta0.isArithPi n) h⟩
        | imp ψ₁ ψ₂ =>
          by_cases hd : (ψ₁.imp ψ₂).IsOrderDelta0
          · exact ⟨fun _ h ↦ mkLeafPos (hd.isArithSigma n) h,
              fun _ h ↦ mkLeafNeg (hd.isArithPi n) h⟩
          · set c₁ := Language.encodeBoundedFormula ψ₁
            set c₂ := Language.encodeBoundedFormula ψ₂
            have hCimp : C = Language.impCode c₁ c₂ :=
              hC.symm.trans (Language.encodeBoundedFormula_imp ψ₁ ψ₂)
            have hlt₁ : c₁ < C := hCimp ▸ Language.lt_impCode_left c₁ c₂
            have hlt₂ : c₂ < C := hCimp ▸ Language.lt_impCode_right c₁ c₂
            have himp_code : isImpCodeArithFormula.Realize Empty.elim
                ![(C : M), (c₁ : M), (c₂ : M)] :=
              isImpCodeArith_iff.mpr ⟨c₁, c₂, rfl, rfl, hCimp⟩
            refine ⟨fun hsig hys ↦ ?_, fun hpi hnys ↦ ?_⟩
            · rw [isArithSigma_iff, arithSigmaDepth_imp_of_not hd] at hsig
              have h1 : ψ₁.IsArithPi (n + 1) := le_trans (le_max_left _ _) hsig
              have h2 : ψ₂.IsArithSigma (n + 1) := le_trans (le_max_right _ _) hsig
              rw [BoundedFormula.realize_imp, imp_iff_not_or] at hys
              rcases hys with hn₁ | h₂
              · obtain ⟨L₀, W₀, hW₀, hqW₀⟩ := (ihC c₁ hlt₁ ys he' rfl).2 h1 hn₁
                obtain ⟨W, hW, hq⟩ := isArithWitnessTableFormula_extend hW₀
                  (c₀ := (C : M)) (k₀ := (k' : M)) (e₀ := e') (pol₀ := 1) fun W hsub ↦ by
                    left; rw [realize_arithPosClause_iff]
                    exact ⟨rfl, Or.inr (Or.inr ⟨(c₁ : M), natCast_strictMono_M.monotone hlt₁.le,
                      (c₂ : M), natCast_strictMono_M.monotone hlt₂.le, himp_code,
                      Or.inl (hsub _ _ _ _ hqW₀)⟩)⟩
                exact ⟨L₀ + 1, W, hW, hq⟩
              · obtain ⟨L₀, W₀, hW₀, hqW₀⟩ := (ihC c₂ hlt₂ ys he' rfl).1 h2 h₂
                obtain ⟨W, hW, hq⟩ := isArithWitnessTableFormula_extend hW₀
                  (c₀ := (C : M)) (k₀ := (k' : M)) (e₀ := e') (pol₀ := 1) fun W hsub ↦ by
                    left; rw [realize_arithPosClause_iff]
                    exact ⟨rfl, Or.inr (Or.inr ⟨(c₁ : M), natCast_strictMono_M.monotone hlt₁.le,
                      (c₂ : M), natCast_strictMono_M.monotone hlt₂.le, himp_code,
                      Or.inr (hsub _ _ _ _ hqW₀)⟩)⟩
                exact ⟨L₀ + 1, W, hW, hq⟩
            · rw [isArithPi_iff, arithPiDepth_imp_of_not hd] at hpi
              have h1 : ψ₁.IsArithSigma (n + 1) := le_trans (le_max_left _ _) hpi
              have h2 : ψ₂.IsArithPi (n + 1) := le_trans (le_max_right _ _) hpi
              rw [BoundedFormula.realize_imp, not_imp] at hnys
              obtain ⟨L₁, W₁, hW₁, hqW₁⟩ := (ihC c₁ hlt₁ ys he' rfl).1 h1 hnys.1
              obtain ⟨L₂, W₂, hW₂, hqW₂⟩ := (ihC c₂ hlt₂ ys he' rfl).2 h2 hnys.2
              obtain ⟨W₁₂, hW₁₂, hsub₁, hsub₂⟩ := isArithWitnessTableFormula_concat hW₁ hW₂
              obtain ⟨W, hW, hq⟩ := isArithWitnessTableFormula_extend hW₁₂
                (c₀ := (C : M)) (k₀ := (k' : M)) (e₀ := e') (pol₀ := 0) fun W hsub ↦ by
                  right; rw [realize_arithNegClause_iff]
                  exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨(c₁ : M),
                    natCast_strictMono_M.monotone hlt₁.le,
                    (c₂ : M), natCast_strictMono_M.monotone hlt₂.le, himp_code,
                    hsub _ _ _ _ (hsub₁ _ _ _ _ hqW₁), hsub _ _ _ _ (hsub₂ _ _ _ _ hqW₂)⟩))⟩
              exact ⟨L₁ + L₂ + 1, W, hW, hq⟩
        | all ψ₀ =>
          refine ⟨fun hsig hys ↦ ?_, fun hpi hnys ↦ ?_⟩
          · rcases isArithPi_of_isArithSigma_all hsig with hsig_n | hpi_n
            · exact mkLeafPos hsig_n hys
            · obtain ⟨W, hW, hq⟩ := isArithWitnessTableFormula_singleton
                (n := n) (sat := arithSigmaSatFormula n)
                (c₀ := (C : M)) (k₀ := (k' : M)) (e₀ := e') (pol₀ := 1) fun W ↦ by
                  left; rw [realize_arithPosClause_iff]
                  exact ⟨rfl, Or.inr (Or.inl ⟨(realize_isArithPiCodeFormula_iff n k' C).mpr
                    ⟨ψ₀.all, hC, hpi_n⟩, (Language.negCode C : M),
                    (realize_negArithCodeFormula_iff C _).mpr rfl,
                    fun hnot ↦ ((ih_pi hpi_n he').mp (hC ▸ hnot)) hys⟩)⟩
              exact ⟨1, W, hW, hq⟩
          · set c₀ := Language.encodeBoundedFormula ψ₀
            have hCall : C = Language.allCode c₀ :=
              hC.symm.trans (Language.encodeBoundedFormula_all ψ₀)
            have hlt₀ : c₀ < C := hCall ▸ Language.lt_allCode c₀
            rw [BoundedFormula.realize_all, not_forall] at hnys
            obtain ⟨x, hnx⟩ := hnys
            obtain ⟨e'', hext⟩ := exists_arithExtendEnvFormula he' x
            have he'' : IsArithEnv (Fin.snoc ys x) e'' :=
              (realize_arithExtendEnvFormula_iff he').mp hext
            obtain ⟨L₀, W₀, hW₀, hqW₀⟩ :=
              (ihC c₀ hlt₀ (Fin.snoc ys x) he'' rfl).2 (isArithPi_of_all hpi) hnx
            obtain ⟨W, hW, hq⟩ := isArithWitnessTableFormula_extend hW₀
              (c₀ := (C : M)) (k₀ := (k' : M)) (e₀ := e') (pol₀ := 0) fun W hsub ↦ by
                right; rw [realize_arithNegClause_iff]
                exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨(c₀ : M),
                  natCast_strictMono_M.monotone hlt₀.le,
                  isAllCodeArith_iff.mpr ⟨c₀, rfl, hCall⟩, x, e'', hext,
                  hsub _ _ _ _ (by simpa [Nat.cast_add, Nat.cast_one] using hqW₀)⟩))⟩
            exact ⟨L₀ + 1, W, hW, hq⟩
    simp only [arithSigmaSatFormula_succ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_subst2_M, realize_subst6_M, realize_one, realize_bvar_M, fin_snoc_eq_ite,
      Fin.coe_ofNat_eq_mod, Nat.reduceAdd, vec_mk_zero, vec_mk_succ]
    refine ⟨fun ⟨L, W, hW, hq⟩ ↦ (hsound hW (Language.encodeBoundedFormula φ) xs he rfl).1 hφ hq,
      fun hxs ↦ ?_⟩
    obtain ⟨L, W, hW, hq⟩ := (hcompl (Language.encodeBoundedFormula φ) xs he rfl).1 hφ hxs
    exact ⟨L, W, hW, hq⟩

/-- Uniform $\Sigma_n$ partial truth predicate `arithTrueSigmaFormula n(c)` for sentences in
`Language.arithmetic`. -/
noncomputable def arithTrueSigmaFormula (n : ℕ) : Language.arithmetic.BoundedFormula Empty 1 :=
  (arithSigmaSatFormula n).substBound ![&0, 0, 0]

theorem arithTrueSigmaFormula_def (n : ℕ) :
    arithTrueSigmaFormula n = (arithSigmaSatFormula n).substBound ![&0, 0, 0] :=
  rfl

/-- Realization of `arithTrueSigmaFormula n` at `evalNumeral M (encodeSentence σ)` matches
`M ⊨ σ` for every $\Sigma_n$-sentence `σ` and every model `M ⊨ iDelta0ExpTheory`. -/
@[grind =] theorem realize_arithTrueSigmaFormula_iff {M : Type*}
    [Language.arithmetic.Structure M] [M ⊨ iDelta0ExpTheory] {n : ℕ}
    {σ : Language.arithmetic.Sentence} (hσ : σ.IsArithSigma n) :
    (arithTrueSigmaFormula n).Realize Empty.elim
        ![evalNumeral M (Language.encodeSentence σ)] ↔
      M ⊨ σ := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  have hcode : Language.encodeSentence σ = Language.encodeBoundedFormula σ := rfl
  have hsent : (M ⊨ σ) ↔ BoundedFormula.Realize σ Empty.elim (default : Fin 0 → M) := by
    simp only [Sentence.Realize, Formula.Realize]
    exact iff_of_eq (congrArg (fun f ↦ BoundedFormula.Realize σ f default) (Subsingleton.elim _ _))
  rw [arithTrueSigmaFormula_def, realize_subst3_M, realize_bvar_M, realize_zero,
    Matrix.cons_val_zero, hcode, evalNumeral_eq_natCast, hsent]
  simpa only [Nat.cast_zero] using
    realize_arithSigmaSatFormula_iff (M := M) n hσ (isArithEnv_default (M := M))

/-- Evaluation of `(SyntacticInterpretation.id Language.arithmetic).atNumeral φ m` in any
`Language.arithmetic`-structure `M` reduces to realization of `φ` at `evalNumeral M m`. -/
theorem realize_atNumeral_id_arith_iff (M : Type*) [Language.arithmetic.Structure M]
    (φ : Language.arithmetic.BoundedFormula Empty 1) (m : ℕ) :
    (M ⊨ (SyntacticInterpretation.id Language.arithmetic).atNumeral φ m) ↔
      φ.Realize Empty.elim ![evalNumeral M m] := by
  rw [(SyntacticInterpretation.id Language.arithmetic).realize_atNumeral_iff
    (SyntacticInterpretation.interprets_id M) φ m]
  exact ⟨fun ⟨_, _, hmx, hφx⟩ ↦ hmx ▸ hφx,
    fun hφm ↦ ⟨evalNumeral M m, SyntacticInterpretation.mem_domSet_id _, rfl, hφm⟩⟩

/-- `arithTrueSigmaFormula n` is extensional with respect to `SyntacticInterpretation.id` over any
arithmetic theory `T`. -/
theorem isExtensional_arithTrueSigmaFormula (T : Language.arithmetic.Theory) (n : ℕ) :
    (SyntacticInterpretation.id Language.arithmetic).IsExtensional T (arithTrueSigmaFormula n) := by
  rw [SyntacticInterpretation.isExtensional_iff, Theory.models_sentence_iff]
  intro M
  rw [SyntacticInterpretation.realize_extensionalitySentence_iff]
  intro x y _ _ heq
  simp only [SyntacticInterpretation.id_eqFormula, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inl, Fin.cases_zero] at heq
  change x = y at heq
  rw [heq]

/-- In every model `M ⊨ iDelta0ExpTheory`,
`(SyntacticInterpretation.id Language.arithmetic).atNumeral (arithTrueSigmaFormula n)
(encodeSentence σ)` is equivalent to `σ` for every $\Sigma_n$-sentence `σ`. -/
theorem models_iff_atNumeral_arithTrueSigmaFormula (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ iDelta0ExpTheory] {n : ℕ}
    {σ : Language.arithmetic.Sentence} (hσ : σ.IsArithSigma n) :
    (M ⊨ (SyntacticInterpretation.id Language.arithmetic).atNumeral
      (arithTrueSigmaFormula n) (Language.encodeSentence σ)) ↔ M ⊨ σ := by
  rw [realize_atNumeral_id_arith_iff M (arithTrueSigmaFormula n) (Language.encodeSentence σ),
    realize_arithTrueSigmaFormula_iff hσ]

/-- Every theory `T` entailing `iDelta0ExpTheory` proves
`σ ⇔ (SyntacticInterpretation.id Language.arithmetic).atNumeral (arithTrueSigmaFormula n)
(encodeSentence σ)` for every $\Sigma_n$-sentence `σ`. -/
theorem entails_iff_atNumeral_arithTrueSigmaFormula {T : Language.arithmetic.Theory}
    (hT : ∀ τ ∈ iDelta0ExpTheory, T ⊨ᵇ τ) {n : ℕ}
    {σ : Language.arithmetic.Sentence} (hσ : σ.IsArithSigma n) :
    T ⊨ᵇ (σ ⇔ (SyntacticInterpretation.id Language.arithmetic).atNumeral
      (arithTrueSigmaFormula n) (Language.encodeSentence σ)) := by
  rw [Theory.models_sentence_iff]
  intro M
  have _ : M ⊨ iDelta0ExpTheory :=
    (Theory.model_iff iDelta0ExpTheory).mpr fun τ hτ ↦ (hT τ hτ).realize_sentence M
  rw [Sentence.realize_iff]
  exact (models_iff_atNumeral_arithTrueSigmaFormula M hσ).symm

/-- Every theory `T` entailing `iDelta0ExpTheory` has `arithTrueSigmaFormula n` as a truth
predicate for all $\Sigma_n$-sentences relative to `SyntacticInterpretation.id`. -/
theorem hasTruthPredicateFor_isArithSigma_of_entails_iDelta0Exp
    {T : Language.arithmetic.Theory} (hT : ∀ τ ∈ iDelta0ExpTheory, T ⊨ᵇ τ) (n : ℕ) :
    T.HasTruthPredicateFor (SyntacticInterpretation.id Language.arithmetic)
      {σ : Language.arithmetic.Sentence | σ.IsArithSigma n} (arithTrueSigmaFormula n) :=
  ⟨isExtensional_arithTrueSigmaFormula T n,
    fun _ hσ ↦ entails_iff_atNumeral_arithTrueSigmaFormula hT hσ⟩

/-- `iDelta0ExpTheory` has `arithTrueSigmaFormula n` as a truth predicate for all
$\Sigma_n$-sentences relative to `SyntacticInterpretation.id`. -/
theorem iDelta0ExpTheory_hasTruthPredicateFor_isArithSigma (n : ℕ) :
    iDelta0ExpTheory.HasTruthPredicateFor (SyntacticInterpretation.id Language.arithmetic)
      {σ : Language.arithmetic.Sentence | σ.IsArithSigma n} (arithTrueSigmaFormula n) :=
  hasTruthPredicateFor_isArithSigma_of_entails_iDelta0Exp
    (fun _ hτ ↦ Theory.models_sentence_of_mem hτ) n

end ArithPartialTruth

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses

/-- Positive `[Nontrivial]` witness on `ℕ`: for every `n : ℕ`, `ℕ` satisfies
`(SyntacticInterpretation.id Language.arithmetic).atNumeral (arithTrueSigmaFormula n)
(encodeSentence ⊤)`. -/
theorem nat_models_atNumeral_arithTrueSigmaFormula_top (n : ℕ) :
    Nontrivial ℕ ∧
      ℕ ⊨ (SyntacticInterpretation.id Language.arithmetic).atNumeral
        (arithTrueSigmaFormula n) (Language.encodeSentence (⊤ : Language.arithmetic.Sentence)) := by
  refine ⟨inferInstance, ?_⟩
  rw [models_iff_atNumeral_arithTrueSigmaFormula ℕ
    (IsOrderDelta0.top.isArithSigma n : (⊤ : Language.arithmetic.Sentence).IsArithSigma n)]
  simp [Sentence.Realize, Formula.Realize]

/-- Positive `[Nontrivial]` witness on `ℕ` at level `1`: `arithTrueSigmaFormula 1` validates the
unbounded existential $\Sigma_1$-sentence `∃' (&0 =' 0)`. -/
theorem nat_models_atNumeral_arithTrueSigmaFormula_exists_zero :
    let σ : Language.arithmetic.Sentence := ∃' (&0 =' 0)
    Nontrivial ℕ ∧ σ.IsArithSigma 1 ∧
      ℕ ⊨ (SyntacticInterpretation.id Language.arithmetic).atNumeral
        (arithTrueSigmaFormula 1) (Language.encodeSentence σ) := by
  intro σ
  have hσ : σ.IsArithSigma 1 :=
    (IsOrderDelta0.isArithSigma ((IsAtomic.equal _ _).isOrderDelta0) 1).ex
  refine ⟨inferInstance, hσ, ?_⟩
  rw [models_iff_atNumeral_arithTrueSigmaFormula ℕ hσ]
  simp only [σ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    realize_zero]
  exact ⟨0, rfl⟩

/-- Negative `[Nontrivial]` witness on `ℕ`: for every `n : ℕ`, `ℕ` rejects
`(SyntacticInterpretation.id Language.arithmetic).atNumeral (arithTrueSigmaFormula n)
(encodeSentence ⊥)`. -/
theorem nat_not_models_atNumeral_arithTrueSigmaFormula_bot (n : ℕ) :
    Nontrivial ℕ ∧
      ¬ (ℕ ⊨ (SyntacticInterpretation.id Language.arithmetic).atNumeral
        (arithTrueSigmaFormula n)
        (Language.encodeSentence (⊥ : Language.arithmetic.Sentence))) := by
  refine ⟨inferInstance, ?_⟩
  rw [models_iff_atNumeral_arithTrueSigmaFormula ℕ
    (isOrderDelta0_bot.isArithSigma n : (⊥ : Language.arithmetic.Sentence).IsArithSigma n)]
  simp [Sentence.Realize, Formula.Realize]

/-- Negative model witness: Kaye's polynomial semiring `NonnegIntPoly` is a nontrivial model of
`paMinusTheory` that refutes `iDelta0ExpTheory`. -/
theorem nonnegIntPoly_not_models_iDelta0ExpTheory :
    Nontrivial NonnegIntPoly ∧ NonnegIntPoly ⊨ paMinusTheory ∧
      ¬ (NonnegIntPoly ⊨ iDelta0ExpTheory) :=
  ⟨inferInstance, inferInstance, NonnegIntPoly.not_models_iDelta0ExpTheory⟩

end NontrivialWitnesses

end FirstOrder.Arithmetic

end
