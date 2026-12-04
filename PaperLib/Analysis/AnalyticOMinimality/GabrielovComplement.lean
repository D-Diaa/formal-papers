/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion

import PaperLib.Analysis.AnalyticOMinimality.DenefDriesQE
import PaperLib.Analysis.AnalyticOMinimality.DenefDriesTheory

/-!
# Gabrielov's Theorem of the Complement and Model Completeness of $\mathbb{R}_{\mathrm{an}}$

Derives Gabrielov's theorem of the complement and model completeness for the restricted analytic
real expansion `Real.restrictedAnalyticFamily` from Denef–van den Dries quantifier elimination
(`FirstOrder.Language.hasQuantifierElimination_realExpansionTheory_anDivInv`):

* `FirstOrder.Language.isModelComplete_realExpansionTheory_restrictedAnalytic`: the complete theory
  `realExpansionTheory Real.restrictedAnalyticFamily` is model-complete.
* `FirstOrder.Language.isExistentialDefinableIn_compl_restrictedAnalytic`: the family
  `IsExistentialDefinableIn Real.restrictedAnalyticFamily` is closed under complements in every
  dimension.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Structure

namespace FirstOrder.Language

section GabrielovComplement

private abbrev anLang : Language := realExpansion Real.restrictedAnalyticFamily

private lemma real_models_restrictedAnalytic :
    ℝ ⊨ realExpansionTheory Real.restrictedAnalyticFamily := by
  rw [Theory.model_iff]; exact fun _ h ↦ mem_realExpansionTheory_iff.mp h

private noncomputable def anToAnDivInv : anLang →ᴸ anDivInvLang where
  onFunction
    | _, .constSym r => .constSym r
    | _, .addSym => .addSym
    | _, .mulSym => .mulSym
    | _, .familySym f hf => .familySym f (Real.restrictedAnalyticFamily_subset_anDivInvFamily _ hf)
  onRelation _ r := r

private def rConst {γ : Type*} (r : ℝ) : anLang.Term γ :=
  Term.func (RealExpansionFunc.constSym r : anLang.Functions 0) Fin.elim0

private def rAdd {γ : Type*} (t₁ t₂ : anLang.Term γ) : anLang.Term γ :=
  Term.func (RealExpansionFunc.addSym : anLang.Functions 2) ![t₁, t₂]

private def rMul {γ : Type*} (t₁ t₂ : anLang.Term γ) : anLang.Term γ :=
  Term.func (RealExpansionFunc.mulSym : anLang.Functions 2) ![t₁, t₂]

private def rNeg {γ : Type*} (t : anLang.Term γ) : anLang.Term γ :=
  rMul (rConst (-1)) t

private def rFamily {γ : Type*} {l : ℕ} (f : (Fin l → ℝ) → ℝ)
    (hf : f ∈ Real.restrictedAnalyticFamily l) (ts : Fin l → anLang.Term γ) : anLang.Term γ :=
  Term.func (RealExpansionFunc.familySym f hf : anLang.Functions l) ts

private def rLe {α : Type*} {n : ℕ} (t₁ t₂ : anLang.Term (α ⊕ Fin n)) :
    anLang.BoundedFormula α n :=
  Relations.boundedFormula (RealExpansionRel.leSym : anLang.Relations 2) ![t₁, t₂]

private def rLt {α : Type*} {n : ℕ} (t₁ t₂ : anLang.Term (α ⊕ Fin n)) :
    anLang.BoundedFormula α n :=
  ∼(rLe t₂ t₁)

private lemma realize_rConst {M : Type*} [anLang.Structure M] {γ : Type*} (r : ℝ) (v : γ → M) :
    (rConst r).realize v = funMap (L := anLang) (RealExpansionFunc.constSym r) Fin.elim0 := by
  change funMap (L := anLang) (RealExpansionFunc.constSym r) _ = _
  exact congrArg _ (Subsingleton.elim _ _)

private lemma realize_rAdd {M : Type*} [anLang.Structure M] {γ : Type*}
    (t₁ t₂ : anLang.Term γ) (v : γ → M) :
    (rAdd t₁ t₂).realize v =
      funMap (L := anLang) RealExpansionFunc.addSym ![t₁.realize v, t₂.realize v] := by
  change funMap (L := anLang) RealExpansionFunc.addSym _ = _
  exact congrArg _ (by ext i; fin_cases i <;> rfl)

private lemma realize_rMul {M : Type*} [anLang.Structure M] {γ : Type*}
    (t₁ t₂ : anLang.Term γ) (v : γ → M) :
    (rMul t₁ t₂).realize v =
      funMap (L := anLang) RealExpansionFunc.mulSym ![t₁.realize v, t₂.realize v] := by
  change funMap (L := anLang) RealExpansionFunc.mulSym _ = _
  exact congrArg _ (by ext i; fin_cases i <;> rfl)

private lemma realize_rNeg {M : Type*} [anLang.Structure M] {γ : Type*}
    (t : anLang.Term γ) (v : γ → M) :
    (rNeg t).realize v =
      funMap (L := anLang) RealExpansionFunc.mulSym
        ![funMap (L := anLang) (RealExpansionFunc.constSym (-1)) Fin.elim0, t.realize v] := by
  rw [rNeg, realize_rMul, realize_rConst]

private lemma realize_rFamily {M : Type*} [anLang.Structure M] {γ : Type*} {l : ℕ}
    (f : (Fin l → ℝ) → ℝ) (hf : f ∈ Real.restrictedAnalyticFamily l)
    (ts : Fin l → anLang.Term γ) (v : γ → M) :
    (rFamily f hf ts).realize v =
      funMap (L := anLang) (RealExpansionFunc.familySym f hf : anLang.Functions l)
        (fun i ↦ (ts i).realize v) := rfl

private lemma realize_rLe {M : Type*} [anLang.Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ : anLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (rLe t₁ t₂).Realize v xs ↔
      RelMap (L := anLang) RealExpansionRel.leSym
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  refine BoundedFormula.realize_rel.trans (iff_of_eq (congrArg _ ?_))
  ext i; fin_cases i <;> rfl

private lemma realize_rLt {M : Type*} [anLang.Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ : anLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (rLt t₁ t₂).Realize v xs ↔
      ¬ RelMap (L := anLang) RealExpansionRel.leSym
        ![t₂.realize (Sum.elim v xs), t₁.realize (Sum.elim v xs)] := by
  rw [rLt, BoundedFormula.realize_not, realize_rLe]

private def invGraphAt {α : Type*} {n : ℕ} (tx ty : anLang.Term (α ⊕ Fin n)) :
    anLang.BoundedFormula α n :=
  ((tx =' rConst 0) ⊓ (ty =' rConst 0)) ⊔
    ((∼(tx =' rConst 0)) ⊓ (rMul tx ty =' rConst 1))

private def divDomAt {α : Type*} {n : ℕ} (tx ty : anLang.Term (α ⊕ Fin n)) :
    anLang.BoundedFormula α n :=
  ((rLt (rConst 0) ty) ⊓ (rLe (rNeg ty) tx) ⊓ (rLe tx ty)) ⊔
    ((rLt ty (rConst 0)) ⊓ (rLe ty tx) ⊓ (rLe tx (rNeg ty)))

private def divGraphAt {α : Type*} {n : ℕ} (tx ty tz : anLang.Term (α ⊕ Fin n)) :
    anLang.BoundedFormula α n :=
  (divDomAt tx ty ⊓ (rMul tz ty =' tx)) ⊔ ((∼(divDomAt tx ty)) ⊓ (tz =' rConst 0))

private lemma isQF_rLe {α : Type*} {n : ℕ} (t₁ t₂ : anLang.Term (α ⊕ Fin n)) :
    (rLe t₁ t₂).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

private lemma isQF_rLt {α : Type*} {n : ℕ} (t₁ t₂ : anLang.Term (α ⊕ Fin n)) :
    (rLt t₁ t₂).IsQF :=
  (isQF_rLe _ _).not

private lemma isQF_invGraphAt {α : Type*} {n : ℕ} (tx ty : anLang.Term (α ⊕ Fin n)) :
    (invGraphAt tx ty).IsQF :=
  (((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF).sup
    ((BoundedFormula.IsAtomic.equal _ _).isQF.not.inf (BoundedFormula.IsAtomic.equal _ _).isQF))

private lemma isQF_divDomAt {α : Type*} {n : ℕ} (tx ty : anLang.Term (α ⊕ Fin n)) :
    (divDomAt tx ty).IsQF :=
  (((isQF_rLt _ _).inf (isQF_rLe _ _)).inf (isQF_rLe _ _)).sup
    (((isQF_rLt _ _).inf (isQF_rLe _ _)).inf (isQF_rLe _ _))

private lemma isQF_divGraphAt {α : Type*} {n : ℕ} (tx ty tz : anLang.Term (α ⊕ Fin n)) :
    (divGraphAt tx ty tz).IsQF :=
  ((isQF_divDomAt tx ty).inf (BoundedFormula.IsAtomic.equal _ _).isQF).sup
    ((isQF_divDomAt tx ty).not.inf (BoundedFormula.IsAtomic.equal _ _).isQF)

private lemma realize_invGraphAt_real {α : Type*} {n : ℕ} (tx ty : anLang.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    (invGraphAt tx ty).Realize v xs ↔
      ty.realize (Sum.elim v xs) = Real.invUnaryFun ![tx.realize (Sum.elim v xs)] := by
  simp only [invGraphAt, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_rConst, realize_rMul]
  let x : ℝ := tx.realize (Sum.elim v xs)
  let y : ℝ := ty.realize (Sum.elim v xs)
  change ((x = 0 ∧ y = 0) ∨ (¬ x = 0 ∧ x * y = 1)) ↔ y = x⁻¹
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_and, not_false_eq_true, true_and, false_or]
    exact ⟨fun h ↦ eq_inv_of_mul_eq_one_right h, fun h ↦ by rw [h, mul_inv_cancel₀ hx]⟩

private lemma realize_divDomAt_real {α : Type*} {n : ℕ} (tx ty : anLang.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    (divDomAt tx ty).Realize v xs ↔
      |tx.realize (Sum.elim v xs)| ≤ |ty.realize (Sum.elim v xs)| ∧
        ty.realize (Sum.elim v xs) ≠ 0 := by
  simp only [divDomAt, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    realize_rLt, realize_rLe, realize_rNeg, realize_rConst]
  let x : ℝ := tx.realize (Sum.elim v xs)
  let y : ℝ := ty.realize (Sum.elim v xs)
  change (((¬ y ≤ 0 ∧ (-1) * y ≤ x) ∧ x ≤ y) ∨ ((¬ 0 ≤ y ∧ y ≤ x) ∧ x ≤ (-1) * y)) ↔
    |x| ≤ |y| ∧ y ≠ 0
  rcases lt_trichotomy y 0 with hy | hy0 | hy
  · have hny : ¬ 0 ≤ y := not_le.mpr hy
    have hly : y ≤ 0 := hy.le
    rw [abs_of_neg hy, abs_le]
    simp only [hly, not_true_eq_false, false_and, hny, not_false_eq_true, true_and, false_or,
      neg_one_mul, neg_neg]
    exact (and_iff_left hy.ne).symm
  · simp [hy0]
  · have hny : ¬ y ≤ 0 := not_le.mpr hy
    have hly : 0 ≤ y := hy.le
    rw [abs_of_pos hy, abs_le]
    simp only [hny, not_false_eq_true, true_and, hly, not_true_eq_false, false_and, or_false,
      neg_one_mul]
    exact (and_iff_left hy.ne').symm

private lemma realize_divGraphAt_real {α : Type*} {n : ℕ} (tx ty tz : anLang.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    (divGraphAt tx ty tz).Realize v xs ↔
      tz.realize (Sum.elim v xs) =
        Real.restrictedDivFun ![tx.realize (Sum.elim v xs), ty.realize (Sum.elim v xs)] := by
  rw [divGraphAt, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_divDomAt_real,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual, realize_rMul, realize_rConst]
  let x : ℝ := tx.realize (Sum.elim v xs)
  let y : ℝ := ty.realize (Sum.elim v xs)
  let z : ℝ := tz.realize (Sum.elim v xs)
  change ((|x| ≤ |y| ∧ y ≠ 0) ∧ z * y = x) ∨ (¬(|x| ≤ |y| ∧ y ≠ 0) ∧ z = 0) ↔
    z = if |x| ≤ |y| ∧ y ≠ 0 then x / y else 0
  by_cases h : |x| ≤ |y| ∧ y ≠ 0
  · simp only [h.1, h.2, ne_eq, not_false_eq_true, and_self, true_and, not_true_eq_false,
      false_and, or_false, ↓reduceIte]
    exact (eq_div_iff h.2).symm
  · simp [h]

private def invExSentence : anLang.Sentence :=
  (invGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 2)) (Term.var (Sum.inr 1))).ex.all

private def invUniqSentence : anLang.Sentence :=
  ((invGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 3)) (Term.var (Sum.inr 1)) ⊓
    invGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 3)) (Term.var (Sum.inr 2))) ⟹
      (Term.var (Sum.inr 1) =' Term.var (Sum.inr 2))).all.all.all

private def divExSentence : anLang.Sentence :=
  (divGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 3)) (Term.var (Sum.inr 1))
    (Term.var (Sum.inr 2))).ex.all.all

private def divUniqSentence : anLang.Sentence :=
  ((divGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 4)) (Term.var (Sum.inr 1))
      (Term.var (Sum.inr 2)) ⊓
    divGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 4)) (Term.var (Sum.inr 1))
      (Term.var (Sum.inr 3))) ⟹
      (Term.var (Sum.inr 2) =' Term.var (Sum.inr 3))).all.all.all.all

private lemma invExSentence_mem_theory :
    invExSentence ∈ realExpansionTheory Real.restrictedAnalyticFamily := by
  rw [mem_realExpansionTheory_iff, Sentence.Realize, Formula.Realize, invExSentence]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_invGraphAt_real,
    Term.realize_var, Sum.elim_inr]
  intro x
  exact ⟨Real.invUnaryFun ![x], by simp [Fin.snoc]⟩

private lemma invUniqSentence_mem_theory :
    invUniqSentence ∈ realExpansionTheory Real.restrictedAnalyticFamily := by
  rw [mem_realExpansionTheory_iff, Sentence.Realize, Formula.Realize, invUniqSentence]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_invGraphAt_real, Term.realize_var, Sum.elim_inr]
  intro x y₁ y₂ ⟨h₁, h₂⟩
  exact h₁.trans h₂.symm

private lemma divExSentence_mem_theory :
    divExSentence ∈ realExpansionTheory Real.restrictedAnalyticFamily := by
  rw [mem_realExpansionTheory_iff, Sentence.Realize, Formula.Realize, divExSentence]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_divGraphAt_real,
    Term.realize_var, Sum.elim_inr]
  intro x y
  exact ⟨Real.restrictedDivFun ![x, y], by simp [Fin.snoc]⟩

private lemma divUniqSentence_mem_theory :
    divUniqSentence ∈ realExpansionTheory Real.restrictedAnalyticFamily := by
  rw [mem_realExpansionTheory_iff, Sentence.Realize, Formula.Realize, divUniqSentence]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_divGraphAt_real, Term.realize_var, Sum.elim_inr]
  intro x y z₁ z₂ ⟨h₁, h₂⟩
  exact h₁.trans h₂.symm

private lemma realize_invGraphAt_iff_snoc {M : Type*} [anLang.Structure M]
    {α : Type*} {n : ℕ} (tx ty : anLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (invGraphAt tx ty).Realize v xs ↔
      (invGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 2)) (Term.var (Sum.inr 1))).Realize
        default ![tx.realize (Sum.elim v xs), ty.realize (Sum.elim v xs)] := by
  simp only [invGraphAt, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_rConst, realize_rMul,
    Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private lemma realize_divGraphAt_iff_snoc {M : Type*} [anLang.Structure M]
    {α : Type*} {n : ℕ} (tx ty tz : anLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (divGraphAt tx ty tz).Realize v xs ↔
      (divGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 3)) (Term.var (Sum.inr 1))
        (Term.var (Sum.inr 2))).Realize default
          ![tx.realize (Sum.elim v xs), ty.realize (Sum.elim v xs),
            tz.realize (Sum.elim v xs)] := by
  simp only [divGraphAt, divDomAt, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_rLt, realize_rLe,
    realize_rNeg, realize_rConst, realize_rMul, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

private lemma inv_exists_unique (M : Type*) [anLang.Structure M]
    [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily] (x : M) :
    ∃! y : M, (invGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 2)) (Term.var (Sum.inr 1))).Realize
      default ![x, y] := by
  have hex := Theory.realize_sentence_of_mem (realExpansionTheory Real.restrictedAnalyticFamily)
    invExSentence_mem_theory (M := M)
  have huniq := Theory.realize_sentence_of_mem (realExpansionTheory Real.restrictedAnalyticFamily)
    invUniqSentence_mem_theory (M := M)
  rw [Sentence.Realize, Formula.Realize, invExSentence] at hex
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex] at hex
  obtain ⟨y, hy⟩ := hex x
  refine ⟨y, by convert hy using 1; ext i; fin_cases i <;> rfl, fun y' hy' ↦ ?_⟩
  rw [Sentence.Realize, Formula.Realize, invUniqSentence] at huniq
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at huniq
  have h1 : (invGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 3)) (Term.var (Sum.inr 1))).Realize
      default (Fin.snoc (Fin.snoc (Fin.snoc default x) y') y) := by
    rw [realize_invGraphAt_iff_snoc]; convert hy' using 1; ext i; fin_cases i <;> rfl
  have h2 : (invGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 3)) (Term.var (Sum.inr 2))).Realize
      default (Fin.snoc (Fin.snoc (Fin.snoc default x) y') y) := by
    rw [realize_invGraphAt_iff_snoc]; convert hy using 1; ext i; fin_cases i <;> rfl
  have hres := huniq x y' y ⟨h1, h2⟩
  simpa [Fin.snoc] using hres

private lemma div_exists_unique (M : Type*) [anLang.Structure M]
    [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily] (x y : M) :
    ∃! z : M, (divGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 3)) (Term.var (Sum.inr 1))
      (Term.var (Sum.inr 2))).Realize default ![x, y, z] := by
  have hex := Theory.realize_sentence_of_mem (realExpansionTheory Real.restrictedAnalyticFamily)
    divExSentence_mem_theory (M := M)
  have huniq := Theory.realize_sentence_of_mem (realExpansionTheory Real.restrictedAnalyticFamily)
    divUniqSentence_mem_theory (M := M)
  rw [Sentence.Realize, Formula.Realize, divExSentence] at hex
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex] at hex
  obtain ⟨z, hz⟩ := hex x y
  refine ⟨z, by convert hz using 1; ext i; fin_cases i <;> rfl, fun z' hz' ↦ ?_⟩
  rw [Sentence.Realize, Formula.Realize, divUniqSentence] at huniq
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at huniq
  have h1 : (divGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 4)) (Term.var (Sum.inr 1))
      (Term.var (Sum.inr 2))).Realize default
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z') z) := by
    rw [realize_divGraphAt_iff_snoc]; convert hz' using 1; ext i; fin_cases i <;> rfl
  have h2 : (divGraphAt (Term.var (Sum.inr 0 : Empty ⊕ Fin 4)) (Term.var (Sum.inr 1))
      (Term.var (Sum.inr 3))).Realize default
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z') z) := by
    rw [realize_divGraphAt_iff_snoc]; convert hz using 1; ext i; fin_cases i <;> rfl
  have hres := huniq x y z' z ⟨h1, h2⟩
  simpa [Fin.snoc] using hres

private noncomputable def invM (M : Type*) [anLang.Structure M]
    [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily] (x : M) : M :=
  Classical.choose (inv_exists_unique M x)

private noncomputable def divM (M : Type*) [anLang.Structure M]
    [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily] (x y : M) : M :=
  Classical.choose (div_exists_unique M x y)

private lemma realize_invGraphAt_iff_eq_invM (M : Type*) [anLang.Structure M]
    [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily]
    {α : Type*} {n : ℕ} (tx ty : anLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (invGraphAt tx ty).Realize v xs ↔
      ty.realize (Sum.elim v xs) = invM M (tx.realize (Sum.elim v xs)) := by
  rw [realize_invGraphAt_iff_snoc]
  have hspec := Classical.choose_spec (inv_exists_unique M (tx.realize (Sum.elim v xs)))
  exact ⟨fun h ↦ hspec.2 _ h, fun h ↦ h ▸ hspec.1⟩

private lemma realize_divGraphAt_iff_eq_divM (M : Type*) [anLang.Structure M]
    [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily]
    {α : Type*} {n : ℕ} (tx ty tz : anLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (divGraphAt tx ty tz).Realize v xs ↔
      tz.realize (Sum.elim v xs) =
        divM M (tx.realize (Sum.elim v xs)) (ty.realize (Sum.elim v xs)) := by
  rw [realize_divGraphAt_iff_snoc]
  have hspec := Classical.choose_spec
    (div_exists_unique M (tx.realize (Sum.elim v xs)) (ty.realize (Sum.elim v xs)))
  exact ⟨fun h ↦ hspec.2 _ h, fun h ↦ h ▸ hspec.1⟩

private lemma invM_real (x : ℝ) :
    @invM ℝ _ real_models_restrictedAnalytic x = Real.invUnaryFun ![x] := by
  have _ := real_models_restrictedAnalytic
  have h := (realize_invGraphAt_iff_eq_invM ℝ
    (Term.var (Sum.inr 0 : Empty ⊕ Fin 2)) (Term.var (Sum.inr 1)) default
    ![x, Real.invUnaryFun ![x] ]).mp ((realize_invGraphAt_real _ _ _ _).mpr rfl)
  simpa using h.symm

private lemma divM_real (x y : ℝ) :
    @divM ℝ _ real_models_restrictedAnalytic x y = Real.restrictedDivFun ![x, y] := by
  have _ := real_models_restrictedAnalytic
  have h := (realize_divGraphAt_iff_eq_divM ℝ
    (Term.var (Sum.inr 0 : Empty ⊕ Fin 3)) (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))
    default ![x, y, Real.restrictedDivFun ![x, y] ]).mp
    ((realize_divGraphAt_real _ _ _ _ _).mpr rfl)
  simpa using h.symm

@[instance_reducible]
private noncomputable def anDivInvStructureOfRestricted (M : Type*) [anLang.Structure M]
    [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily] : anDivInvLang.Structure M where
  funMap {k} s x := by
    classical
    exact match s with
    | .constSym r => funMap (L := anLang) (RealExpansionFunc.constSym r) x
    | .addSym => funMap (L := anLang) RealExpansionFunc.addSym x
    | .mulSym => funMap (L := anLang) RealExpansionFunc.mulSym x
    | .familySym f hf =>
      if h : f ∈ Real.restrictedAnalyticFamily k then
        funMap (L := anLang) (RealExpansionFunc.familySym f h) x
      else
        match k, f, hf with
        | 1, _, _ => invM M (x 0)
        | 2, _, _ => divM M (x 0) (x 1)
        | 0, _, hf => (hf.resolve_left h).elim
        | _ + 3, _, hf => (hf.resolve_left h).elim
  RelMap | .leSym, x => RelMap (L := anLang) RealExpansionRel.leSym x

private lemma anToAnDivInv_isExpansionOn (M : Type*) [anLang.Structure M]
    [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily] :
    @LHom.IsExpansionOn anLang anDivInvLang anToAnDivInv M _ (anDivInvStructureOfRestricted M) := by
  classical
  let _ := anDivInvStructureOfRestricted M
  refine ⟨fun {n} s x ↦ ?_, fun {n} r x ↦ ?_⟩
  · cases s with
    | constSym r => rfl
    | addSym => rfl
    | mulSym => rfl
    | familySym f hf =>
      change (if h : f ∈ Real.restrictedAnalyticFamily n then _ else _) = _
      simp [hf]
  · cases r; rfl

private lemma anDivInvStructureOfRestricted_real_eq :
    @anDivInvStructureOfRestricted ℝ _ real_models_restrictedAnalytic =
      instStructureRealExpansion Real.anDivInvFamily := by
  classical
  have _ := real_models_restrictedAnalytic
  ext n s x
  · cases s with
    | constSym r => rfl
    | addSym => rfl
    | mulSym => rfl
    | familySym f hf =>
      change (if h : f ∈ Real.restrictedAnalyticFamily n then _ else _) = f x
      split_ifs with h
      · rfl
      · rcases n with _ | _ | _ | n
        · exact (hf.resolve_left h).elim
        · have hf1 : f = Real.invUnaryFun := hf.resolve_left h
          subst hf1
          simpa [show ![x 0] = x from funext fun i ↦ by fin_cases i; rfl] using invM_real (x 0)
        · have hf2 : f = Real.restrictedDivFun := hf.resolve_left h
          subst hf2
          simpa [show ![x 0, x 1] = x from funext fun i ↦ by fin_cases i <;> rfl] using
            divM_real (x 0) (x 1)
        · exact (hf.resolve_left h).elim
  · cases s; rfl

private def exMany {α : Type*} : ∀ {m : ℕ}, anLang.BoundedFormula α m → anLang.Formula α
  | 0, φ => φ
  | _ + 1, φ => exMany φ.ex

private lemma realize_exMany {α : Type*} {M : Type*} [anLang.Structure M] :
    ∀ {m : ℕ} (φ : anLang.BoundedFormula α m) (v : α → M),
      Formula.Realize (exMany φ) v ↔ ∃ w : Fin m → M, φ.Realize v w
  | 0, φ, v => ⟨fun h ↦ ⟨default, h⟩, fun ⟨w, hw⟩ ↦ by
      rw [exMany, Formula.Realize, Subsingleton.elim default w]; exact hw⟩
  | m + 1, φ, v => by
    rw [exMany, realize_exMany]
    simp only [BoundedFormula.realize_ex]
    exact ⟨fun ⟨w, x, hx⟩ ↦ ⟨Fin.snoc w x, hx⟩,
      fun ⟨w, hw⟩ ↦ ⟨Fin.init w, w (Fin.last m), by rwa [Fin.snoc_init_self]⟩⟩

private lemma exists_an_qf_graph_of_anDivInv_term {n : ℕ} (t : anDivInvLang.Term (Fin n)) :
    ∃ (m : ℕ) (ψ : anLang.Formula (Fin (n + 1 + m))), ψ.IsQF ∧
      ∀ (M : Type) [anLang.Structure M] [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily]
        (x : Fin n → M) (z : M),
        z = @Term.realize anDivInvLang M (anDivInvStructureOfRestricted M) _ x t ↔
          ∃ w : Fin m → M, Formula.Realize ψ (Fin.append (Fin.snoc x z) w) := by
  induction t with
  | var i =>
    refine ⟨0, Term.var (Sum.inl (Fin.last n)) =' Term.var (Sum.inl i.castSucc),
      (BoundedFormula.IsAtomic.equal _ _).isQF, fun M _ _ x z ↦ ?_⟩
    simp only [Term.realize_var, Formula.Realize, BoundedFormula.realize_bdEqual, Sum.elim_inl]
    exact ⟨fun h ↦ ⟨Fin.elim0, by
        simpa [Fin.append_left (Fin.snoc x z) Fin.elim0] using h⟩,
      fun ⟨w, hw⟩ ↦ by
        have h1 : Fin.append (Fin.snoc x z) w (Fin.castAdd 0 (Fin.last n)) = z := by
          rw [Fin.append_left, Fin.snoc_last]
        have h2 : Fin.append (Fin.snoc x z) w (Fin.castAdd 0 i.castSucc) = x i := by
          rw [Fin.append_left, Fin.snoc_castSucc]
        exact h1.symm.trans (hw.trans h2)⟩
  | @func l s ts ih =>
    have htuple : ∀ {k : ℕ} (us : Fin k → anDivInvLang.Term (Fin n)),
        (∀ j, ∃ (mj : ℕ) (ψj : anLang.Formula (Fin (n + 1 + mj))), ψj.IsQF ∧
          ∀ (M : Type) [anLang.Structure M]
            [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily] (x : Fin n → M) (z : M),
            z = @Term.realize anDivInvLang M (anDivInvStructureOfRestricted M) _ x (us j) ↔
              ∃ w : Fin mj → M, Formula.Realize ψj (Fin.append (Fin.snoc x z) w)) →
        ∃ (m : ℕ) (ψ : anLang.Formula (Fin (n + k + m))), ψ.IsQF ∧
          ∀ (M : Type) [anLang.Structure M]
            [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily] (x : Fin n → M)
            (u : Fin k → M),
            (∀ j, u j = @Term.realize anDivInvLang M (anDivInvStructureOfRestricted M) _ x (us j)) ↔
              ∃ w : Fin m → M, Formula.Realize ψ (Fin.append (Fin.append x u) w) := by
      intro k
      induction k with
      | zero =>
        intro _ _
        refine ⟨0, ⊤, BoundedFormula.isQF_bot.not, fun M _ _ x u ↦ ?_⟩
        simp only [Formula.Realize, BoundedFormula.realize_top, exists_const, iff_true]
        intro j; exact Fin.elim0 j
      | succ k ihk =>
        intro us hus
        obtain ⟨m₁, ψ₁, hψ₁_qf, hψ₁⟩ := ihk (fun j ↦ us j.castSucc) (fun j ↦ hus j.castSucc)
        obtain ⟨m₂, ψ₂, hψ₂_qf, hψ₂⟩ := hus (Fin.last k)
        let f₁ : Fin (n + k + m₁) → Fin (n + (k + 1) + (m₁ + m₂)) :=
          Fin.addCases
            (Fin.addCases (fun i ↦ Fin.castAdd (m₁ + m₂) (Fin.castAdd (k + 1) i))
              (fun j ↦ Fin.castAdd (m₁ + m₂) (Fin.natAdd n j.castSucc)))
            (fun l ↦ Fin.natAdd (n + (k + 1)) (Fin.castAdd m₂ l))
        let f₂ : Fin (n + 1 + m₂) → Fin (n + (k + 1) + (m₁ + m₂)) :=
          Fin.addCases
            (Fin.lastCases (Fin.castAdd (m₁ + m₂) (Fin.natAdd n (Fin.last k)))
              (fun i ↦ Fin.castAdd (m₁ + m₂) (Fin.castAdd (k + 1) i)))
            (fun l ↦ Fin.natAdd (n + (k + 1)) (Fin.natAdd m₁ l))
        let ψ : anLang.Formula (Fin (n + (k + 1) + (m₁ + m₂))) :=
          BoundedFormula.relabel (Sum.inl ∘ f₁) ψ₁ ⊓ BoundedFormula.relabel (Sum.inl ∘ f₂) ψ₂
        refine ⟨m₁ + m₂, ψ, (hψ₁_qf.relabel _).inf (hψ₂_qf.relabel _), fun M _ _ x u ↦ ?_⟩
        have hf₁ : ∀ (w₁ : Fin m₁ → M) (w₂ : Fin m₂ → M),
            Fin.append (Fin.append x u) (Fin.append w₁ w₂) ∘ f₁ =
              Fin.append (Fin.append x (Fin.init u)) w₁ := fun w₁ w₂ ↦ by
          ext p
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a <;> simp [f₁, Fin.init]
          · simp [f₁]
        have hf₂ : ∀ (w₁ : Fin m₁ → M) (w₂ : Fin m₂ → M),
            Fin.append (Fin.append x u) (Fin.append w₁ w₂) ∘ f₂ =
              Fin.append (Fin.snoc x (u (Fin.last k))) w₂ := fun w₁ w₂ ↦ by
          ext p
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a
            · simp only [Function.comp_apply, f₂, Fin.addCases_left, Fin.lastCases_last,
                Fin.append_left, Fin.append_right, Fin.snoc_last]
            · simp [f₂]
          · simp [f₂]
        have hrel : ∀ (w₁ : Fin m₁ → M) (w₂ : Fin m₂ → M),
            Formula.Realize ψ (Fin.append (Fin.append x u) (Fin.append w₁ w₂)) ↔
              Formula.Realize ψ₁ (Fin.append (Fin.append x (Fin.init u)) w₁) ∧
              Formula.Realize ψ₂ (Fin.append (Fin.snoc x (u (Fin.last k))) w₂) := fun w₁ w₂ ↦ by
          simp only [ψ, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_relabel]
          have h1 : Sum.elim (Fin.append (Fin.append x u) (Fin.append w₁ w₂))
              ((default : Fin 0 → M) ∘ Fin.castAdd 0) ∘ (Sum.inl ∘ f₁) =
              Fin.append (Fin.append x (Fin.init u)) w₁ := hf₁ w₁ w₂
          have h2 : Sum.elim (Fin.append (Fin.append x u) (Fin.append w₁ w₂))
              ((default : Fin 0 → M) ∘ Fin.castAdd 0) ∘ (Sum.inl ∘ f₂) =
              Fin.append (Fin.snoc x (u (Fin.last k))) w₂ := hf₂ w₁ w₂
          have h0 : (default : Fin 0 → M) ∘ (Fin.natAdd 0 : Fin 0 → Fin 0) = default :=
            Subsingleton.elim _ _
          rw [h1, h2, h0]
        rw [Fin.forall_fin_succ']
        constructor
        · rintro ⟨hinit, hlast⟩
          obtain ⟨w₁, hw₁⟩ := (hψ₁ M x (Fin.init u)).mp hinit
          obtain ⟨w₂, hw₂⟩ := (hψ₂ M x (u (Fin.last k))).mp hlast
          exact ⟨Fin.append w₁ w₂, (hrel w₁ w₂).mpr ⟨hw₁, hw₂⟩⟩
        · rintro ⟨w, hw⟩
          let w₁ : Fin m₁ → M := w ∘ Fin.castAdd m₂
          let w₂ : Fin m₂ → M := w ∘ Fin.natAdd m₁
          have hw_eq : Fin.append w₁ w₂ = w := by
            ext p; refine Fin.addCases (fun _ ↦ by simp [w₁]) (fun _ ↦ by simp [w₂]) p
          rw [← hw_eq] at hw
          obtain ⟨hw₁, hw₂⟩ := (hrel w₁ w₂).mp hw
          exact ⟨(hψ₁ M x (Fin.init u)).mpr ⟨w₁, hw₁⟩,
            (hψ₂ M x (u (Fin.last k))).mpr ⟨w₂, hw₂⟩⟩
    obtain ⟨m, ψt, hψt_qf, hψt⟩ := htuple ts ih
    let liftT : Fin (n + l + m) → Fin (n + 1 + (l + m)) :=
      Fin.addCases
        (Fin.addCases (fun i ↦ Fin.castAdd (l + m) i.castSucc)
          (fun j ↦ Fin.natAdd (n + 1) (Fin.castAdd m j)))
        (fun j ↦ Fin.natAdd (n + 1) (Fin.natAdd l j))
    have hliftT : ∀ {M : Type} (x : Fin n → M) (z : M) (u : Fin l → M) (w : Fin m → M),
        Fin.append (Fin.snoc x z) (Fin.append u w) ∘ liftT = Fin.append (Fin.append x u) w :=
      fun x z u w ↦ by
        ext p
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a <;> simp [liftT]
        · simp [liftT]
    have finish : ∀ (eqF : anLang.Formula (Fin (n + 1 + (l + m)))), eqF.IsQF →
        (∀ (M : Type) [anLang.Structure M]
          [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily]
          (x : Fin n → M) (z : M) (u : Fin l → M) (w : Fin m → M),
          Formula.Realize eqF (Fin.append (Fin.snoc x z) (Fin.append u w)) ↔
            z = @funMap anDivInvLang M (anDivInvStructureOfRestricted M) l s u) →
        ∃ (m' : ℕ) (ψ' : anLang.Formula (Fin (n + 1 + m'))), ψ'.IsQF ∧
          ∀ (M : Type) [anLang.Structure M]
            [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily] (x : Fin n → M) (z : M),
            z = @Term.realize anDivInvLang M (anDivInvStructureOfRestricted M) _ x
              (Term.func s ts) ↔
              ∃ w' : Fin m' → M, Formula.Realize ψ' (Fin.append (Fin.snoc x z) w') := by
      intro eqF heqF_qf heqF
      refine ⟨l + m, BoundedFormula.relabel (Sum.inl ∘ liftT) ψt ⊓ eqF,
        (hψt_qf.relabel _).inf heqF_qf, fun M _ _ x z ↦ ?_⟩
      constructor
      · intro hz
        let u : Fin l → M := fun j ↦
          @Term.realize anDivInvLang M (anDivInvStructureOfRestricted M) _ x (ts j)
        obtain ⟨w, hw⟩ := (hψt M x u).mp (fun _ ↦ rfl)
        refine ⟨Fin.append u w, ?_⟩
        rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_relabel]
        have hlt : Sum.elim (Fin.append (Fin.snoc x z) (Fin.append u w))
            ((default : Fin 0 → M) ∘ Fin.castAdd 0) ∘
            (Sum.inl ∘ liftT) = Fin.append (Fin.append x u) w := hliftT x z u w
        have h0 : (default : Fin 0 → M) ∘ (Fin.natAdd 0 : Fin 0 → Fin 0) = default :=
          Subsingleton.elim _ _
        rw [hlt, h0]
        exact ⟨hw, (heqF M x z u w).mpr hz⟩
      · rintro ⟨uw, huw⟩
        let u : Fin l → M := uw ∘ Fin.castAdd m
        let w : Fin m → M := uw ∘ Fin.natAdd l
        have huw_eq : Fin.append u w = uw := by
          ext p; refine Fin.addCases (fun _ ↦ by simp [u]) (fun _ ↦ by simp [w]) p
        rw [← huw_eq, Formula.Realize, BoundedFormula.realize_inf,
          BoundedFormula.realize_relabel] at huw
        have hlt : Sum.elim (Fin.append (Fin.snoc x z) (Fin.append u w))
            ((default : Fin 0 → M) ∘ Fin.castAdd 0) ∘
            (Sum.inl ∘ liftT) = Fin.append (Fin.append x u) w := hliftT x z u w
        have h0 : (default : Fin 0 → M) ∘ (Fin.natAdd 0 : Fin 0 → Fin 0) = default :=
          Subsingleton.elim _ _
        rw [hlt, h0] at huw
        have hu := (hψt M x u).mpr ⟨w, huw.1⟩
        have hz := (heqF M x z u w).mp huw.2
        let _ := anDivInvStructureOfRestricted M
        rw [hz, Term.realize_func]
        exact congrArg _ (funext hu)
    let zVar : anLang.Term (Fin (n + 1 + (l + m)) ⊕ Fin 0) :=
      Term.var (Sum.inl (Fin.castAdd (l + m) (Fin.last n)))
    let uVar (j : Fin l) : anLang.Term (Fin (n + 1 + (l + m)) ⊕ Fin 0) :=
      Term.var (Sum.inl (Fin.natAdd (n + 1) (Fin.castAdd m j)))
    cases s with
    | constSym r =>
      exact finish (zVar =' rConst r) (BoundedFormula.IsAtomic.equal _ _).isQF
        fun M _ _ x z u w ↦ by
          rw [Formula.Realize, BoundedFormula.realize_bdEqual, realize_rConst]
          simp only [zVar, Term.realize_var, Sum.elim_inl, Fin.append_left, Fin.snoc_last]
          change z = funMap (L := anLang) (RealExpansionFunc.constSym r) Fin.elim0 ↔
            z = funMap (L := anLang) (RealExpansionFunc.constSym r) u
          rw [Subsingleton.elim Fin.elim0 u]
    | addSym =>
      exact finish (zVar =' rAdd (uVar 0) (uVar 1))
        (BoundedFormula.IsAtomic.equal _ _).isQF fun M _ _ x z u w ↦ by
          rw [Formula.Realize, BoundedFormula.realize_bdEqual, realize_rAdd]
          simp only [zVar, uVar, Term.realize_var, Sum.elim_inl, Fin.append_left,
            Fin.append_right, Fin.snoc_last]
          change z = funMap (L := anLang) RealExpansionFunc.addSym ![u 0, u 1] ↔
            z = funMap (L := anLang) RealExpansionFunc.addSym u
          rw [show ![u 0, u 1] = u from funext fun i ↦ by fin_cases i <;> rfl]
    | mulSym =>
      exact finish (zVar =' rMul (uVar 0) (uVar 1))
        (BoundedFormula.IsAtomic.equal _ _).isQF fun M _ _ x z u w ↦ by
          rw [Formula.Realize, BoundedFormula.realize_bdEqual, realize_rMul]
          simp only [zVar, uVar, Term.realize_var, Sum.elim_inl, Fin.append_left,
            Fin.append_right, Fin.snoc_last]
          change z = funMap (L := anLang) RealExpansionFunc.mulSym ![u 0, u 1] ↔
            z = funMap (L := anLang) RealExpansionFunc.mulSym u
          rw [show ![u 0, u 1] = u from funext fun i ↦ by fin_cases i <;> rfl]
    | familySym f hf =>
      by_cases hf_an : f ∈ Real.restrictedAnalyticFamily l
      · exact finish (zVar =' rFamily f hf_an uVar)
          (BoundedFormula.IsAtomic.equal _ _).isQF fun M _ _ x z u w ↦ by
            classical
            rw [Formula.Realize, BoundedFormula.realize_bdEqual, realize_rFamily]
            simp only [zVar, uVar, Term.realize_var, Sum.elim_inl,
              Fin.append_left, Fin.append_right, Fin.snoc_last]
            change z = funMap (L := anLang) (RealExpansionFunc.familySym f hf_an) u ↔
              z = if h : f ∈ Real.restrictedAnalyticFamily l then
                funMap (L := anLang) (RealExpansionFunc.familySym f h) u else _
            simp [hf_an]
      · rcases l with _ | _ | _ | l
        · exact (hf.resolve_left hf_an).elim
        · exact finish (invGraphAt (uVar 0) zVar) (isQF_invGraphAt _ _)
            fun M _ _ x z u w ↦ by
              classical
              rw [Formula.Realize, realize_invGraphAt_iff_eq_invM]
              simp only [zVar, uVar, Term.realize_var, Sum.elim_inl, Fin.append_left,
                Fin.append_right, Fin.snoc_last]
              change z = invM M (u 0) ↔
                z = if h : f ∈ Real.restrictedAnalyticFamily 1 then _ else invM M (u 0)
              split_ifs with h
              · exact (hf_an h).elim
              · rfl
        · exact finish (divGraphAt (uVar 0) (uVar 1) zVar)
            (isQF_divGraphAt _ _ _) fun M _ _ x z u w ↦ by
              classical
              rw [Formula.Realize, realize_divGraphAt_iff_eq_divM]
              simp only [zVar, uVar, Term.realize_var, Sum.elim_inl, Fin.append_left,
                Fin.append_right, Fin.snoc_last]
              change z = divM M (u 0) (u 1) ↔
                z = if h : f ∈ Real.restrictedAnalyticFamily 2 then _ else divM M (u 0) (u 1)
              split_ifs with h
              · exact (hf_an h).elim
              · rfl
        · exact (hf.resolve_left hf_an).elim

private lemma exists_an_boundedFormula_of_anDivInv :
    ∀ {n : ℕ} (φ : anDivInvLang.BoundedFormula Empty n),
      ∃ φ' : anLang.BoundedFormula Empty n,
        ∀ (M : Type) [anLang.Structure M] [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily]
          (xs : Fin n → M),
          @BoundedFormula.Realize anDivInvLang M (anDivInvStructureOfRestricted M) Empty n
            φ Empty.elim xs ↔ φ'.Realize Empty.elim xs
  | n, .falsum => ⟨⊥, fun _ _ _ _ ↦ Iff.rfl⟩
  | n, .equal t₁ t₂ => by
    let e : Empty ⊕ Fin n → Fin n := Sum.elim Empty.elim id
    obtain ⟨m₁, ψ₁, _, hψ₁⟩ := exists_an_qf_graph_of_anDivInv_term (t₁.relabel e)
    obtain ⟨m₂, ψ₂, _, hψ₂⟩ := exists_an_qf_graph_of_anDivInv_term (t₂.relabel e)
    let g₁ : Fin (n + 1 + m₁) → Fin n ⊕ Fin (1 + m₁ + m₂) :=
      Fin.addCases
        (Fin.lastCases (Sum.inr (Fin.castAdd m₂ (Fin.castAdd m₁ 0))) Sum.inl)
        (fun l ↦ Sum.inr (Fin.castAdd m₂ (Fin.natAdd 1 l)))
    let g₂ : Fin (n + 1 + m₂) → Fin n ⊕ Fin (1 + m₁ + m₂) :=
      Fin.addCases
        (Fin.lastCases (Sum.inr (Fin.castAdd m₂ (Fin.castAdd m₁ 0))) Sum.inl)
        (fun l ↦ Sum.inr (Fin.natAdd (1 + m₁) l))
    let body : anLang.BoundedFormula (Fin n) (1 + m₁ + m₂) :=
      BoundedFormula.relabel g₁ ψ₁ ⊓ BoundedFormula.relabel g₂ ψ₂
    let φ' : anLang.BoundedFormula Empty n :=
      BoundedFormula.relabel (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n)) (exMany body)
    refine ⟨φ', fun M _ _ xs ↦ ?_⟩
    let _ := anDivInvStructureOfRestricted M
    have hrel_t : ∀ (t : anDivInvLang.Term (Empty ⊕ Fin n)),
        (t.relabel e).realize xs = t.realize (Sum.elim Empty.elim xs) := fun t ↦ by
      rw [Term.realize_relabel]; congr 1; ext (a | i); exacts [a.elim, rfl]
    have hphi : φ'.Realize Empty.elim xs ↔
        ∃ (z : M) (w₁ : Fin m₁ → M) (w₂ : Fin m₂ → M),
          Formula.Realize ψ₁ (Fin.append (Fin.snoc xs z) w₁) ∧
          Formula.Realize ψ₂ (Fin.append (Fin.snoc xs z) w₂) := by
      dsimp only [φ']
      rw [BoundedFormula.realize_relabel]
      have hsub : Sum.elim (Empty.elim : Empty → M) (xs ∘ Fin.castAdd 0) ∘
          (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n)) = xs := by ext i; rfl
      have hxs0 : xs ∘ (Fin.natAdd n : Fin 0 → Fin (n + 0)) = default := Subsingleton.elim _ _
      rw [hsub, hxs0]
      change Formula.Realize (exMany body) xs ↔ _
      rw [realize_exMany]
      constructor
      · rintro ⟨w, hw⟩
        let z : M := w (Fin.castAdd m₂ (Fin.castAdd m₁ 0))
        let w₁ : Fin m₁ → M := fun l ↦ w (Fin.castAdd m₂ (Fin.natAdd 1 l))
        let w₂ : Fin m₂ → M := fun l ↦ w (Fin.natAdd (1 + m₁) l)
        refine ⟨z, w₁, w₂, ?_⟩
        dsimp only [body] at hw
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_relabel,
          BoundedFormula.realize_relabel] at hw
        have h1 : Sum.elim xs (w ∘ Fin.castAdd 0) ∘ g₁ =
            Fin.append (Fin.snoc xs z) w₁ := by
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [g₁, z]
          · simp [g₁, w₁]
        have h2 : Sum.elim xs (w ∘ Fin.castAdd 0) ∘ g₂ =
            Fin.append (Fin.snoc xs z) w₂ := by
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [g₂, z]
          · simp [g₂, w₂]
        have hw0 : w ∘ (Fin.natAdd (1 + m₁ + m₂) : Fin 0 → Fin (1 + m₁ + m₂ + 0)) = default :=
          Subsingleton.elim _ _
        rw [h1, h2, hw0] at hw
        exact hw
      · rintro ⟨z, w₁, w₂, hw₁, hw₂⟩
        refine ⟨Fin.append (Fin.append ![z] w₁) w₂, ?_⟩
        dsimp only [body]
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_relabel,
          BoundedFormula.realize_relabel]
        have h1 : Sum.elim xs (Fin.append (Fin.append ![z] w₁) w₂ ∘ Fin.castAdd 0) ∘
            g₁ = Fin.append (Fin.snoc xs z) w₁ := by
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [g₁]
          · simp [g₁]
        have h2 : Sum.elim xs (Fin.append (Fin.append ![z] w₁) w₂ ∘ Fin.castAdd 0) ∘
            g₂ = Fin.append (Fin.snoc xs z) w₂ := by
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [g₂]
          · simp [g₂]
        have hw0 : Fin.append (Fin.append ![z] w₁) w₂ ∘
            (Fin.natAdd (1 + m₁ + m₂) : Fin 0 → Fin (1 + m₁ + m₂ + 0)) = default :=
          Subsingleton.elim _ _
        rw [h1, h2, hw0]
        exact ⟨hw₁, hw₂⟩
    rw [hphi]
    change t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) ↔ _
    constructor
    · intro heq
      let z := t₁.realize (Sum.elim Empty.elim xs)
      obtain ⟨w₁, hw₁⟩ := (hψ₁ M xs z).mp (hrel_t t₁).symm
      obtain ⟨w₂, hw₂⟩ := (hψ₂ M xs z).mp (heq.trans (hrel_t t₂).symm)
      exact ⟨z, w₁, w₂, hw₁, hw₂⟩
    · rintro ⟨z, w₁, w₂, hw₁, hw₂⟩
      have h1 := (hψ₁ M xs z).mpr ⟨w₁, hw₁⟩
      have h2 := (hψ₂ M xs z).mpr ⟨w₂, hw₂⟩
      rw [hrel_t] at h1 h2
      exact h1.symm.trans h2
  | n, .rel R ts => by
    cases R
    let e : Empty ⊕ Fin n → Fin n := Sum.elim Empty.elim id
    obtain ⟨m₀, ψ₀, _, hψ₀⟩ := exists_an_qf_graph_of_anDivInv_term ((ts 0).relabel e)
    obtain ⟨m₁, ψ₁, _, hψ₁⟩ := exists_an_qf_graph_of_anDivInv_term ((ts 1).relabel e)
    let g₀ : Fin (n + 1 + m₀) → Fin n ⊕ Fin (2 + m₀ + m₁) :=
      Fin.addCases
        (Fin.lastCases (Sum.inr (Fin.castAdd m₁ (Fin.castAdd m₀ 0))) Sum.inl)
        (fun l ↦ Sum.inr (Fin.castAdd m₁ (Fin.natAdd 2 l)))
    let g₁ : Fin (n + 1 + m₁) → Fin n ⊕ Fin (2 + m₀ + m₁) :=
      Fin.addCases
        (Fin.lastCases (Sum.inr (Fin.castAdd m₁ (Fin.castAdd m₀ 1))) Sum.inl)
        (fun l ↦ Sum.inr (Fin.natAdd (2 + m₀) l))
    let z0Var : anLang.Term (Fin n ⊕ Fin (2 + m₀ + m₁)) :=
      Term.var (Sum.inr (Fin.castAdd m₁ (Fin.castAdd m₀ 0)))
    let z1Var : anLang.Term (Fin n ⊕ Fin (2 + m₀ + m₁)) :=
      Term.var (Sum.inr (Fin.castAdd m₁ (Fin.castAdd m₀ 1)))
    let body : anLang.BoundedFormula (Fin n) (2 + m₀ + m₁) :=
      (BoundedFormula.relabel g₀ ψ₀ ⊓ BoundedFormula.relabel g₁ ψ₁) ⊓
        rLe z0Var z1Var
    let φ' : anLang.BoundedFormula Empty n :=
      BoundedFormula.relabel (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n)) (exMany body)
    refine ⟨φ', fun M _ _ xs ↦ ?_⟩
    let _ := anDivInvStructureOfRestricted M
    have hrel_t : ∀ (t : anDivInvLang.Term (Empty ⊕ Fin n)),
        (t.relabel e).realize xs = t.realize (Sum.elim Empty.elim xs) := fun t ↦ by
      rw [Term.realize_relabel]; congr 1; ext (a | i); exacts [a.elim, rfl]
    have hphi : φ'.Realize Empty.elim xs ↔
        ∃ (z₀ z₁ : M) (w₀ : Fin m₀ → M) (w₁ : Fin m₁ → M),
          (Formula.Realize ψ₀ (Fin.append (Fin.snoc xs z₀) w₀) ∧
            Formula.Realize ψ₁ (Fin.append (Fin.snoc xs z₁) w₁)) ∧
          RelMap (L := anLang) (RealExpansionRel.leSym : anLang.Relations 2) ![z₀, z₁] := by
      dsimp only [φ']
      rw [BoundedFormula.realize_relabel]
      have hsub : Sum.elim (Empty.elim : Empty → M) (xs ∘ Fin.castAdd 0) ∘
          (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n)) = xs := by ext i; rfl
      have hxs0 : xs ∘ (Fin.natAdd n : Fin 0 → Fin (n + 0)) = default := Subsingleton.elim _ _
      rw [hsub, hxs0]
      change Formula.Realize (exMany body) xs ↔ _
      rw [realize_exMany]
      constructor
      · rintro ⟨w, hw⟩
        let z₀ : M := w (Fin.castAdd m₁ (Fin.castAdd m₀ 0))
        let z₁ : M := w (Fin.castAdd m₁ (Fin.castAdd m₀ 1))
        let w₀ : Fin m₀ → M := fun l ↦ w (Fin.castAdd m₁ (Fin.natAdd 2 l))
        let w₁ : Fin m₁ → M := fun l ↦ w (Fin.natAdd (2 + m₀) l)
        refine ⟨z₀, z₁, w₀, w₁, ?_⟩
        dsimp only [body] at hw
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf,
          BoundedFormula.realize_relabel, BoundedFormula.realize_relabel,
          realize_rLe] at hw
        have h0 : Sum.elim xs (w ∘ Fin.castAdd 0) ∘ g₀ =
            Fin.append (Fin.snoc xs z₀) w₀ := by
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [g₀, z₀]
          · simp [g₀, w₀]
        have h1 : Sum.elim xs (w ∘ Fin.castAdd 0) ∘ g₁ =
            Fin.append (Fin.snoc xs z₁) w₁ := by
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [g₁, z₁]
          · simp [g₁, w₁]
        have hw0 : w ∘ (Fin.natAdd (2 + m₀ + m₁) : Fin 0 → Fin (2 + m₀ + m₁ + 0)) = default :=
          Subsingleton.elim _ _
        rw [h0, h1, hw0] at hw
        exact hw
      · rintro ⟨z₀, z₁, w₀, w₁, ⟨hw₀, hw₁⟩, hle⟩
        refine ⟨Fin.append (Fin.append ![z₀, z₁] w₀) w₁, ?_⟩
        dsimp only [body]
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf,
          BoundedFormula.realize_relabel, BoundedFormula.realize_relabel,
          realize_rLe]
        have h0 : Sum.elim xs (Fin.append (Fin.append ![z₀, z₁] w₀) w₁ ∘ Fin.castAdd 0) ∘
            g₀ = Fin.append (Fin.snoc xs z₀) w₀ := by
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [g₀]
          · simp [g₀]
        have h1 : Sum.elim xs (Fin.append (Fin.append ![z₀, z₁] w₀) w₁ ∘ Fin.castAdd 0) ∘
            g₁ = Fin.append (Fin.snoc xs z₁) w₁ := by
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [g₁]
          · simp [g₁]
        have hw0 : Fin.append (Fin.append ![z₀, z₁] w₀) w₁ ∘
            (Fin.natAdd (2 + m₀ + m₁) : Fin 0 → Fin (2 + m₀ + m₁ + 0)) = default :=
          Subsingleton.elim _ _
        rw [h0, h1, hw0]
        refine ⟨⟨hw₀, hw₁⟩, ?_⟩
        convert hle using 1
        ext i; fin_cases i <;> simp [z0Var, z1Var]
    rw [hphi]
    change RelMap (L := anLang) (RealExpansionRel.leSym : anLang.Relations 2)
      (fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) ↔ _
    constructor
    · intro hle
      let z₀ := (ts 0).realize (Sum.elim Empty.elim xs)
      let z₁ := (ts 1).realize (Sum.elim Empty.elim xs)
      obtain ⟨w₀, hw₀⟩ := (hψ₀ M xs z₀).mp (hrel_t (ts 0)).symm
      obtain ⟨w₁, hw₁⟩ := (hψ₁ M xs z₁).mp (hrel_t (ts 1)).symm
      refine ⟨z₀, z₁, w₀, w₁, ⟨hw₀, hw₁⟩, ?_⟩
      convert hle using 1; ext i; fin_cases i <;> rfl
    · rintro ⟨z₀, z₁, w₀, w₁, ⟨hw₀, hw₁⟩, hle⟩
      have h0 := (hψ₀ M xs z₀).mpr ⟨w₀, hw₀⟩
      have h1 := (hψ₁ M xs z₁).mpr ⟨w₁, hw₁⟩
      rw [hrel_t] at h0 h1
      convert hle using 1
      ext i; fin_cases i
      · exact h0.symm
      · exact h1.symm
  | _, .imp φ₁ φ₂ => by
    obtain ⟨φ₁', h₁⟩ := exists_an_boundedFormula_of_anDivInv φ₁
    obtain ⟨φ₂', h₂⟩ := exists_an_boundedFormula_of_anDivInv φ₂
    exact ⟨φ₁' ⟹ φ₂', fun M _ _ xs ↦ by
      simp only [BoundedFormula.realize_imp]; exact imp_congr (h₁ M xs) (h₂ M xs)⟩
  | _, .all φ => by
    obtain ⟨φ', h⟩ := exists_an_boundedFormula_of_anDivInv φ
    exact ⟨φ'.all, fun M _ _ xs ↦ by
      simp only [BoundedFormula.realize_all]
      exact forall_congr' fun a ↦ h M (Fin.snoc xs a)⟩

private lemma models_realExpansionTheory_anDivInv_of_restricted
    (M : Type) [anLang.Structure M] [M ⊨ realExpansionTheory Real.restrictedAnalyticFamily] :
    @Theory.Model anDivInvLang M (anDivInvStructureOfRestricted M)
      (realExpansionTheory Real.anDivInvFamily) := by
  have _ := real_models_restrictedAnalytic
  let _ := anDivInvStructureOfRestricted M
  rw [Theory.model_iff]
  intro σ hσ
  obtain ⟨σ', hσ'⟩ := exists_an_boundedFormula_of_anDivInv σ
  have hR_σ : @BoundedFormula.Realize anDivInvLang ℝ (anDivInvStructureOfRestricted ℝ) Empty 0
      σ Empty.elim default := by
    rw [anDivInvStructureOfRestricted_real_eq]
    rw [mem_realExpansionTheory_iff, Sentence.Realize, Formula.Realize] at hσ
    convert hσ using 1
  have hR_σ' : Sentence.Realize (M := ℝ) σ' := by
    rw [Sentence.Realize, Formula.Realize]
    convert (hσ' ℝ default).mp hR_σ using 1
  have hM_σ' : Sentence.Realize (M := M) σ' :=
    Theory.realize_sentence_of_mem (realExpansionTheory Real.restrictedAnalyticFamily) hR_σ'
  have hM_σ : @BoundedFormula.Realize anDivInvLang M (anDivInvStructureOfRestricted M) Empty 0
      σ Empty.elim default := (hσ' M default).mpr (by
    rw [Sentence.Realize, Formula.Realize] at hM_σ'; convert hM_σ' using 1)
  rw [Sentence.Realize, Formula.Realize]
  convert hM_σ using 1

/-- **Model Completeness of $\mathbb{R}_{\mathrm{an}}$**: the complete first-order theory
`realExpansionTheory Real.restrictedAnalyticFamily` is model-complete. -/
theorem isModelComplete_realExpansionTheory_restrictedAnalytic :
    (realExpansionTheory Real.restrictedAnalyticFamily).IsModelComplete := by
  intro M N f
  let _ : anDivInvLang.Structure M := anDivInvStructureOfRestricted M
  let _ : anDivInvLang.Structure N := anDivInvStructureOfRestricted N
  have _ : M ⊨ realExpansionTheory Real.anDivInvFamily :=
    models_realExpansionTheory_anDivInv_of_restricted M
  have _ : N ⊨ realExpansionTheory Real.anDivInvFamily :=
    models_realExpansionTheory_anDivInv_of_restricted N
  have hinv_map : ∀ x : M, f (invM M x) = invM N (f x) := fun x ↦ by
    have hM := (realize_invGraphAt_iff_eq_invM M
      (Term.var (Sum.inr 0 : Empty ⊕ Fin 2)) (Term.var (Sum.inr 1)) default ![x, invM M x]).mpr rfl
    have hN := (isQF_invGraphAt _ _).realize_embedding f (v := default)
      (xs := ![x, invM M x]) |>.mpr hM
    rw [realize_invGraphAt_iff_eq_invM] at hN
    simpa [Function.comp_apply] using hN
  have hdiv_map : ∀ x y : M, f (divM M x y) = divM N (f x) (f y) := fun x y ↦ by
    have hM := (realize_divGraphAt_iff_eq_divM M
      (Term.var (Sum.inr 0 : Empty ⊕ Fin 3)) (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))
      default ![x, y, divM M x y]).mpr rfl
    have hN := (isQF_divGraphAt _ _ _).realize_embedding f (v := default)
      (xs := ![x, y, divM M x y]) |>.mpr hM
    rw [realize_divGraphAt_iff_eq_divM] at hN
    simpa [Function.comp_apply] using hN
  let f' : (M : Type) ↪[anDivInvLang] (N : Type) :=
    { toEmbedding := f.toEmbedding
      map_fun' := fun {k} s x ↦ by
        classical
        cases s with
        | constSym r => exact f.map_fun (RealExpansionFunc.constSym r) x
        | addSym => exact f.map_fun RealExpansionFunc.addSym x
        | mulSym => exact f.map_fun RealExpansionFunc.mulSym x
        | familySym g hg =>
          change f (if h : g ∈ Real.restrictedAnalyticFamily k then _ else _) =
            if h : g ∈ Real.restrictedAnalyticFamily k then _ else _
          split_ifs with h
          · exact f.map_fun (RealExpansionFunc.familySym g h) x
          · rcases k with _ | _ | _ | k
            · exact (hg.resolve_left h).elim
            · exact hinv_map (x 0)
            · exact hdiv_map (x 0) (x 1)
            · exact (hg.resolve_left h).elim
      map_rel' := fun {k} r x ↦ by cases r; exact f.map_rel RealExpansionRel.leSym x }
  let g' : (M : Type) ↪ₑ[anDivInvLang] (N : Type) :=
    hasQuantifierElimination_realExpansionTheory_anDivInv.elementaryEmbeddingOfEmbedding f'
  have _ : anToAnDivInv.IsExpansionOn M := anToAnDivInv_isExpansionOn M
  have _ : anToAnDivInv.IsExpansionOn N := anToAnDivInv_isExpansionOn N
  refine ⟨{ toFun := f
            map_formula' := fun n φ x ↦ by
              have h := g'.map_formula (anToAnDivInv.onBoundedFormula φ) x
              simp only [Formula.Realize, LHom.realize_onBoundedFormula] at h
              exact h }, rfl⟩

private lemma exists_ex_graph_real_of_isTermFun {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun Real.anDivInvFamily f) :
    ∃ (m : ℕ) (A : Set (Fin (n + 1 + m) → ℝ)),
      IsQFDefinableIn Real.restrictedAnalyticFamily A ∧
      ∀ (x : Fin n → ℝ) (z : ℝ),
        z = f x ↔ ∃ w : Fin m → ℝ, Fin.append (Fin.snoc x z) w ∈ A := by
  have _ := real_models_restrictedAnalytic
  obtain ⟨t, ht⟩ := isTermFun_iff_exists_term.mp hf
  obtain ⟨m, ψ, hψ_qf, hψ⟩ := exists_an_qf_graph_of_anDivInv_term t
  let ψ0 : anLang.BoundedFormula Empty (n + 1 + m) :=
    BoundedFormula.relabel (fun i : Fin (n + 1 + m) ↦ (Sum.inr i : Empty ⊕ Fin (n + 1 + m))) ψ
  refine ⟨m, {p : Fin (n + 1 + m) → ℝ | ψ0.Realize Empty.elim p},
    isQFDefinableIn_of_isQF_boundedFormula (hψ_qf.relabel _), fun x z ↦ ?_⟩
  have hreal := hψ ℝ x z
  rw [anDivInvStructureOfRestricted_real_eq, ht x] at hreal
  refine hreal.trans (exists_congr fun w ↦ ?_)
  dsimp only [ψ0, Set.mem_ofPred_eq]
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

private lemma isExistentialDefinableIn_and_compl_of_isQFDefinableIn_anDivInv {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsQFDefinableIn Real.anDivInvFamily S) :
    IsExistentialDefinableIn Real.restrictedAnalyticFamily S ∧
      IsExistentialDefinableIn Real.restrictedAnalyticFamily Sᶜ := by
  induction hS with
  | @sublevel f g hf hg =>
    obtain ⟨m₁, A₁, hA₁, hfA⟩ := exists_ex_graph_real_of_isTermFun hf
    obtain ⟨m₂, A₂, hA₂, hgA⟩ := exists_ex_graph_real_of_isTermFun hg
    let σ₁ : Fin (n + 1 + m₁) → Fin (n + (2 + m₁ + m₂)) :=
      Fin.addCases
        (Fin.lastCases (Fin.natAdd n (Fin.castAdd m₂ (Fin.castAdd m₁ 0)))
          (Fin.castAdd (2 + m₁ + m₂)))
        (fun l ↦ Fin.natAdd n (Fin.castAdd m₂ (Fin.natAdd 2 l)))
    let σ₂ : Fin (n + 1 + m₂) → Fin (n + (2 + m₁ + m₂)) :=
      Fin.addCases
        (Fin.lastCases (Fin.natAdd n (Fin.castAdd m₂ (Fin.castAdd m₁ 1)))
          (Fin.castAdd (2 + m₁ + m₂)))
        (fun l ↦ Fin.natAdd n (Fin.natAdd (2 + m₁) l))
    let i₀ : Fin (n + (2 + m₁ + m₂)) := Fin.natAdd n (Fin.castAdd m₂ (Fin.castAdd m₁ 0))
    let i₁ : Fin (n + (2 + m₁ + m₂)) := Fin.natAdd n (Fin.castAdd m₂ (Fin.castAdd m₁ 1))
    let B : Set (Fin (n + (2 + m₁ + m₂)) → ℝ) :=
      {p | p ∘ σ₁ ∈ A₁} ∩ {p | p ∘ σ₂ ∈ A₂}
    have hB : IsQFDefinableIn Real.restrictedAnalyticFamily B :=
      (hA₁.preimage_coord σ₁).inter (hA₂.preimage_coord σ₂)
    have hproj : ∀ (R : ℝ → ℝ → Prop) (C : Set (Fin (n + (2 + m₁ + m₂)) → ℝ)),
        IsQFDefinableIn Real.restrictedAnalyticFamily C →
        (∀ p, p ∈ C ↔ R (p i₀) (p i₁)) →
        IsExistentialDefinableIn Real.restrictedAnalyticFamily {x : Fin n → ℝ | R (f x) (g x)} := by
      intro R C hC hCR
      refine ⟨2 + m₁ + m₂, B ∩ C, hB.inter hC, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, B, hCR]
      constructor
      · intro hR
        obtain ⟨w₁, hw₁⟩ := (hfA x (f x)).mp rfl
        obtain ⟨w₂, hw₂⟩ := (hgA x (g x)).mp rfl
        refine ⟨Fin.append (Fin.append ![f x, g x] w₁) w₂, ⟨?_, ?_⟩, ?_⟩
        · convert hw₁ using 1
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [σ₁]
          · simp [σ₁]
        · convert hw₂ using 1
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [σ₂]
          · simp [σ₂]
        · simpa [i₀, i₁] using hR
      · rintro ⟨w, ⟨hw₁, hw₂⟩, hR⟩
        let y₀ : ℝ := w (Fin.castAdd m₂ (Fin.castAdd m₁ 0))
        let y₁ : ℝ := w (Fin.castAdd m₂ (Fin.castAdd m₁ 1))
        let w₁ : Fin m₁ → ℝ := fun l ↦ w (Fin.castAdd m₂ (Fin.natAdd 2 l))
        let w₂ : Fin m₂ → ℝ := fun l ↦ w (Fin.natAdd (2 + m₁) l)
        have h1 : y₀ = f x := (hfA x y₀).mpr ⟨w₁, by
          convert hw₁ using 1
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [σ₁, y₀]
          · simp [σ₁, w₁]⟩
        have h2 : y₁ = g x := (hgA x y₁).mpr ⟨w₂, by
          convert hw₂ using 1
          ext p; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p
          · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [σ₂, y₁]
          · simp [σ₂, w₂]⟩
        rw [← h1, ← h2]
        simpa [i₀, i₁, y₀, y₁] using hR
    refine ⟨hproj (· ≤ ·) (basicSublevelSet (fun p ↦ p i₀) (fun p ↦ p i₁))
        (IsQFDefinableIn.sublevel (IsTermFun.proj i₀) (IsTermFun.proj i₁)) (fun _ ↦ Iff.rfl),
      (hproj (fun a b ↦ b < a) {p | p i₁ < p i₀}
        (IsQFDefinableIn.ltLocus (IsTermFun.proj i₁) (IsTermFun.proj i₀)) (fun _ ↦ Iff.rfl)).of_eq
        (by ext x; simp)⟩
  | empty => exact ⟨IsExistentialDefinableIn.empty,
      IsExistentialDefinableIn.univ.of_eq Set.compl_empty.symm⟩
  | univ => exact ⟨IsExistentialDefinableIn.univ,
      IsExistentialDefinableIn.empty.of_eq Set.compl_univ.symm⟩
  | compl _ ih => exact ⟨ih.2, ih.1.of_eq (compl_compl _).symm⟩
  | union _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.union ih₂.1, (ih₁.2.inter ih₂.2).of_eq (Set.compl_union _ _).symm⟩
  | inter _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.inter ih₂.1, (ih₁.2.union ih₂.2).of_eq (Set.compl_inter _ _).symm⟩

/-- **Gabrielov's Theorem of the Complement**: in every dimension `n`, the complement of any
existentially definable subset of $\mathbb{R}^n$ in $\mathbb{R}_{\mathrm{an}}$ is again
existentially definable in $\mathbb{R}_{\mathrm{an}}$. -/
theorem isExistentialDefinableIn_compl_restrictedAnalytic :
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn Real.restrictedAnalyticFamily S →
        IsExistentialDefinableIn Real.restrictedAnalyticFamily Sᶜ := by
  intro n S hS
  have hDef_anDiv : (Set.univ : Set ℝ).Definable anDivInvLang Sᶜ :=
    realExpansion_definable_mono Real.restrictedAnalyticFamily_subset_anDivInvFamily
      hS.definable_univ.compl
  have hQF_anDiv : IsQFDefinableIn Real.anDivInvFamily Sᶜ :=
    (isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory
      hasQuantifierElimination_realExpansionTheory_anDivInv).mp hDef_anDiv
  exact (isExistentialDefinableIn_and_compl_of_isQFDefinableIn_anDivInv hQF_anDiv).1

end GabrielovComplement

end FirstOrder.Language
