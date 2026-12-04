/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.Arithmetic.LindenbaumCompletion

/-!
# Arithmetized Completeness Theorem and End Extensions Refuting $\mathrm{Con}(\mathsf{PA})$

This module proves the Hilbert–Bernays–Feferman–Kaye Arithmetized Completeness Theorem in
end-extension form: given any arithmetical theory presentation `P : ArithTheoryPresentation`
extending `peanoTheory` (`peanoTheory ⊆ P.theory`) and any model `M ⊨ peanoTheory` satisfying
`M ⊨ P.conSentence`, the parameter-definable Skolem Henkin quotient of the greedy Lindenbaum
completion `P.MemLindenbaum` inside `M` yields a model `N ⊨ P.theory` in the same universe together
with a `Language.arithmetic` end extension `f : M ↪[Language.arithmetic] N`. Combining this with
internalized Gödel's Second Incompleteness Theorem (`peanoPresentation.addSentence
(∼peanoPresentation.conSentence)`) yields end extensions (and proper end extensions whenever
`M ⊨ peanoPresentation.conSentence`, in particular for `M = ℕ`) of models of `peanoTheory` that
refute `peanoPresentation.conSentence`.

## Main declarations

- `FirstOrder.Arithmetic.ArithTheoryPresentation.exists_endExtension_models_of_conSentence`:
  if `peanoTheory ⊆ P.theory` and `M ⊨ peanoTheory` satisfies `M ⊨ P.conSentence`, then `M` admits
  a `Language.arithmetic` end extension `f : M ↪[Language.arithmetic] N` into a model
  `N ⊨ P.theory` in the same universe.
- `FirstOrder.Arithmetic.exists_endExtension_models_peanoTheory_not_conSentence`:
  every model `M ⊨ peanoTheory` admits an end extension `f : M ↪[Language.arithmetic] N` into a
  model `N ⊨ peanoTheory` refuting `peanoPresentation.conSentence`.
- `FirstOrder.Arithmetic.exists_properEndExtension_models_peanoTheory_not_conSentence`:
  every model `M ⊨ peanoTheory` satisfying `M ⊨ peanoPresentation.conSentence` admits a proper end
  extension `f : M ↪[Language.arithmetic] N` into a model `N ⊨ peanoTheory` refuting
  `peanoPresentation.conSentence`.
- `FirstOrder.Arithmetic.exists_nat_properEndExtension_not_conSentence`:
  specialization to the standard model `ℕ` yielding a proper end extension of `ℕ` (a nonstandard
  model of `peanoTheory`) refuting `peanoPresentation.conSentence`.
-/

public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open scoped FirstOrder.Language

universe u

/-! ### 1. Parameter-Definable Skolem Functions and Evaluation in `P.MemLindenbaum` -/

section SkolemBasics

private lemma uniq_eq_M {α : Type*} {Q : α → Prop} (h : ∃! x, Q x) {a b : α}
    (ha : Q a) (hb : Q b) : a = b := by
  obtain ⟨_, _, hu⟩ := h; exact (hu a ha).trans (hu b hb).symm

private def isSkolemFormula (δ : Language.arithmetic.BoundedFormula Empty 2) : Prop :=
  ∀ (N : Type) [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N] [N ⊨ peanoTheory]
    (x : N), ∃! y : N, δ.Realize Empty.elim ![x, y]

private abbrev SkolemFn : Type :=
  { δ : Language.arithmetic.BoundedFormula Empty 2 // isSkolemFormula δ }

private noncomputable def skolemEval (N : Type) [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] [N ⊨ peanoTheory] (δ : SkolemFn) (x : N) : N :=
  Classical.choose (δ.2 N x).exists

private lemma skolemEval_spec (N : Type) [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] [N ⊨ peanoTheory] (δ : SkolemFn) (x : N) :
    δ.1.Realize Empty.elim ![x, skolemEval N δ x] :=
  Classical.choose_spec (δ.2 N x).exists

attribute [irreducible] skolemEval

private lemma skolemEval_eq_of_realize {N : Type} [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] [N ⊨ peanoTheory] (δ : SkolemFn) {x y : N}
    (hy : δ.1.Realize Empty.elim ![x, y]) : y = skolemEval N δ x :=
  uniq_eq_M (δ.2 N x) hy (skolemEval_spec N δ x)

private def wrapSkolem {k : ℕ} (δs : Fin k → SkolemFn) :
    ∀ j ≤ k, Language.arithmetic.BoundedFormula Empty (k + j) →
      Language.arithmetic.BoundedFormula Empty k
  | 0, _, ψ => ψ.substBound (fun i : Fin k ↦ &i)
  | j + 1, hj, ψ =>
    wrapSkolem δs j (Nat.le_of_succ_le hj)
      (∃' ((δs ⟨j, hj⟩).1.substBound
        ![&⟨j, Nat.lt_add_right (j + 1) hj⟩, &(Fin.last (k + j))] ⊓ ψ))

private lemma realize_wrapSkolem {N : Type} [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] [N ⊨ peanoTheory] {k : ℕ} (δs : Fin k → SkolemFn) :
    ∀ (j : ℕ) (hj : j ≤ k) (ψ : Language.arithmetic.BoundedFormula Empty (k + j)) (zs : Fin k → N),
      (wrapSkolem δs j hj ψ).Realize Empty.elim zs ↔
        ψ.Realize Empty.elim (Fin.append zs (fun i : Fin j ↦
          skolemEval N (δs ⟨i.1, i.2.trans_le hj⟩) (zs ⟨i.1, i.2.trans_le hj⟩)))
  | 0, _, ψ, zs => by
    simp only [wrapSkolem, realize_substBound]
    refine iff_of_eq (congrArg (ψ.Realize Empty.elim) ?_)
    ext i; exact (Fin.append_left zs _ ⟨i.1, i.2⟩).symm
  | j + 1, hj, ψ, zs => by
    rw [wrapSkolem, realize_wrapSkolem δs j (Nat.le_of_succ_le hj)]
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substBound]
    have hδ : ∀ y : N,
        (δs ⟨j, hj⟩).1.Realize Empty.elim (fun i ↦ Term.realize (Sum.elim Empty.elim
          (Fin.snoc (Fin.append zs (fun i : Fin j ↦
            skolemEval N (δs ⟨i.1, i.2.trans_le (Nat.le_of_succ_le hj)⟩)
              (zs ⟨i.1, i.2.trans_le (Nat.le_of_succ_le hj)⟩))) y))
          (![&⟨j, Nat.lt_add_right (j + 1) hj⟩, &(Fin.last (k + j))] i)) ↔
        y = skolemEval N (δs ⟨j, hj⟩) (zs ⟨j, hj⟩) := fun y ↦ by
      have hvec : (fun i : Fin 2 ↦
          @Term.realize Language.arithmetic N _ (Empty ⊕ Fin (k + j + 1)) (Sum.elim Empty.elim
            (Fin.snoc (Fin.append zs (fun i : Fin j ↦
              skolemEval N (δs ⟨i.1, i.2.trans_le (Nat.le_of_succ_le hj)⟩)
                (zs ⟨i.1, i.2.trans_le (Nat.le_of_succ_le hj)⟩))) y))
            (![&⟨j, Nat.lt_add_right (j + 1) hj⟩, &(Fin.last (k + j))] i)) =
          ![zs ⟨j, hj⟩, y] := by
        ext i; fin_cases i
        · have hcast : (⟨j, Nat.lt_add_right (j + 1) hj⟩ : Fin (k + j + 1)) =
              (Fin.castAdd j ⟨j, hj⟩).castSucc := rfl
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Function.comp_apply,
            Term.realize_var, Sum.elim_inr, hcast, Fin.snoc_castSucc, Fin.append_left]
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
      rw [hvec]
      exact ⟨skolemEval_eq_of_realize (δs ⟨j, hj⟩),
        fun hy ↦ hy ▸ skolemEval_spec N (δs ⟨j, hj⟩) (zs ⟨j, hj⟩)⟩
    have happ : Fin.snoc (Fin.append zs (fun i : Fin j ↦
          skolemEval N (δs ⟨i.1, i.2.trans_le (Nat.le_of_succ_le hj)⟩)
            (zs ⟨i.1, i.2.trans_le (Nat.le_of_succ_le hj)⟩)))
        (skolemEval N (δs ⟨j, hj⟩) (zs ⟨j, hj⟩)) =
        Fin.append zs (fun i : Fin (j + 1) ↦
          skolemEval N (δs ⟨i.1, i.2.trans_le hj⟩) (zs ⟨i.1, i.2.trans_le hj⟩)) := by
      ext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · rw [Fin.snoc_last]
        have hl : Fin.cast (Nat.add_assoc k j 1) (Fin.last (k + j)) =
            Fin.natAdd k (Fin.last j) := by ext; simp
        change _ = Fin.append zs _ (Fin.cast (Nat.add_assoc k j 1) (Fin.last (k + j)))
        rw [hl, Fin.append_right]; rfl
      · rw [Fin.snoc_castSucc]; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i'
        · have ha : (Fin.castAdd j a).castSucc = Fin.castAdd (j + 1) a := by ext; simp
          rw [ha, Fin.append_left, Fin.append_left]
        · have hb : (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc := by ext; simp
          rw [hb, Fin.append_right, Fin.append_right]; rfl
    exact ⟨fun ⟨y, hy1, hy2⟩ ↦ by rwa [(hδ y).mp hy1, happ] at hy2,
      fun h ↦ ⟨skolemEval N (δs ⟨j, hj⟩) (zs ⟨j, hj⟩), (hδ _).mpr rfl, by rwa [happ]⟩⟩

private def evalSkolemFormula {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k)
    (δs : Fin k → SkolemFn) : Language.arithmetic.BoundedFormula Empty k :=
  wrapSkolem δs k le_rfl (φ.substBound (fun i : Fin k ↦ &(Fin.natAdd k i)))

private lemma realize_evalSkolemFormula {N : Type} [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] [N ⊨ peanoTheory] {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty k) (δs : Fin k → SkolemFn) (zs : Fin k → N) :
    (evalSkolemFormula φ δs).Realize Empty.elim zs ↔
      φ.Realize Empty.elim (fun i : Fin k ↦ skolemEval N (δs i) (zs i)) := by
  rw [evalSkolemFormula, realize_wrapSkolem, realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext i; simp [Fin.append, Fin.addCases]))

private abbrev PreElem (M : Type u) : Type u := SkolemFn × M

@[irreducible]
private def holdsInTStar (P : ArithTheoryPresentation) {M : Type u} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty k) (elts : Fin k → PreElem M) : Prop :=
  ∃ b : M, SubstNumVec (fun i ↦ (elts i).2)
      (encodeBoundedFormula (evalSkolemFormula φ (fun i ↦ (elts i).1)) : M) b ∧
    P.MemLindenbaum b

private lemma holdsInTStar_def (P : ArithTheoryPresentation) {M : Type u} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty k) (elts : Fin k → PreElem M) :
    holdsInTStar P φ elts ↔
      ∃ b : M, SubstNumVec (fun i ↦ (elts i).2)
          (encodeBoundedFormula (evalSkolemFormula φ (fun i ↦ (elts i).1)) : M) b ∧
        P.MemLindenbaum b := by
  unfold holdsInTStar; rfl

private def henkinRel (P : ArithTheoryPresentation) {M : Type u} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] (e₁ e₂ : PreElem M) : Prop :=
  holdsInTStar P (&0 =' &1) ![e₁, e₂]

private def skolemId : SkolemFn :=
  ⟨&0 =' &1, fun _ _ _ _ _ x ↦ ⟨x, by simp, fun y hy ↦ by simp at hy; exact hy.symm⟩⟩

@[simp]
private lemma skolemEval_skolemId {N : Type} [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] [N ⊨ peanoTheory] (x : N) :
    skolemEval N skolemId x = x := by
  have h := skolemEval_spec N skolemId x; simp [skolemId] at h; exact h.symm

private def skolemBin (f : Language.arithmetic.Functions 2) (δ₁ δ₂ : SkolemFn) : SkolemFn :=
  ⟨∃' ∃' ∃' ∃' (pairFormula.substBound ![&2, &3, &0] ⊓ δ₁.1.substBound ![&2, &4] ⊓
     δ₂.1.substBound ![&3, &5] ⊓ (&1 =' Term.func f ![&4, &5])),
   fun N _ _ _ _ p ↦ by
     obtain ⟨⟨a, b⟩, ⟨hp, _⟩, hp_u⟩ := existsUnique_unpair_of_models_peanoTheory p
     let res := Structure.funMap f ![skolemEval N δ₁ a, skolemEval N δ₂ b]
     have hunf : ∀ y : N,
         (∃' ∃' ∃' ∃' (pairFormula.substBound ![&2, &3, &0] ⊓ δ₁.1.substBound ![&2, &4] ⊓
           δ₂.1.substBound ![&3, &5] ⊓ (&1 =' Term.func f ![&4, &5]))).Realize Empty.elim ![p, y] ↔
         ∃ a' b' u₁ u₂ : N, pairFormula.Realize Empty.elim ![a', b', p] ∧
           δ₁.1.Realize Empty.elim ![a', u₁] ∧ δ₂.1.Realize Empty.elim ![b', u₂] ∧
           y = Structure.funMap f ![u₁, u₂] := fun y ↦ by
       simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
         BoundedFormula.realize_bdEqual, realize_substBound, Term.realize_func, and_assoc]
       refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
         and_congr (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp))) <|
         and_congr (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp))) <|
         and_congr (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp))) <|
         iff_of_eq (congr_arg₂ Eq (by simp)
           (congrArg (Structure.funMap f) (by ext i; fin_cases i <;> simp)))
     refine ⟨res, (hunf res).mpr ⟨a, b, _, _, hp, skolemEval_spec N δ₁ a, skolemEval_spec N δ₂ b,
       rfl⟩, fun y hy ↦ ?_⟩
     obtain ⟨a', b', u₁, u₂, hp', h1, h2, hy_eq⟩ := (hunf y).mp hy
     obtain ⟨rfl, rfl⟩ :=
       Prod.mk.inj (hp_u (a', b') ⟨hp', pairFormula_le_of_models_peanoTheory hp'⟩)
     rw [hy_eq, skolemEval_eq_of_realize δ₁ h1, skolemEval_eq_of_realize δ₂ h2]⟩

private lemma skolemEval_skolemBin {N : Type} [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] [N ⊨ peanoTheory] (f : Language.arithmetic.Functions 2)
    (δ₁ δ₂ : SkolemFn) {a b p : N} (hp : pairFormula.Realize Empty.elim ![a, b, p]) :
    skolemEval N (skolemBin f δ₁ δ₂) p =
      Structure.funMap f ![skolemEval N δ₁ a, skolemEval N δ₂ b] := by
  symm; refine skolemEval_eq_of_realize (skolemBin f δ₁ δ₂) ?_
  simp only [skolemBin, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_substBound, Term.realize_func]
  refine ⟨a, b, skolemEval N δ₁ a, skolemEval N δ₂ b, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · convert hp using 1; ext i; fin_cases i <;> simp
  · convert skolemEval_spec N δ₁ a using 1; ext i; fin_cases i <;> simp
  · convert skolemEval_spec N δ₂ b using 1; ext i; fin_cases i <;> simp
  · simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr]
    exact congrArg (Structure.funMap f) (by ext i; fin_cases i <;> simp)

private def unpackAux : ∀ j : ℕ, Language.arithmetic.BoundedFormula Empty (2 + j) →
    Language.arithmetic.BoundedFormula Empty 2
  | 0, χ => χ
  | j + 1, χ => unpackAux j (∃' χ)

private lemma realize_unpackAux {N : Type*} [Language.arithmetic.Structure N] :
    ∀ (j : ℕ) (χ : Language.arithmetic.BoundedFormula Empty (2 + j)) (p w : N),
      (unpackAux j χ).Realize Empty.elim ![p, w] ↔
        ∃ zs : Fin j → N, χ.Realize Empty.elim (Fin.append ![p, w] zs)
  | 0, χ, p, w => by
    simp only [unpackAux]
    exact ⟨fun h ↦ ⟨Fin.elim0, by convert h using 1; ext i; fin_cases i <;>
        simp [Fin.append, Fin.addCases]⟩,
      fun ⟨_, h⟩ ↦ by convert h using 1; ext i; fin_cases i <;> simp [Fin.append, Fin.addCases]⟩
  | j + 1, χ, p, w => by
    rw [unpackAux, realize_unpackAux j (∃' χ) p w]
    simp only [BoundedFormula.realize_ex]
    have hsnoc_app : ∀ (zs : Fin j → N) (u : N),
        Fin.snoc (Fin.append ![p, w] zs) u =
          (Fin.append ![p, w] (Fin.snoc zs u)) ∘ Fin.cast (Nat.add_assoc 2 j 1) := by
      intro zs u; ext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [Fin.snoc_last, Function.comp_apply]
        have h : Fin.cast (Nat.add_assoc 2 j 1) (Fin.last (2 + j)) =
            Fin.natAdd 2 (Fin.last j) := by ext; simp
        rw [h, Fin.append_right, Fin.snoc_last]
      · simp only [Fin.snoc_castSucc, Function.comp_apply]
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i'
        · have h : Fin.cast (Nat.add_assoc 2 j 1) (Fin.castAdd j a).castSucc =
              Fin.castAdd (j + 1) a := by ext; simp
          rw [h, Fin.append_left, Fin.append_left]
        · have h : Fin.cast (Nat.add_assoc 2 j 1) (Fin.natAdd 2 b).castSucc =
              Fin.natAdd 2 b.castSucc := by ext; simp
          rw [h, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
    exact ⟨fun ⟨zs, u, h⟩ ↦ ⟨Fin.snoc zs u, by rwa [hsnoc_app zs u] at h⟩,
      fun ⟨zs, h⟩ ↦ ⟨Fin.init zs, zs (Fin.last j), by
        rwa [hsnoc_app (Fin.init zs) (zs (Fin.last j)), Fin.snoc_init_self]⟩⟩

private def unpackFormula {k : ℕ} (χ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  unpackAux k
    ((pairVecFormula k).substBound
        (Fin.snoc (fun i : Fin k ↦ &(Fin.natAdd 2 i)) (&(Fin.castAdd k (0 : Fin 2)))) ⊓
     χ.substBound
        (Fin.snoc (fun i : Fin k ↦ &(Fin.natAdd 2 i)) (&(Fin.castAdd k (1 : Fin 2)))))

private lemma realize_unpackFormula {N : Type*} [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {k : ℕ} (χ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (p w : N) :
    (unpackFormula χ).Realize Empty.elim ![p, w] ↔
      ∃ zs : Fin k → N, (pairVecFormula k).Realize Empty.elim (Fin.snoc zs p) ∧
        χ.Realize Empty.elim (Fin.snoc zs w) := by
  rw [unpackFormula, realize_unpackAux]
  refine exists_congr fun zs ↦ ?_
  simp only [BoundedFormula.realize_inf, realize_substBound]
  refine and_congr (iff_of_eq (congrArg _ ?_)) (iff_of_eq (congrArg _ ?_))
  · ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
      simp [Fin.append_left, Fin.append_right]
  · ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
      simp [Fin.append_left, Fin.append_right]

private def skolemWitness {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (δs : Fin k → SkolemFn) : SkolemFn :=
  let bad : Language.arithmetic.BoundedFormula Empty 2 :=
    unpackFormula (evalSkolemFormula (∼φ) (Fin.snoc δs skolemId))
  ⟨(bad ⊓ bdAllLt (&1) (∼(bad.substBound ![&0, &2]))) ⊔
    ((∀' (∼(bad.substBound ![&0, &2]))) ⊓ (&1 =' 0)),
   fun N _ _ _ _ p ↦ by
     have hbad_lt : ∀ y : N,
         (bdAllLt (&1) (∼(bad.substBound ![&0, &2]))).Realize Empty.elim ![p, y] ↔
         ∀ u < y, ¬ bad.Realize Empty.elim ![p, u] := fun y ↦ by
       simp only [realize_bdAllLt, BoundedFormula.realize_not, realize_substBound]
       exact forall_congr' fun _ ↦ imp_congr Iff.rfl (not_congr
         (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp))))
     have hbad_all : ∀ y : N,
         (∀' (∼(bad.substBound ![&0, &2]))).Realize Empty.elim ![p, y] ↔
         ∀ u : N, ¬ bad.Realize Empty.elim ![p, u] := fun y ↦ by
       simp only [BoundedFormula.realize_all, BoundedFormula.realize_not, realize_substBound]
       exact forall_congr' fun _ ↦ not_congr
         (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp)))
     have hunf : ∀ y : N,
         ((bad ⊓ bdAllLt (&1) (∼(bad.substBound ![&0, &2]))) ⊔
           ((∀' (∼(bad.substBound ![&0, &2]))) ⊓ (&1 =' 0))).Realize Empty.elim ![p, y] ↔
         (bad.Realize Empty.elim ![p, y] ∧ ∀ u < y, ¬ bad.Realize Empty.elim ![p, u]) ∨
         ((∀ u : N, ¬ bad.Realize Empty.elim ![p, u]) ∧ y = 0) := fun y ↦ by
       rw [BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
         hbad_lt y, hbad_all y, BoundedFormula.realize_bdEqual]
       simp only [realize_zero, Function.comp_apply, Term.realize_var, Sum.elim_inr,
         Matrix.cons_val_one, Matrix.cons_val_fin_one]
     by_cases hex : ∃ u : N, bad.Realize Empty.elim ![p, u]
     · obtain ⟨m, hm, hmin⟩ := pa_exists_least_boundedFormula bad ![p]
         (by simpa [ArithTheoryPresentation.fin_snoc_1] using hex)
       rw [ArithTheoryPresentation.fin_snoc_1] at hm
       have hmin' : ∀ u < m, ¬ bad.Realize Empty.elim ![p, u] := fun u hu ↦ by
         simpa [ArithTheoryPresentation.fin_snoc_1] using hmin u hu
       refine ⟨m, (hunf m).mpr (Or.inl ⟨hm, hmin'⟩), fun y hy ↦ ?_⟩
       rcases (hunf y).mp hy with ⟨hy_bad, hy_min⟩ | ⟨hall, _⟩
       · exact le_antisymm (le_of_not_gt fun hmy ↦ hy_min m hmy hm)
           (le_of_not_gt fun hym ↦ hmin' y hym hy_bad)
       · exact absurd hm (hall m)
     · push Not at hex
       refine ⟨0, (hunf 0).mpr (Or.inr ⟨hex, rfl⟩), fun y hy ↦ ?_⟩
       rcases (hunf y).mp hy with ⟨hy_bad, _⟩ | ⟨_, hy0⟩
       · exact absurd hy_bad (hex y)
       · exact hy0⟩

private lemma term_realize_congr {L : Language} {N : Type*} [L.Structure N] {α : Type*}
    {v₁ v₂ : α → N} (hv : ∀ a, v₁ a = v₂ a) (t : L.Term α) :
    t.realize v₁ = t.realize v₂ :=
  congrArg (fun v ↦ t.realize v) (funext hv)

end SkolemBasics

/-! ### 2. Quotient Model `HenkinModel` and Tarski's Truth Lemma -/

section HenkinModel

variable {P : ArithTheoryPresentation} {M : Type u} [CommSemiring M] [LinearOrder M]
  [CompatibleArithmetic M] [M ⊨ peanoTheory]

private lemma holdsInTStar_iff_of_substNumVec {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} {elts : Fin k → PreElem M} {b : M}
    (hb : SubstNumVec (fun i ↦ (elts i).2)
      (encodeBoundedFormula (evalSkolemFormula φ (fun i ↦ (elts i).1)) : M) b) :
    holdsInTStar P φ elts ↔ P.MemLindenbaum b := by
  rw [holdsInTStar_def]
  exact ⟨fun ⟨b', hb', hm⟩ ↦ by rwa [uniq_eq_M (existsUnique_substNumVec _ _) hb' hb] at hm,
    fun hm ↦ ⟨b, hb, hm⟩⟩

private lemma holdsInTStar_relabel_general (hPA : peanoTheory ⊆ P.theory)
    (hCon : M ⊨ P.conSentence) {k₁ k₂ k : ℕ}
    (φ₁ : Language.arithmetic.BoundedFormula Empty k₁)
    (φ₂ : Language.arithmetic.BoundedFormula Empty k₂)
    (elts₁ : Fin k₁ → PreElem M) (elts₂ : Fin k₂ → PreElem M)
    (ms : Fin k → M) (σ₁ : Fin k₁ → Fin k) (σ₂ : Fin k₂ → Fin k)
    (hσ₁ : ∀ i, ms (σ₁ i) = (elts₁ i).2) (hσ₂ : ∀ i, ms (σ₂ i) = (elts₂ i).2)
    (himp : ∀ (N : Type) [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N]
      [N ⊨ peanoTheory] (zs : Fin k → N),
      φ₁.Realize Empty.elim (fun i ↦ skolemEval N (elts₁ i).1 (zs (σ₁ i))) →
      φ₂.Realize Empty.elim (fun j ↦ skolemEval N (elts₂ j).1 (zs (σ₂ j)))) :
    holdsInTStar P φ₁ elts₁ → holdsInTStar P φ₂ elts₂ := by
  rw [holdsInTStar_def, holdsInTStar_def]
  rintro ⟨b₁, hb₁, hm₁⟩
  obtain ⟨b₂, hb₂, _⟩ := existsUnique_substNumVec (fun j ↦ (elts₂ j).2)
    (encodeBoundedFormula (evalSkolemFormula φ₂ (fun j ↦ (elts₂ j).1)))
  have hb₁' := substNumVec_relabel (fun i ↦ (elts₁ i).2) ms σ₁ hσ₁ _ hb₁
  have hb₂' := substNumVec_relabel (fun j ↦ (elts₂ j).2) ms σ₂ hσ₂ _ hb₂
  have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls
      ((evalSkolemFormula φ₁ (fun i ↦ (elts₁ i).1)).substBound (fun i ↦ &(σ₁ i)) ⟹
       (evalSkolemFormula φ₂ (fun j ↦ (elts₂ j).1)).substBound (fun j ↦ &(σ₂ j))) :=
    peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      rw [realize_alls_iff]; intro zs
      simp only [BoundedFormula.realize_imp, realize_substBound, realize_evalSkolemFormula,
        Function.comp_apply, Term.realize_var, Sum.elim_inr]
      exact himp N zs
  exact ⟨b₂, hb₂, P.memLindenbaum_substNumVec_imp_of_peanoModels hPA hCon hmod ms hb₁' hb₂' hm₁⟩

private lemma holdsInTStar_relabel2 (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k₁ k₂ k₃ k : ℕ}
    (φ₁ : Language.arithmetic.BoundedFormula Empty k₁)
    (φ₂ : Language.arithmetic.BoundedFormula Empty k₂)
    (φ₃ : Language.arithmetic.BoundedFormula Empty k₃)
    (elts₁ : Fin k₁ → PreElem M) (elts₂ : Fin k₂ → PreElem M) (elts₃ : Fin k₃ → PreElem M)
    (ms : Fin k → M) (σ₁ : Fin k₁ → Fin k) (σ₂ : Fin k₂ → Fin k) (σ₃ : Fin k₃ → Fin k)
    (hσ₁ : ∀ i, ms (σ₁ i) = (elts₁ i).2) (hσ₂ : ∀ i, ms (σ₂ i) = (elts₂ i).2)
    (hσ₃ : ∀ i, ms (σ₃ i) = (elts₃ i).2)
    (himp : ∀ (N : Type) [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N]
      [N ⊨ peanoTheory] (zs : Fin k → N),
      φ₁.Realize Empty.elim (fun i ↦ skolemEval N (elts₁ i).1 (zs (σ₁ i))) →
      φ₂.Realize Empty.elim (fun i ↦ skolemEval N (elts₂ i).1 (zs (σ₂ i))) →
      φ₃.Realize Empty.elim (fun i ↦ skolemEval N (elts₃ i).1 (zs (σ₃ i)))) :
    holdsInTStar P φ₁ elts₁ → holdsInTStar P φ₂ elts₂ → holdsInTStar P φ₃ elts₃ := by
  rw [holdsInTStar_def, holdsInTStar_def, holdsInTStar_def]
  rintro ⟨b₁, hb₁, hm₁⟩ ⟨b₂, hb₂, hm₂⟩
  obtain ⟨b₃, hb₃, _⟩ := existsUnique_substNumVec (fun i ↦ (elts₃ i).2)
    (encodeBoundedFormula (evalSkolemFormula φ₃ (fun i ↦ (elts₃ i).1)))
  have hb₁' := substNumVec_relabel (fun i ↦ (elts₁ i).2) ms σ₁ hσ₁ _ hb₁
  have hb₂' := substNumVec_relabel (fun i ↦ (elts₂ i).2) ms σ₂ hσ₂ _ hb₂
  have hb₃' := substNumVec_relabel (fun i ↦ (elts₃ i).2) ms σ₃ hσ₃ _ hb₃
  have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls
      ((evalSkolemFormula φ₁ (fun i ↦ (elts₁ i).1)).substBound (fun i ↦ &(σ₁ i)) ⟹
       (evalSkolemFormula φ₂ (fun i ↦ (elts₂ i).1)).substBound (fun i ↦ &(σ₂ i)) ⟹
       (evalSkolemFormula φ₃ (fun i ↦ (elts₃ i).1)).substBound (fun i ↦ &(σ₃ i))) :=
    peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      rw [realize_alls_iff]; intro zs
      simp only [BoundedFormula.realize_imp, realize_substBound, realize_evalSkolemFormula,
        Function.comp_apply, Term.realize_var, Sum.elim_inr]
      exact himp N zs
  exact ⟨b₃, hb₃,
    P.memLindenbaum_substNumVec_imp2_of_peanoModels hPA hCon hmod ms hb₁' hb₂' hb₃' hm₁ hm₂⟩

private lemma holdsInTStar_bot_iff (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k : ℕ} (elts : Fin k → PreElem M) : holdsInTStar P ⊥ elts ↔ False := by
  rw [holdsInTStar_def]
  refine ⟨fun ⟨b, hb, hm⟩ ↦ ?_, False.elim⟩
  have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls
      (evalSkolemFormula (⊥ : Language.arithmetic.BoundedFormula Empty k) (fun i ↦ (elts i).1) ⟹
        ⊥) :=
    peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      rw [realize_alls_iff]; intro zs
      simp only [BoundedFormula.realize_imp, realize_evalSkolemFormula, BoundedFormula.realize_bot]
      exact id
  exact P.not_memLindenbaum_bot hCon
    (P.memLindenbaum_substNumVec_imp_of_peanoModels hPA hCon hmod (fun i ↦ (elts i).2) hb
      (by
        have hp0 : (Nat.pair 0 0 : ℕ) = 0 := by decide
        rw [encodeBoundedFormula_bot, hp0, Nat.cast_zero]; exact substNumVec_bot _) hm)

private lemma holdsInTStar_imp_iff (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k : ℕ} (φ₁ φ₂ : Language.arithmetic.BoundedFormula Empty k) (elts : Fin k → PreElem M) :
    holdsInTStar P (φ₁ ⟹ φ₂) elts ↔ (holdsInTStar P φ₁ elts → holdsInTStar P φ₂ elts) := by
  let ms : Fin k → M := fun i ↦ (elts i).2
  let δs : Fin k → SkolemFn := fun i ↦ (elts i).1
  obtain ⟨b₁, hb₁, _⟩ :=
    existsUnique_substNumVec ms (encodeBoundedFormula (evalSkolemFormula φ₁ δs))
  obtain ⟨b₂, hb₂, _⟩ :=
    existsUnique_substNumVec ms (encodeBoundedFormula (evalSkolemFormula φ₂ δs))
  obtain ⟨b12, hb12, _⟩ :=
    existsUnique_substNumVec ms (encodeBoundedFormula (evalSkolemFormula (φ₁ ⟹ φ₂) δs))
  obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b₁ b₂
  have hb_imp := substNumVec_imp_std hb₁ hb₂ himp_c
  rw [holdsInTStar_iff_of_substNumVec hb12, holdsInTStar_iff_of_substNumVec hb₁,
    holdsInTStar_iff_of_substNumVec hb₂, ← P.memLindenbaum_imp_iff hCon himp_c]
  refine ⟨P.memLindenbaum_substNumVec_imp_of_peanoModels hPA hCon ?_ ms hb12 hb_imp,
    P.memLindenbaum_substNumVec_imp_of_peanoModels hPA hCon ?_ ms hb_imp hb12⟩ <;>
  · refine peanoTheory_models_of_compat fun N _ _ _ _ ↦ ?_
    rw [realize_alls_iff]; intro zs
    simp only [BoundedFormula.realize_imp, realize_evalSkolemFormula]; exact id

private lemma holdsInTStar_of_peanoModels (hPA : peanoTheory ⊆ P.theory)
    (hCon : M ⊨ P.conSentence) {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k)
    (elts : Fin k → PreElem M)
    (h : ∀ (N : Type) [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N] [N ⊨ peanoTheory]
      (zs : Fin k → N), φ.Realize Empty.elim (fun i ↦ skolemEval N (elts i).1 (zs i))) :
    holdsInTStar P φ elts := by
  obtain ⟨b, hb, _⟩ := existsUnique_substNumVec (fun i ↦ (elts i).2)
    (encodeBoundedFormula (evalSkolemFormula φ (fun i ↦ (elts i).1)))
  have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls (evalSkolemFormula φ (fun i ↦ (elts i).1)) :=
    peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      rw [realize_alls_iff]; intro zs; rw [realize_evalSkolemFormula]; exact h N zs
  exact (holdsInTStar_iff_of_substNumVec hb).mpr
    (P.memLindenbaum_of_provFormula hCon
      (P.realize_provFormula_of_models_substNumVec hPA _ _ hmod hb))

private lemma henkinRel_equivalence (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence) :
    Equivalence (henkinRel P (M := M)) := by
  refine ⟨fun e ↦ ?_, fun {e₁ e₂} h ↦ ?_, fun {e₁ e₂ e₃} h12 h23 ↦ ?_⟩
  · exact holdsInTStar_relabel_general hPA hCon (&0 =' &0) (&0 =' &1) ![e] ![e, e]
      ![e.2] ![0] ![0, 0] (fun i ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun N _ _ _ _ _ _ ↦ by simp)
      (holdsInTStar_of_peanoModels hPA hCon (&0 =' &0) ![e] fun N _ _ _ _ _ ↦ by simp)
  · exact holdsInTStar_relabel_general hPA hCon (&0 =' &1) (&0 =' &1) ![e₁, e₂] ![e₂, e₁]
      ![e₁.2, e₂.2] ![0, 1] ![1, 0]
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun N _ _ _ _ _ h1 ↦ by
        simp only [BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var,
          Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
        exact h1.symm) h
  · exact holdsInTStar_relabel2 hPA hCon (&0 =' &1) (&0 =' &1) (&0 =' &1)
      ![e₁, e₂] ![e₂, e₃] ![e₁, e₃] ![e₁.2, e₂.2, e₃.2] ![0, 1] ![1, 2] ![0, 2]
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun i ↦ by fin_cases i <;> rfl)
      (fun N _ _ _ _ _ h1 h2 ↦ by
        simp only [BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var,
          Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 ⊢
        exact h1.trans h2) h12 h23

private lemma holdsInTStar_congr_step (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k)
    (elts : Fin k → PreElem M) (j : Fin k) (e' : PreElem M) (heq : henkinRel P (elts j) e') :
    holdsInTStar P φ elts → holdsInTStar P φ (Function.update elts j e') := by
  let ms : Fin (k + 1) → M := Fin.snoc (fun i ↦ (elts i).2) e'.2
  refine holdsInTStar_relabel2 hPA hCon (&0 =' &1) φ φ
    ![elts j, e'] elts (Function.update elts j e') ms
    ![j.castSucc, Fin.last k] Fin.castSucc (Function.update Fin.castSucc j (Fin.last k))
    (fun i ↦ by fin_cases i <;> simp [ms]) (fun i ↦ by simp [ms])
    (fun i ↦ by by_cases hij : i = j <;> simp [ms, hij])
    (fun N _ _ _ _ zs h1 h2 ↦ ?_) heq
  simp only [BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  convert h2 using 1; ext i; by_cases hij : i = j <;> simp [hij, h1]

private lemma holdsInTStar_congr (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) {elts₁ elts₂ : Fin k → PreElem M}
    (heq : ∀ i, henkinRel P (elts₁ i) (elts₂ i)) :
    holdsInTStar P φ elts₁ ↔ holdsInTStar P φ elts₂ := by
  have hdir : ∀ (e₁ e₂ : Fin k → PreElem M), (∀ i, henkinRel P (e₁ i) (e₂ i)) →
      holdsInTStar P φ e₁ → holdsInTStar P φ e₂ := fun e₁ e₂ hrel h1 ↦ by
    have haux : ∀ (r : ℕ) (_ : r ≤ k),
        holdsInTStar P φ (fun i : Fin k ↦ if i.1 < r then e₂ i else e₁ i) := by
      intro r; induction r with
      | zero => intro _; simpa using h1
      | succ r ih =>
        intro hr
        let cur : Fin k → PreElem M := fun i ↦ if i.1 < r then e₂ i else e₁ i
        have hstep := holdsInTStar_congr_step hPA hCon φ cur ⟨r, hr⟩ (e₂ ⟨r, hr⟩)
          (by simpa [cur] using hrel ⟨r, hr⟩) (ih (Nat.le_of_succ_le hr))
        have heq_fn : (fun i : Fin k ↦ if i.1 < r + 1 then e₂ i else e₁ i) =
            Function.update cur ⟨r, hr⟩ (e₂ ⟨r, hr⟩) := by
          ext i <;> (by_cases hi : i = ⟨r, hr⟩; · subst hi; simp [cur]
                     · have hlt : i.1 < r + 1 ↔ i.1 < r := by
                         have : i.1 ≠ r := fun h ↦ hi (Fin.ext h); omega
                       simp [cur, hi, hlt])
        rwa [heq_fn]
    simpa using haux k le_rfl
  exact ⟨hdir elts₁ elts₂ heq,
    hdir elts₂ elts₁ fun i ↦ (henkinRel_equivalence hPA hCon).symm (heq i)⟩

private noncomputable def preBinOp (f : Language.arithmetic.Functions 2)
    (e₁ e₂ : PreElem M) : PreElem M :=
  (skolemBin f e₁.1 e₂.1,
    Classical.choose (existsUnique_pairFormula_of_models_peanoTheory e₁.2 e₂.2).exists)

private lemma holdsInTStar_preBinOp (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    (f : Language.arithmetic.Functions 2) (e₁ e₂ : PreElem M) :
    holdsInTStar P (Term.func f ![&0, &1] =' &2) ![e₁, e₂, preBinOp f e₁ e₂] := by
  let e₃ := preBinOp f e₁ e₂
  let ms : Fin 3 → M := ![e₁.2, e₂.2, e₃.2]
  obtain ⟨b_pf, hb_pf, _⟩ := existsUnique_substNumVec ms (encodeBoundedFormula pairFormula)
  have hm_pf := P.memLindenbaum_of_provFormula hCon
    (P.realize_provFormula_pairFormula hPA
      (Classical.choose_spec (existsUnique_pairFormula_of_models_peanoTheory e₁.2 e₂.2).exists)
      hb_pf)
  obtain ⟨b_eq, hb_eq, _⟩ := existsUnique_substNumVec ms
    (encodeBoundedFormula (evalSkolemFormula (Term.func f ![&0, &1] =' &2) ![e₁.1, e₂.1, e₃.1]))
  have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls
      (pairFormula ⟹ evalSkolemFormula (Term.func f ![&0, &1] =' &2) ![e₁.1, e₂.1, e₃.1]) :=
    peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      rw [realize_alls_iff]; intro zs
      simp only [BoundedFormula.realize_imp, realize_evalSkolemFormula,
        BoundedFormula.realize_bdEqual, Term.realize_func]
      intro hpf
      have hpf' : pairFormula.Realize Empty.elim ![zs 0, zs 1, zs 2] := by
        convert hpf using 1; ext i; fin_cases i <;> rfl
      change Structure.funMap f
          (fun i ↦ Term.realize (Sum.elim Empty.elim
            (fun j ↦ skolemEval N (![e₁.1, e₂.1, e₃.1] j) (zs j))) (![&0, &1] i)) =
        skolemEval N (skolemBin f e₁.1 e₂.1) (zs 2)
      rw [skolemEval_skolemBin f e₁.1 e₂.1 hpf']
      exact congrArg (Structure.funMap f) (by ext i; fin_cases i <;> rfl)
  exact (holdsInTStar_iff_of_substNumVec hb_eq).mpr
    (P.memLindenbaum_substNumVec_imp_of_peanoModels hPA hCon hmod ms hb_pf hb_eq hm_pf)

private def henkinSetoid (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence) :
    Setoid (PreElem M) :=
  ⟨henkinRel P, henkinRel_equivalence hPA hCon⟩

private lemma henkin_rel_eq_iff (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    (e₁ e₂ : PreElem M) :
    @Quotient.mk' (PreElem M) (henkinSetoid hPA hCon) e₁ =
      @Quotient.mk' (PreElem M) (henkinSetoid hPA hCon) e₂ ↔
    holdsInTStar P (&0 =' &1) ![e₁, e₂] :=
  @Quotient.eq' (PreElem M) (henkinSetoid hPA hCon) e₁ e₂

private noncomputable def henkinFunBin (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    (fn : Language.arithmetic.Functions 2) :
    Quotient (henkinSetoid hPA hCon) → Quotient (henkinSetoid hPA hCon) →
      Quotient (henkinSetoid hPA hCon) :=
  @Quotient.lift₂ _ _ _ (henkinSetoid hPA hCon) (henkinSetoid hPA hCon)
    (fun e₁ e₂ ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (preBinOp fn e₁ e₂))
    (fun a₁ a₂ b₁ b₂ h1 h2 ↦ @Quotient.sound _ (henkinSetoid hPA hCon) _ _ <| by
      have ha := holdsInTStar_preBinOp hPA hCon fn a₁ a₂
      have hb' : holdsInTStar P (Term.func fn ![&0, &1] =' &2) ![a₁, a₂, preBinOp fn b₁ b₂] :=
        (holdsInTStar_congr hPA hCon (Term.func fn ![&0, &1] =' &2)
          (elts₁ := ![a₁, a₂, preBinOp fn b₁ b₂]) (elts₂ := ![b₁, b₂, preBinOp fn b₁ b₂])
          fun i ↦ by
            fin_cases i
            · exact h1
            · exact h2
            · exact (henkinRel_equivalence hPA hCon).refl _).mpr
          (holdsInTStar_preBinOp hPA hCon fn b₁ b₂)
      exact holdsInTStar_relabel2 hPA hCon
        (Term.func fn ![&0, &1] =' &2) (Term.func fn ![&0, &1] =' &2) (&0 =' &1)
        ![a₁, a₂, preBinOp fn a₁ a₂] ![a₁, a₂, preBinOp fn b₁ b₂]
        ![preBinOp fn a₁ a₂, preBinOp fn b₁ b₂]
        ![a₁.2, a₂.2, (preBinOp fn a₁ a₂).2, (preBinOp fn b₁ b₂).2] ![0, 1, 2] ![0, 1, 3] ![2, 3]
        (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
        (fun i ↦ by fin_cases i <;> rfl)
        (fun N _ _ _ _ zs h₁ h₂ ↦ by
          simp only [BoundedFormula.realize_bdEqual, Term.realize_func, Function.comp_apply,
            Term.realize_var, Sum.elim_inr] at h₁ h₂ ⊢
          have hceq : Structure.funMap fn (fun i : Fin 2 ↦
                @Term.realize Language.arithmetic N _ (Empty ⊕ Fin 3) (Sum.elim Empty.elim
                  (fun j ↦ skolemEval N (![a₁, a₂, preBinOp fn a₁ a₂] j).1 (zs (![0, 1, 2] j))))
                  (![&0, &1] i)) =
              Structure.funMap fn (fun i : Fin 2 ↦
                @Term.realize Language.arithmetic N _ (Empty ⊕ Fin 3) (Sum.elim Empty.elim
                  (fun j ↦ skolemEval N (![a₁, a₂, preBinOp fn b₁ b₂] j).1 (zs (![0, 1, 3] j))))
                  (![&0, &1] i)) :=
            congrArg (Structure.funMap fn) (by ext i; fin_cases i <;> rfl)
          exact (h₁.symm.trans hceq).trans h₂) ha hb')

private lemma henkinLe_congr (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    (a₁ a₂ b₁ b₂ : PreElem M) (h1 : (henkinSetoid hPA hCon).r a₁ b₁)
    (h2 : (henkinSetoid hPA hCon).r a₂ b₂) :
    holdsInTStar P ((&0).le (&1)) ![a₁, a₂] = holdsInTStar P ((&0).le (&1)) ![b₁, b₂] :=
  propext <| holdsInTStar_congr hPA hCon ((&0).le (&1)) (elts₁ := ![a₁, a₂]) (elts₂ := ![b₁, b₂])
    fun i ↦ by fin_cases i <;> assumption

private def henkinLe (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence) :
    Quotient (henkinSetoid hPA hCon) → Quotient (henkinSetoid hPA hCon) → Prop :=
  @Quotient.lift₂ _ _ _ (henkinSetoid hPA hCon) (henkinSetoid hPA hCon)
    (fun e₁ e₂ ↦ holdsInTStar P ((&0).le (&1)) ![e₁, e₂]) (henkinLe_congr hPA hCon)

@[instance_reducible]
private noncomputable def henkinStructure (hPA : peanoTheory ⊆ P.theory)
    (hCon : M ⊨ P.conSentence) :
    Language.arithmetic.Structure (Quotient (henkinSetoid hPA hCon)) where
  funMap {n} f v :=
    match n, f with
    | 0, Sum.inl .zero => @Quotient.mk' _ (henkinSetoid hPA hCon) (skolemId, 0)
    | 0, Sum.inl .one => @Quotient.mk' _ (henkinSetoid hPA hCon) (skolemId, 1)
    | 2, Sum.inl .add => henkinFunBin hPA hCon addFunc (v 0) (v 1)
    | 2, Sum.inl .mul => henkinFunBin hPA hCon mulFunc (v 0) (v 1)
    | _, Sum.inr f => Empty.elim f
  RelMap {n} R v :=
    match n, R with
    | _, Sum.inl R => Empty.elim R
    | 2, Sum.inr .le => henkinLe hPA hCon (v 0) (v 1)

private lemma holdsInTStar_term_pair (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k))
    (elts : Fin k → PreElem M) (e₁ e₂ : PreElem M)
    (ht₁ : holdsInTStar P (t₁.relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
      (Fin.snoc elts e₁))
    (ht₂ : holdsInTStar P (t₂.relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
      (Fin.snoc elts e₂)) :
    holdsInTStar P
      (t₁.relabel (Sum.map id (Fin.castSucc ∘ Fin.castSucc)) =' &(Fin.last k).castSucc ⊓
       t₂.relabel (Sum.map id (Fin.castSucc ∘ Fin.castSucc)) =' &(Fin.last (k + 1)))
      (Fin.snoc (Fin.snoc elts e₁) e₂) := by
  refine holdsInTStar_relabel2 hPA hCon
    (t₁.relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
    (t₂.relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
    (t₁.relabel (Sum.map id (Fin.castSucc ∘ Fin.castSucc)) =' &(Fin.last k).castSucc ⊓
     t₂.relabel (Sum.map id (Fin.castSucc ∘ Fin.castSucc)) =' &(Fin.last (k + 1)))
    (Fin.snoc elts e₁) (Fin.snoc elts e₂) (Fin.snoc (Fin.snoc elts e₁) e₂)
    (Fin.snoc (Fin.snoc (fun i ↦ (elts i).2) e₁.2) e₂.2)
    (Fin.snoc (fun i ↦ i.castSucc.castSucc) (Fin.last k).castSucc)
    (Fin.snoc (fun i ↦ i.castSucc.castSucc) (Fin.last (k + 1))) id
    (fun i ↦ by refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp)
    (fun i ↦ by refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp)
    (fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i; · simp
                · refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp)
    (fun N _ _ _ _ zs h₁ h₂ ↦ ?_) ht₁ ht₂
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Term.realize_relabel,
    Function.comp_apply, Sum.elim_comp_map, Term.realize_var, Sum.elim_inr, Fin.snoc_last, id_eq]
    at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [← h₁]
    exact term_realize_congr (fun | .inl x => x.elim | .inr _ => by simp) t₁
  · rw [← h₂]
    exact term_realize_congr (fun | .inl x => x.elim | .inr _ => by simp) t₂

private lemma henkin_term_realize_const (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k : ℕ} (elts : Fin k → PreElem M) (fn : Language.arithmetic.Functions 0) (c sc : M)
    (t0 : Language.arithmetic.Term (Empty ⊕ Fin (k + 1)))
    (hs : numeralCodeFormula.Realize Empty.elim ![c, sc])
    (ht0_code : ∀ ms : Fin (k + 1) → M, TermSubstNumVec ms (encodeTerm t0 : M) sc)
    (ht0_real : ∀ (N : Type) [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N]
      [N ⊨ peanoTheory] (zs : Fin (k + 1) → N) (v0 : Fin 0 → N),
      zs (Fin.last k) = t0.realize (Sum.elim Empty.elim zs) →
      Structure.funMap fn v0 = zs (Fin.last k))
    (ts : Fin 0 → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    holdsInTStar P ((Term.func fn ts).relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
      (Fin.snoc elts (skolemId, c)) := by
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sc sc
  obtain ⟨ec, hec, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p
  let elts_c : Fin (k + 1) → PreElem M := Fin.snoc elts (skolemId, c)
  let ms : Fin (k + 1) → M := Fin.snoc (fun i ↦ (elts i).2) c
  have hprov : P.provFormula.Realize Empty.elim ![ec] :=
    P.realize_provFormula_of_models_substNumVec hPA
      ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0) ![c]
      (peanoTheory_models_of_compat fun N _ _ _ _ ↦ by rw [realize_alls_iff]; simp)
      (substNumVec_equal_std (termSubstNumVec_var ![c] 0 hs) (termSubstNumVec_var ![c] 0 hs) hp hec)
  have hsub : SubstNumVec ms (encodeBoundedFormula (&(Fin.last k) =' t0) : M) ec :=
    substNumVec_equal_std (termSubstNumVec_var ms (Fin.last k) (by simpa [ms] using hs))
      (ht0_code ms) hp hec
  obtain ⟨b_eq, hb_eq, _⟩ := existsUnique_substNumVec ms
    (encodeBoundedFormula (evalSkolemFormula
      ((Term.func fn ts).relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
      (fun i ↦ (elts_c i).1)))
  have hms_eq : (fun i ↦ (elts_c i).2) = ms := by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [elts_c, ms]
  have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls
      ((&(Fin.last k) =' t0) ⟹
        evalSkolemFormula ((Term.func fn ts).relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
          (fun i ↦ (elts_c i).1)) :=
    peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      rw [realize_alls_iff]; intro zs
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
        realize_evalSkolemFormula, Term.relabel, Term.realize_func,
        Function.comp_apply, Term.realize_var, Sum.elim_inr]
      intro hlast
      have hfin : (elts_c (Fin.last k)).1 = skolemId := by simp [elts_c]
      rw [hfin, skolemEval_skolemId]; exact ht0_real N zs _ hlast
  exact (holdsInTStar_iff_of_substNumVec (hms_eq.symm ▸ hb_eq)).mpr
    (P.memLindenbaum_substNumVec_imp_of_peanoModels hPA hCon hmod ms hsub hb_eq
      (P.memLindenbaum_of_provFormula hCon hprov))

private lemma henkin_term_realize_bin (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k : ℕ} (fn : Language.arithmetic.Functions 2)
    (ts : Fin 2 → Language.arithmetic.Term (Empty ⊕ Fin k)) (elts : Fin k → PreElem M)
    (e₀ e₁ : PreElem M)
    (ht₀ : holdsInTStar P ((ts 0).relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
      (Fin.snoc elts e₀))
    (ht₁ : holdsInTStar P ((ts 1).relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
      (Fin.snoc elts e₁)) :
    holdsInTStar P ((Term.func fn ts).relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
      (Fin.snoc elts (preBinOp fn e₀ e₁)) := by
  let e := preBinOp fn e₀ e₁
  let ms : Fin (k + 3) → M := Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ (elts i).2) e₀.2) e₁.2) e.2
  refine holdsInTStar_relabel2 hPA hCon
    ((ts 0).relabel (Sum.map id (Fin.castSucc ∘ Fin.castSucc)) =' &(Fin.last k).castSucc ⊓
     (ts 1).relabel (Sum.map id (Fin.castSucc ∘ Fin.castSucc)) =' &(Fin.last (k + 1)))
    (Term.func fn ![&0, &1] =' &2)
    ((Term.func fn ts).relabel (Sum.map id Fin.castSucc) =' &(Fin.last k))
    (Fin.snoc (Fin.snoc elts e₀) e₁) ![e₀, e₁, e] (Fin.snoc elts e) ms
    Fin.castSucc ![(Fin.last k).castSucc.castSucc, (Fin.last (k + 1)).castSucc, Fin.last (k + 2)]
    (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc) (Fin.last (k + 2)))
    (fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i; · simp [ms]
                · refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [ms])
    (fun i ↦ by fin_cases i <;> simp [ms])
    (fun i ↦ by refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [ms])
    (fun N _ _ _ _ zs ha hb ↦ ?_)
    (holdsInTStar_term_pair hPA hCon (ts 0) (ts 1) elts e₀ e₁ ht₀ ht₁)
    (holdsInTStar_preBinOp hPA hCon fn e₀ e₁)
  rw [BoundedFormula.realize_inf] at ha; obtain ⟨ha0, ha1⟩ := ha
  simp only [BoundedFormula.realize_bdEqual, Term.relabel, Term.realize_func, Term.realize_relabel,
    Function.comp_apply, Sum.elim_comp_map, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at ha0 ha1 hb ⊢
  rw [← hb]; refine congrArg (Structure.funMap fn) ?_; ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Term.realize_var, Sum.elim_inr]
    rw [← ha0]
    exact term_realize_congr (fun | .inl x => x.elim | .inr _ => by simp) (ts 0)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Term.realize_var, Sum.elim_inr]
    rw [← ha1]
    exact term_realize_congr (fun | .inl x => x.elim | .inr _ => by simp) (ts 1)

private lemma realize_numeralCodeFormula_one_M :
    numeralCodeFormula.Realize Empty.elim ![(1 : M), (encodeNumeral 1 : M)] := by
  have h := (realize_numeralCodeFormula_natCast_iff (M := M) (n := 1)
    (s := (encodeNumeral 1 : M))).mpr rfl
  rwa [Nat.cast_one] at h

private lemma termSubstNumVec_numeral_one {k : ℕ} (xs : Fin k → M) :
    TermSubstNumVec xs (encodeTerm ((0 : Language.arithmetic.Term (Empty ⊕ Fin k)) + 1) : M)
      (encodeNumeral 1 : M) := by
  have hc : encodeNumeral 1 = Nat.pair 3 (Nat.pair (Nat.pair 1 0) (Nat.pair 2 0)) := by
    rw [encodeNumeral_succ, encodeNumeral_zero]
  rw [hc]
  exact termSubstNumVec_bin_std_add (termSubstNumVec_zero_code xs) (termSubstNumVec_one_code xs)
    (pairFormula_natCast_M (Nat.pair 1 0) (Nat.pair 2 0))
    (pairFormula_tag3_natCast_M (Nat.pair (Nat.pair 1 0) (Nat.pair 2 0)))

private lemma henkin_term_realize (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) (elts : Fin k → PreElem M) :
    let _ := henkinStructure hPA hCon
    ∃ e : PreElem M,
      t.realize (Sum.elim Empty.elim (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts i))) =
        @Quotient.mk' _ (henkinSetoid hPA hCon) e ∧
      holdsInTStar P (t.relabel (Sum.map id Fin.castSucc) =' &(Fin.last k)) (Fin.snoc elts e) := by
  let _ := henkinStructure hPA hCon
  induction t with
  | var v =>
    rcases v with e | i; · exact e.elim
    refine ⟨elts i, rfl, holdsInTStar_relabel_general hPA hCon (&0 =' &0)
      ((&i : Language.arithmetic.Term (Empty ⊕ Fin k)).relabel (Sum.map id Fin.castSucc) ='
        &(Fin.last k))
      ![elts i] (Fin.snoc elts (elts i)) (fun j ↦ (elts j).2) ![i] (Fin.snoc id i)
      (fun j ↦ by fin_cases j; rfl) (fun j ↦ by refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp)
      (fun N _ _ _ _ _ _ ↦ by simp)
      (holdsInTStar_of_peanoModels hPA hCon (&0 =' &0) ![elts i] fun N _ _ _ _ _ ↦ by simp)⟩
  | @func n f ts ih =>
    rcases f with f | f; swap; · cases f
    cases f with
    | zero =>
      exact ⟨(skolemId, 0), rfl, henkin_term_realize_const hPA hCon elts zeroFunc 0
        (Nat.pair 1 0 : M) 0 realize_numeralCodeFormula_zero termSubstNumVec_zero_code
        (fun N _ _ _ _ _ _ h ↦ by simp only [realize_zero] at h; rw [h, funMap_zero]) ts⟩
    | one =>
      exact ⟨(skolemId, 1), rfl, henkin_term_realize_const hPA hCon elts oneFunc 1
        (encodeNumeral 1 : M) (0 + 1) realize_numeralCodeFormula_one_M termSubstNumVec_numeral_one
        (fun N _ _ _ _ _ _ h ↦ by
          simp only [realize_add, realize_zero, realize_one, zero_add] at h
          rw [h, funMap_one]) ts⟩
    | add =>
      obtain ⟨e₀, he₀, ht₀⟩ := ih 0; obtain ⟨e₁, he₁, ht₁⟩ := ih 1
      refine ⟨preBinOp addFunc e₀ e₁, ?_,
        henkin_term_realize_bin hPA hCon addFunc ts elts e₀ e₁ ht₀ ht₁⟩
      change Structure.funMap addFunc (fun i ↦ (ts i).realize (Sum.elim Empty.elim
          (fun j ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts j)))) =
        @Quotient.mk' _ (henkinSetoid hPA hCon) (preBinOp addFunc e₀ e₁)
      have harg : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim Empty.elim
          (fun j ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts j)))) =
          ![@Quotient.mk' _ (henkinSetoid hPA hCon) e₀,
            @Quotient.mk' _ (henkinSetoid hPA hCon) e₁] := by ext i; fin_cases i <;> assumption
      rw [harg]; rfl
    | mul =>
      obtain ⟨e₀, he₀, ht₀⟩ := ih 0; obtain ⟨e₁, he₁, ht₁⟩ := ih 1
      refine ⟨preBinOp mulFunc e₀ e₁, ?_,
        henkin_term_realize_bin hPA hCon mulFunc ts elts e₀ e₁ ht₀ ht₁⟩
      change Structure.funMap mulFunc (fun i ↦ (ts i).realize (Sum.elim Empty.elim
          (fun j ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts j)))) =
        @Quotient.mk' _ (henkinSetoid hPA hCon) (preBinOp mulFunc e₀ e₁)
      have harg : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim Empty.elim
          (fun j ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts j)))) =
          ![@Quotient.mk' _ (henkinSetoid hPA hCon) e₀,
            @Quotient.mk' _ (henkinSetoid hPA hCon) e₁] := by ext i; fin_cases i <;> assumption
      rw [harg]; rfl

private lemma holdsInTStar_binary_atomic_iff (hPA : peanoTheory ⊆ P.theory)
    (hCon : M ⊨ P.conSentence) {n : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n))
    (φ₂ : Language.arithmetic.BoundedFormula Empty 2)
    (φₙ : Language.arithmetic.BoundedFormula Empty n)
    (elts : Fin n → PreElem M) (e₁ e₂ : PreElem M)
    (ht₁ : holdsInTStar P (t₁.relabel (Sum.map id Fin.castSucc) =' &(Fin.last n))
      (Fin.snoc elts e₁))
    (ht₂ : holdsInTStar P (t₂.relabel (Sum.map id Fin.castSucc) =' &(Fin.last n))
      (Fin.snoc elts e₂))
    (hsem : ∀ (N : Type) [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N]
      [N ⊨ peanoTheory] (vs : Fin n → N) (y₁ y₂ : N),
      t₁.realize (Sum.elim Empty.elim vs) = y₁ → t₂.realize (Sum.elim Empty.elim vs) = y₂ →
      (φ₂.Realize Empty.elim ![y₁, y₂] ↔ φₙ.Realize Empty.elim vs)) :
    holdsInTStar P φ₂ ![e₁, e₂] ↔ holdsInTStar P φₙ elts := by
  let ms : Fin (n + 2) → M := Fin.snoc (Fin.snoc (fun i ↦ (elts i).2) e₁.2) e₂.2
  let elts12 : Fin (n + 2) → PreElem M := Fin.snoc (Fin.snoc elts e₁) e₂
  have h12 := holdsInTStar_term_pair hPA hCon t₁ t₂ elts e₁ e₂ ht₁ ht₂
  have hsem' : ∀ (N : Type) [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N]
      [N ⊨ peanoTheory] (zs : Fin (n + 2) → N),
      (t₁.relabel (Sum.map id (Fin.castSucc ∘ Fin.castSucc)) =' &(Fin.last n).castSucc ⊓
       t₂.relabel (Sum.map id (Fin.castSucc ∘ Fin.castSucc)) =' &(Fin.last (n + 1))).Realize
        Empty.elim (fun i ↦ skolemEval N (elts12 i).1 (zs i)) →
      (φ₂.Realize Empty.elim
        (fun i ↦ skolemEval N (![e₁, e₂] i).1 (zs (![(Fin.last n).castSucc, Fin.last (n + 1)] i))) ↔
       φₙ.Realize Empty.elim (fun i ↦ skolemEval N (elts i).1 (zs i.castSucc.castSucc))) := by
    intro N _ _ _ _ zs ha
    rw [BoundedFormula.realize_inf] at ha; obtain ⟨ha1, ha2⟩ := ha
    simp only [BoundedFormula.realize_bdEqual, Term.realize_relabel, Function.comp_apply,
      Sum.elim_comp_map, Term.realize_var, Sum.elim_inr, elts12,
      Fin.snoc_castSucc, Fin.snoc_last] at ha1 ha2
    have ht1' : t₁.realize (Sum.elim Empty.elim fun i ↦ skolemEval N (elts i).1
        (zs i.castSucc.castSucc)) = skolemEval N e₁.1 (zs (Fin.last n).castSucc) := by
      rw [← ha1]
      exact term_realize_congr (fun | .inl x => x.elim | .inr _ => by simp) t₁
    have ht2' : t₂.realize (Sum.elim Empty.elim fun i ↦ skolemEval N (elts i).1
        (zs i.castSucc.castSucc)) = skolemEval N e₂.1 (zs (Fin.last (n + 1))) := by
      rw [← ha2]
      exact term_realize_congr (fun | .inl x => x.elim | .inr _ => by simp) t₂
    have hpair : (fun i : Fin 2 ↦ skolemEval N (![e₁, e₂] i).1
        (zs (![(Fin.last n).castSucc, Fin.last (n + 1)] i))) =
        ![skolemEval N e₁.1 (zs (Fin.last n).castSucc),
          skolemEval N e₂.1 (zs (Fin.last (n + 1)))] := by ext i; fin_cases i <;> rfl
    rw [hpair]; exact hsem N _ _ _ ht1' ht2'
  exact ⟨holdsInTStar_relabel2 hPA hCon _ φ₂ φₙ elts12 ![e₁, e₂] elts ms
      id ![(Fin.last n).castSucc, Fin.last (n + 1)] (fun i ↦ i.castSucc.castSucc)
      (fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i; · simp [ms, elts12]
                  · refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [ms, elts12])
      (fun i ↦ by fin_cases i <;> simp [ms]) (fun i ↦ by simp [ms])
      (fun N _ _ _ _ zs ha hb ↦ (hsem' N zs ha).mp hb) h12,
    holdsInTStar_relabel2 hPA hCon _ φₙ φ₂ elts12 elts ![e₁, e₂] ms
      id (fun i ↦ i.castSucc.castSucc) ![(Fin.last n).castSucc, Fin.last (n + 1)]
      (fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i; · simp [ms, elts12]
                  · refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [ms, elts12])
      (fun i ↦ by simp [ms]) (fun i ↦ by fin_cases i <;> simp [ms])
      (fun N _ _ _ _ zs ha hb ↦ (hsem' N zs ha).mpr hb) h12⟩

private lemma holdsInTStar_all_of_forall (hPA : peanoTheory ⊆ P.theory)
    (hCon : M ⊨ P.conSentence) {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (n + 1))
    (elts : Fin n → PreElem M) (hall : ∀ e : PreElem M, holdsInTStar P φ (Fin.snoc elts e)) :
    holdsInTStar P (∀' φ) elts := by
  by_contra hnot_all
  let ms : Fin n → M := fun i ↦ (elts i).2
  let δs : Fin n → SkolemFn := fun i ↦ (elts i).1
  obtain ⟨p, hp, _⟩ := existsUnique_pairVecFormula_pack ms
  let e_wit : PreElem M := (skolemWitness φ δs, p)
  let elts1 : Fin (n + 1) → PreElem M := Fin.snoc elts e_wit
  let ms1 : Fin (n + 1) → M := Fin.snoc ms p
  obtain ⟨b_pv, hb_pv, _⟩ := existsUnique_substNumVec ms1 (encodeBoundedFormula (pairVecFormula n))
  have hm_pv :=
    P.memLindenbaum_of_provFormula hCon (P.realize_provFormula_pairVecFormula hPA ms hp hb_pv)
  obtain ⟨b_wit, hb_wit, hm_wit⟩ := (holdsInTStar_def P φ elts1).mp (hall e_wit)
  have hms1_eq : (fun i ↦ (elts1 i).2) = ms1 := by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [elts1, ms1, ms, e_wit]
  rw [hms1_eq] at hb_wit
  obtain ⟨b_all, hb_all, _⟩ :=
    existsUnique_substNumVec ms (encodeBoundedFormula (evalSkolemFormula (∀' φ) δs))
  have hb_all1 := substNumVec_relabel ms ms1 Fin.castSucc (fun i ↦ by simp [ms1]) _ hb_all
  have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls
      (pairVecFormula n ⟹ evalSkolemFormula φ (fun i ↦ (elts1 i).1) ⟹
        (evalSkolemFormula (∀' φ) δs).substBound (fun i : Fin n ↦ &i.castSucc)) :=
    peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      rw [realize_alls_iff]; intro zs
      simp only [BoundedFormula.realize_imp, realize_evalSkolemFormula, realize_substBound,
        BoundedFormula.realize_all, Function.comp_apply, Term.realize_var, Sum.elim_inr]
      intro hpv hφ_wit u
      by_contra hnot_u
      have hbad_u : (unpackFormula (evalSkolemFormula (∼φ) (Fin.snoc δs skolemId))).Realize
          Empty.elim ![zs (Fin.last n), u] := by
        rw [realize_unpackFormula]
        refine ⟨Fin.init zs, by convert hpv using 1; exact Fin.snoc_init_self zs, ?_⟩
        rw [realize_evalSkolemFormula, BoundedFormula.realize_not]
        intro hφ_u; apply hnot_u; convert hφ_u using 1
        ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Fin.init]
      have hspec := skolemEval_spec N (skolemWitness φ δs) (zs (Fin.last n))
      simp only [skolemWitness, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
        BoundedFormula.realize_all, BoundedFormula.realize_not, realize_substBound] at hspec
      have hbad_w : (unpackFormula (evalSkolemFormula (∼φ) (Fin.snoc δs skolemId))).Realize
          Empty.elim ![zs (Fin.last n), skolemEval N (skolemWitness φ δs) (zs (Fin.last n))] := by
        rcases hspec with ⟨hb1, _⟩ | ⟨hall_nb, _⟩
        · exact hb1
        · exfalso; refine hall_nb u ?_; convert hbad_u using 1; ext i; fin_cases i <;> simp
      obtain ⟨zs', hpv', hnot_w⟩ := (realize_unpackFormula _ _ _).mp hbad_w
      have hpv_init : (pairVecFormula n).Realize Empty.elim
          (Fin.snoc (Fin.init zs) (zs (Fin.last n))) := by
        convert hpv using 1; exact Fin.snoc_init_self zs
      have hzs_eq := existsUnique_pairVecFormula_unpack n (zs (Fin.last n)) ⟨zs', hpv'⟩ zs'
        (Fin.init zs) hpv' hpv_init
      subst hzs_eq
      rw [realize_evalSkolemFormula, BoundedFormula.realize_not] at hnot_w
      apply hnot_w; convert hφ_wit using 1
      ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Fin.init, elts1, e_wit, δs]
  exact hnot_all ((holdsInTStar_iff_of_substNumVec hb_all).mpr
    (P.memLindenbaum_substNumVec_imp2_of_peanoModels hPA hCon hmod ms1 hb_pv hb_wit hb_all1
      hm_pv hm_wit))

private lemma henkinModel_realize_iff (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence) :
    let _ := henkinStructure hPA hCon
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) (elts : Fin k → PreElem M),
      φ.Realize Empty.elim (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts i)) ↔
        holdsInTStar P φ elts := by
  intro _ k φ
  let _ := henkinStructure hPA hCon
  induction φ with
  | falsum => intro elts; exact (holdsInTStar_bot_iff hPA hCon elts).symm
  | @equal n t₁ t₂ =>
    intro elts
    obtain ⟨e₁, he₁, ht₁⟩ := henkin_term_realize hPA hCon t₁ elts
    obtain ⟨e₂, he₂, ht₂⟩ := henkin_term_realize hPA hCon t₂ elts
    change (t₁ =' t₂).Realize Empty.elim
      (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts i)) ↔ _
    rw [BoundedFormula.realize_bdEqual, he₁, he₂, henkin_rel_eq_iff]
    exact holdsInTStar_binary_atomic_iff hPA hCon t₁ t₂ (&0 =' &1) (t₁ =' t₂) elts e₁ e₂ ht₁ ht₂
      fun N _ _ _ _ _ y₁ y₂ hy₁ hy₂ ↦ by
        rw [BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual, hy₁, hy₂]
        simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  | @rel n m R ts =>
    rcases R with R | R; · cases R
    cases R with
    | le =>
      intro elts
      obtain ⟨e₁, he₁, ht₁⟩ := henkin_term_realize hPA hCon (ts 0) elts
      obtain ⟨e₂, he₂, ht₂⟩ := henkin_term_realize hPA hCon (ts 1) elts
      change (Relations.boundedFormula leSymb ts).Realize Empty.elim
        (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts i)) ↔ _
      rw [BoundedFormula.realize_rel]
      have harg : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim Empty.elim
          (fun j ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts j)))) =
          ![@Quotient.mk' _ (henkinSetoid hPA hCon) e₁,
            @Quotient.mk' _ (henkinSetoid hPA hCon) e₂] := by ext i; fin_cases i <;> assumption
      rw [harg]
      exact holdsInTStar_binary_atomic_iff hPA hCon (ts 0) (ts 1) ((&0).le (&1))
        (Relations.boundedFormula leSymb ts) elts e₁ e₂ ht₁ ht₂
        fun N _ _ _ _ _ y₁ y₂ hy₁ hy₂ ↦ by
          rw [Term.realize_le, BoundedFormula.realize_rel, relMap_leSymb, hy₁, hy₂]
          simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro elts
    change (φ₁ ⟹ φ₂).Realize Empty.elim
      (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts i)) ↔ _
    rw [BoundedFormula.realize_imp, ih₁ elts, ih₂ elts, holdsInTStar_imp_iff hPA hCon]
  | @all n φ ih =>
    intro elts
    change (∀' φ).Realize Empty.elim
      (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts i)) ↔ _
    rw [BoundedFormula.realize_all]
    constructor
    · intro hall
      refine holdsInTStar_all_of_forall hPA hCon φ elts fun e ↦ ?_
      let elts1 : Fin (n + 1) → PreElem M := Fin.snoc elts e
      have hq := hall (@Quotient.mk' _ (henkinSetoid hPA hCon) e)
      have hsnoc : Fin.snoc (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts i))
          (@Quotient.mk' _ (henkinSetoid hPA hCon) e) =
          (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts1 i)) := by
        ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [elts1]
      rwa [hsnoc, ih elts1] at hq
    · intro hall q
      refine Quotient.inductionOn q fun e ↦ ?_
      let elts1 : Fin (n + 1) → PreElem M := Fin.snoc elts e
      have hsnoc : Fin.snoc (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts i)) ⟦e⟧ =
          (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (elts1 i)) := by
        ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [elts1]; rfl
      rw [hsnoc, ih elts1]
      exact holdsInTStar_relabel_general hPA hCon (∀' φ) φ elts elts1 (fun j ↦ (elts1 j).2)
        Fin.castSucc id (fun i ↦ by simp [elts1]) (fun _ ↦ rfl)
        (fun N _ _ _ _ zs hallN ↦ by
          simp only [BoundedFormula.realize_all] at hallN
          convert hallN (skolemEval N e.1 (zs (Fin.last n))) using 1
          ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [elts1]) hall

private lemma henkinModel_models_theory (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence) :
    let _ := henkinStructure hPA hCon
    Quotient (henkinSetoid hPA hCon) ⊨ P.theory := by
  let _ := henkinStructure hPA hCon
  rw [Theory.model_iff]; intro σ hσ
  have hiff : BoundedFormula.Realize σ Empty.elim
      (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (Fin.elim0 i)) ↔
      holdsInTStar P σ (Fin.elim0 : Fin 0 → PreElem M) :=
    henkinModel_realize_iff hPA hCon σ (Fin.elim0 : Fin 0 → PreElem M)
  have hreal : (Quotient (henkinSetoid hPA hCon) ⊨ σ) ↔
      holdsInTStar P σ (Fin.elim0 : Fin 0 → PreElem M) := by
    change BoundedFormula.Realize σ default default ↔ _
    rw [Subsingleton.elim (default : Empty → Quotient (henkinSetoid hPA hCon)) Empty.elim,
      Subsingleton.elim (default : Fin 0 → Quotient (henkinSetoid hPA hCon))
        (fun i ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (Fin.elim0 i))]
    exact hiff
  rw [hreal]
  have hprov_σ : P.provFormula.Realize Empty.elim ![(encodeSentence σ : M)] :=
    (realize_substNumeral_iff _ _).mp
      ((P.models_provFormula_of_models
        (Theory.models_sentence_iff.mpr fun _ ↦ Theory.realize_sentence_of_mem P.theory hσ)
      ).realize_sentence M)
  have hmod : peanoTheory ⊨ᵇ (σ ⟹ evalSkolemFormula σ Fin.elim0) :=
    peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      rw [Sentence.realize_imp]; intro h
      change BoundedFormula.Realize (evalSkolemFormula σ Fin.elim0) default default
      rw [Subsingleton.elim (default : Empty → N) Empty.elim,
        Subsingleton.elim (default : Fin 0 → N) Fin.elim0, realize_evalSkolemFormula]
      change BoundedFormula.Realize σ default default at h
      rwa [Subsingleton.elim (default : Empty → N) Empty.elim,
        Subsingleton.elim (default : Fin 0 → N) (fun i ↦ skolemEval N (Fin.elim0 i) (Fin.elim0 i))]
        at h
  have himp_code : impCodeFormula.Realize Empty.elim
      ![(encodeSentence σ : M), (encodeBoundedFormula (evalSkolemFormula σ Fin.elim0) : M),
        (encodeSentence (σ ⟹ evalSkolemFormula σ Fin.elim0) : M)] := by
    have h := impCodeFormula_natCast_M (M := M) (encodeBoundedFormula σ)
      (encodeBoundedFormula (evalSkolemFormula σ Fin.elim0))
    rwa [impCode_encodeBoundedFormula] at h
  have hsub0 : SubstNumVec (fun i : Fin 0 ↦ (Fin.elim0 i : PreElem M).2)
      (encodeBoundedFormula (evalSkolemFormula σ (fun i : Fin 0 ↦ (Fin.elim0 i : PreElem M).1)) : M)
      (encodeBoundedFormula (evalSkolemFormula σ Fin.elim0) : M) := by
    rw [substNumVec_zero]; congr 3; exact Subsingleton.elim _ _
  exact (holdsInTStar_iff_of_substNumVec hsub0).mpr (P.memLindenbaum_of_provFormula hCon
    (P.realize_provFormula_mp himp_code (P.realize_provFormula_of_peanoModels hPA hmod) hprov_σ))

/-! ### 3. Canonical Numeral Embedding and End-Extension Property -/

private noncomputable def henkinNumeralEmbedding (hPA : peanoTheory ⊆ P.theory)
    (hCon : M ⊨ P.conSentence) :
    let _ := henkinStructure hPA hCon
    M ↪[Language.arithmetic] Quotient (henkinSetoid hPA hCon) :=
  let _ := henkinStructure hPA hCon
  let ι : M → Quotient (henkinSetoid hPA hCon) :=
    fun a ↦ @Quotient.mk' _ (henkinSetoid hPA hCon) (skolemId, a)
  have hι_le : ∀ a b : M,
      Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![ι a, ι b] ↔ a ≤ b := by
    intro a b
    change holdsInTStar P ((&0).le (&1)) ![(skolemId, a), (skolemId, b)] ↔ a ≤ b
    obtain ⟨b_ev, hb_ev, _⟩ := existsUnique_substNumVec ![a, b]
      (encodeBoundedFormula (evalSkolemFormula ((&0).le (&1)) ![skolemId, skolemId]))
    rw [holdsInTStar_iff_of_substNumVec hb_ev]
    constructor
    · intro hm; by_contra hnle
      obtain ⟨nle_c, hsub_nle, hprov_nle⟩ := P.exists_provFormula_not_le hPA ![a, b] 0 1 hnle
      have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls
          (∼((&0).le (&1)) ⟹ evalSkolemFormula ((&0).le (&1)) ![skolemId, skolemId] ⟹ ⊥) :=
        peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
          rw [realize_alls_iff]; intro zs
          simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not,
            realize_evalSkolemFormula, Term.realize_le, BoundedFormula.realize_bot,
            Function.comp_apply, Term.realize_var, Sum.elim_inr,
            Matrix.cons_val_zero, Matrix.cons_val_one, skolemEval_skolemId]
          exact fun h1 h2 ↦ h1 h2
      exact P.not_memLindenbaum_bot hCon
        (P.memLindenbaum_substNumVec_imp2_of_peanoModels hPA hCon hmod ![a, b] hsub_nle hb_ev
          (by
            have hp0 : (Nat.pair 0 0 : ℕ) = 0 := by decide
            rw [encodeBoundedFormula_bot, hp0, Nat.cast_zero]; exact substNumVec_bot _)
          (P.memLindenbaum_of_provFormula hCon hprov_nle) hm)
    · intro hle
      obtain ⟨le_c, hsub_le, hprov_le⟩ := P.exists_provFormula_le hPA ![a, b] 0 1 hle
      have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls
          ((&0).le (&1) ⟹ evalSkolemFormula ((&0).le (&1)) ![skolemId, skolemId]) :=
        peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
          rw [realize_alls_iff]; intro zs
          simp only [BoundedFormula.realize_imp, realize_evalSkolemFormula, Term.realize_le,
            Function.comp_apply, Term.realize_var, Sum.elim_inr,
            Matrix.cons_val_zero, Matrix.cons_val_one, skolemEval_skolemId]
          exact id
      exact P.memLindenbaum_substNumVec_imp_of_peanoModels hPA hCon hmod ![a, b] hsub_le hb_ev
        (P.memLindenbaum_of_provFormula hCon hprov_le)
  have hι_inj : Function.Injective ι := fun a b hab ↦
    le_antisymm ((hι_le a b).mp (by rw [hab]; exact (hι_le b b).mpr le_rfl))
      ((hι_le b a).mp (by rw [hab]; exact (hι_le b b).mpr le_rfl))
  have hι_bin : ∀ (fn : Language.arithmetic.Functions 2) (a b c : M),
      (∃ eq_c : M, SubstNumVec ![a, b, (preBinOp fn (skolemId, a) (skolemId, b)).2, c]
        (encodeBoundedFormula
          (Term.func fn ![&0, &1] =' (&3 : Language.arithmetic.Term (Empty ⊕ Fin 4))) : M) eq_c ∧
        P.provFormula.Realize Empty.elim ![eq_c]) →
      henkinFunBin hPA hCon fn (ι a) (ι b) = ι c := by
    intro fn a b c ⟨eq_c, hsub_fn, hprov_fn⟩
    change @Quotient.mk' _ (henkinSetoid hPA hCon) (preBinOp fn (skolemId, a) (skolemId, b)) =
      @Quotient.mk' _ (henkinSetoid hPA hCon) (skolemId, c)
    rw [henkin_rel_eq_iff]
    let e₃ := preBinOp fn (skolemId, a) (skolemId, b)
    let ms : Fin 4 → M := ![a, b, e₃.2, c]
    obtain ⟨b_bin, hb_bin, hm_bin⟩ := (holdsInTStar_def P _ ![_, _, _]).mp
      (holdsInTStar_preBinOp hPA hCon fn (skolemId, a) (skolemId, b))
    obtain ⟨b_res, hb_res, _⟩ := existsUnique_substNumVec ![e₃.2, c]
      (encodeBoundedFormula (evalSkolemFormula (&0 =' &1) ![e₃.1, skolemId]))
    have hb_bin' := substNumVec_relabel ![a, b, e₃.2] ms ![0, 1, 2]
      (fun i ↦ by fin_cases i <;> rfl) _ hb_bin
    have hb_res' := substNumVec_relabel ![e₃.2, c] ms ![2, 3]
      (fun i ↦ by fin_cases i <;> rfl) _ hb_res
    have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls
        ((Term.func fn ![&0, &1] =' (&3 : Language.arithmetic.Term (Empty ⊕ Fin 4))) ⟹
          (evalSkolemFormula (Term.func fn ![&0, &1] =' &2)
            (fun i ↦ (![(skolemId, a), (skolemId, b), e₃] i).1)).substBound
            (fun i ↦ &(![0, 1, 2] i)) ⟹
          (evalSkolemFormula (&0 =' &1) ![e₃.1, skolemId]).substBound
            (fun i ↦ &(![2, 3] i))) :=
      peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
        rw [realize_alls_iff]; intro zs
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_substBound,
          realize_evalSkolemFormula, Term.realize_func, Function.comp_apply, Term.realize_var,
          Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.head_cons, skolemEval_skolemId]
        intro hfn hbinN
        rw [← hfn, ← hbinN]
        refine congrArg (Structure.funMap fn) ?_
        ext i; fin_cases i <;> simp
    exact (holdsInTStar_iff_of_substNumVec hb_res).mpr
      (P.memLindenbaum_substNumVec_imp2_of_peanoModels hPA hCon hmod ms hsub_fn
        hb_bin' hb_res' (P.memLindenbaum_of_provFormula hCon hprov_fn) hm_bin)
  { toFun := ι
    inj' := hι_inj
    map_fun' := fun {n} fn x ↦ by
      rcases fn with fn | fn; swap; · cases fn
      cases fn with
      | zero => simp [funMap_zero, ι]; rfl
      | one => simp [funMap_one, ι]; rfl
      | add =>
        rw [funMap_add]
        exact (hι_bin addFunc (x 0) (x 1) (x 0 + x 1)
          (P.exists_provFormula_add_eq hPA ![x 0, x 1, _, x 0 + x 1] 0 1 3 rfl)).symm
      | mul =>
        rw [funMap_mul]
        exact (hι_bin mulFunc (x 0) (x 1) (x 0 * x 1)
          (P.exists_provFormula_mul_eq hPA ![x 0, x 1, _, x 0 * x 1] 0 1 3 rfl)).symm
    map_rel' := fun {n} R x ↦ by
      rcases R with R | R; · cases R
      cases R with
      | le =>
        have hx : ι ∘ x = ![ι (x 0), ι (x 1)] := by ext i; fin_cases i <;> rfl
        change Structure.RelMap (leSymb : Language.arithmetic.Relations 2) (ι ∘ x) ↔
          Structure.RelMap (leSymb : Language.arithmetic.Relations 2) x
        rw [hx, hι_le, relMap_leSymb] }

private lemma henkinNumeralEmbedding_isEndExtension (hPA : peanoTheory ⊆ P.theory)
    (hCon : M ⊨ P.conSentence) :
    let _ := henkinStructure hPA hCon
    let _ := leOfStructure (Quotient (henkinSetoid hPA hCon))
    (henkinNumeralEmbedding hPA hCon).IsEndExtension := by
  let _ := henkinStructure hPA hCon
  let _ := leOfStructure (Quotient (henkinSetoid hPA hCon))
  refine Embedding.isEndExtension_iff.mpr fun a q hle ↦ ?_
  refine Quotient.inductionOn q (fun e hle ↦ ?_) hle
  have hle' : holdsInTStar P ((&0).le (&1)) ![e, (skolemId, a)] := hle
  let c0 : ℕ := encodeBoundedFormula (evalSkolemFormula ((&0).le (&1)) ![e.1, skolemId])
  let bdF : Language.arithmetic.BoundedFormula Empty 2 :=
    ∃' ∃' (substNumVarFormula.substBound ![0, &0, (c0 : Language.arithmetic.Term _), &2] ⊓
      substNumVarFormula.substBound ![0, &1, &2, &3] ⊓ P.lindenbaumMemFormula.substBound ![&3])
  have hbdF : ∀ b : M, bdF.Realize Empty.elim (Fin.snoc ![e.2] b) ↔
      holdsInTStar P ((&0).le (&1)) ![e, (skolemId, b)] := fun b ↦ by
    rw [holdsInTStar_def]
    simp only [bdF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substBound,
      and_assoc]
    have hvec : ∀ c : M, SubstNumVec ![e.2, b] (c0 : M) c ↔
        ∃ a' : M, substNumVarFormula.Realize Empty.elim ![0, e.2, (c0 : M), a'] ∧
          substNumVarFormula.Realize Empty.elim ![0, b, a', c] := fun c ↦ by
      rw [← ArithTheoryPresentation.fin_snoc_1 e.2 b, substNumVec_snoc]
      simp only [show (![e.2] : Fin 1 → M) = Fin.snoc ![] e.2 by ext i; fin_cases i; rfl,
        substNumVec_snoc, substNumVec_zero, exists_eq_left]
    refine ⟨fun ⟨a', c, h1, h2, h3⟩ ↦ ⟨c, (hvec c).mpr ⟨a', ?_, ?_⟩, ?_⟩,
      fun ⟨c, hc, h3⟩ ↦ ?_⟩
    · convert h1 using 1; ext i; fin_cases i <;> simp
    · convert h2 using 1; ext i; fin_cases i <;> simp
    · rw [← P.realize_lindenbaumMemFormula_iff]; convert h3 using 1; ext i; fin_cases i; simp
    · obtain ⟨a', h1, h2⟩ := (hvec c).mp hc
      exact ⟨a', c, by convert h1 using 1; ext i; fin_cases i <;> simp,
        by convert h2 using 1; ext i; fin_cases i <;> simp,
        by convert (P.realize_lindenbaumMemFormula_iff c).mpr h3 using 1; ext i; fin_cases i; simp⟩
  obtain ⟨b0, hb0_r, hb0_min⟩ := pa_exists_least_boundedFormula bdF ![e.2] ⟨a, (hbdF a).mpr hle'⟩
  have hb0 : holdsInTStar P ((&0).le (&1)) ![e, (skolemId, b0)] := (hbdF b0).mp hb0_r
  refine ⟨b0, ?_⟩
  change @Quotient.mk' _ (henkinSetoid hPA hCon) (skolemId, b0) =
    @Quotient.mk' _ (henkinSetoid hPA hCon) e
  rw [henkin_rel_eq_iff]
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  by_cases hb0_z : b0 = 0
  · subst hb0_z
    have hz0 : holdsInTStar P (&0 =' 0) ![(skolemId, (0 : M))] :=
      holdsInTStar_relabel_general hPA hCon _ (&0 =' 0)
        (Fin.snoc (Fin.elim0 : Fin 0 → PreElem M) (skolemId, (0 : M))) ![(skolemId, (0 : M))]
        ![(0 : M)] ![0] ![0]
        (fun i ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i; rfl)
        (fun N _ _ _ _ _ h ↦ by
          simp only [BoundedFormula.realize_bdEqual, Term.relabel, Term.realize_func,
            Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last] at h ⊢
          rw [funMap_zero] at h; simpa [realize_zero] using h.symm)
        (henkin_term_realize_const hPA hCon Fin.elim0 zeroFunc 0 (Nat.pair 1 0 : M) 0
          realize_numeralCodeFormula_zero termSubstNumVec_zero_code
          (fun N _ _ _ _ _ _ h ↦ by simp only [realize_zero] at h; rw [h, funMap_zero]) Fin.elim0)
    exact holdsInTStar_relabel2 hPA hCon (&0 =' 0) ((&0).le (&1)) (&0 =' &1)
      ![(skolemId, 0)] ![e, (skolemId, 0)] ![(skolemId, 0), e] ![e.2, 0] ![1] ![0, 1] ![1, 0]
      (fun i ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun i ↦ by fin_cases i <;> rfl)
      (fun N _ _ _ _ _ hz hleN ↦ by
        obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : N ⊨ paMinusTheory)
        simp only [BoundedFormula.realize_bdEqual, Term.realize_le, realize_zero,
          Function.comp_apply, Term.realize_var, Sum.elim_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz hleN ⊢
        rw [hz] at hleN ⊢; exact (le_antisymm hleN zero_le).symm) hz0 hb0
  · have h1b0 : (1 : M) ≤ b0 := by
      have h01 : (0 : M) + 1 ≤ b0 :=
        Order.add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm hb0_z))
      rwa [zero_add] at h01
    obtain ⟨b1, hb1⟩ := exists_add_of_le h1b0
    have hb0_eq : b0 = b1 + 1 := hb1.trans (add_comm 1 b1)
    subst hb0_eq
    have hnb1 : holdsInTStar P (∼((&0).le (&1))) ![e, (skolemId, b1)] :=
      (holdsInTStar_imp_iff hPA hCon ((&0).le (&1)) ⊥ ![e, (skolemId, b1)]).mpr fun h ↦
        (holdsInTStar_bot_iff hPA hCon ![e, (skolemId, b1)]).mpr
          (hb0_min b1 (lt_add_of_pos_right b1 zero_lt_one) ((hbdF b1).mpr h))
    have hone : holdsInTStar P (&0 =' 1) ![(skolemId, (1 : M))] :=
      holdsInTStar_relabel_general hPA hCon _ (&0 =' 1)
        (Fin.snoc (Fin.elim0 : Fin 0 → PreElem M) (skolemId, (1 : M))) ![(skolemId, (1 : M))]
        ![(1 : M)] ![0] ![0]
        (fun i ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i; rfl)
        (fun N _ _ _ _ _ h ↦ by
          simp only [BoundedFormula.realize_bdEqual, Term.relabel, Term.realize_func,
            Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last] at h ⊢
          rw [funMap_one] at h; simpa [realize_one] using h.symm)
        (henkin_term_realize_const hPA hCon Fin.elim0 oneFunc 1 (encodeNumeral 1 : M) (0 + 1)
          realize_numeralCodeFormula_one_M termSubstNumVec_numeral_one
          (fun N _ _ _ _ _ _ h ↦ by
            simp only [realize_add, realize_zero, realize_one, zero_add] at h
            rw [h, funMap_one]) Fin.elim0)
    obtain ⟨e_add, hsub_add, hprov_add⟩ := P.exists_provFormula_add_eq hPA ![b1, 1, b1 + 1] 0 1 2
      rfl
    have hadd : holdsInTStar P ((&0 + &1) =' &2)
        ![(skolemId, b1), (skolemId, 1), (skolemId, b1 + 1)] := by
      obtain ⟨b_ev, hb_ev, _⟩ := existsUnique_substNumVec ![b1, 1, b1 + 1]
        (encodeBoundedFormula (evalSkolemFormula ((&0 + &1) =' &2) ![skolemId, skolemId, skolemId]))
      have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls
          (((&0 + &1) =' &2) ⟹
            evalSkolemFormula ((&0 + &1) =' &2) ![skolemId, skolemId, skolemId]) :=
        peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
          rw [realize_alls_iff]; intro zs
          simp only [BoundedFormula.realize_imp, realize_evalSkolemFormula,
            BoundedFormula.realize_bdEqual, realize_add, Function.comp_apply, Term.realize_var,
            Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, skolemEval_skolemId]
          exact id
      exact (holdsInTStar_iff_of_substNumVec hb_ev).mpr
        (P.memLindenbaum_substNumVec_imp_of_peanoModels hPA hCon hmod ![b1, 1, b1 + 1] hsub_add
          hb_ev (P.memLindenbaum_of_provFormula hCon hprov_add))
    have hsucc : holdsInTStar P ((&0 + 1) =' &1) ![(skolemId, b1), (skolemId, b1 + 1)] :=
      holdsInTStar_relabel2 hPA hCon (&0 =' 1) ((&0 + &1) =' &2) ((&0 + 1) =' &1)
        ![(skolemId, 1)] ![(skolemId, b1), (skolemId, 1), (skolemId, b1 + 1)]
        ![(skolemId, b1), (skolemId, b1 + 1)] ![b1, 1, b1 + 1] ![1] ![0, 1, 2] ![0, 2]
        (fun i ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i <;> rfl)
        (fun i ↦ by fin_cases i <;> rfl)
        (fun N _ _ _ _ _ h1 h2 ↦ by
          simp only [BoundedFormula.realize_bdEqual, realize_add, realize_one, Function.comp_apply,
            Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.head_cons]
            at h1 h2 ⊢
          rwa [h1] at h2) hone hadd
    have hbounds : holdsInTStar P ((&0).le (&2) ⊓ ∼((&0).le (&1)))
        ![e, (skolemId, b1), (skolemId, b1 + 1)] :=
      holdsInTStar_relabel2 hPA hCon ((&0).le (&1)) (∼((&0).le (&1)))
        ((&0).le (&2) ⊓ ∼((&0).le (&1)))
        ![e, (skolemId, b1 + 1)] ![e, (skolemId, b1)] ![e, (skolemId, b1), (skolemId, b1 + 1)]
        ![e.2, b1, b1 + 1] ![0, 2] ![0, 1] ![0, 1, 2]
        (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
        (fun i ↦ by fin_cases i <;> rfl)
        (fun N _ _ _ _ _ h1 h2 ↦ by
          simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not, Term.realize_le,
            Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.tail_cons,
            Matrix.head_cons] at h1 h2 ⊢
          exact ⟨h1, h2⟩) hb0 hnb1
    exact holdsInTStar_relabel2 hPA hCon ((&0 + 1) =' &1) ((&0).le (&2) ⊓ ∼((&0).le (&1)))
      (&0 =' &1)
      ![(skolemId, b1), (skolemId, b1 + 1)] ![e, (skolemId, b1), (skolemId, b1 + 1)]
      ![(skolemId, b1 + 1), e] ![e.2, b1, b1 + 1] ![1, 2] ![0, 1, 2] ![2, 0]
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun i ↦ by fin_cases i <;> rfl)
      (fun N _ _ _ _ _ hs hb ↦ by
        obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : N ⊨ paMinusTheory)
        rw [BoundedFormula.realize_inf] at hb; obtain ⟨hle2, hnle1⟩ := hb
        simp only [BoundedFormula.realize_bdEqual, BoundedFormula.realize_not, Term.realize_le,
          realize_add, realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
          Matrix.tail_cons, Matrix.head_cons] at hs hle2 hnle1 ⊢
        rw [← hs] at hle2 ⊢
        exact le_antisymm (Order.add_one_le_iff.mpr (lt_of_not_ge hnle1)) hle2) hsucc hbounds

end HenkinModel

/-! ### 4. Arithmetized Completeness Theorem and End Extensions -/

/-- **Arithmetized Completeness Theorem (End-Extension Form, Hilbert–Bernays–Feferman–Kaye)**:
if `P` is any arithmetically presented theory extending `peanoTheory` (`peanoTheory ⊆ P.theory`)
and `M ⊨ peanoTheory` satisfies `M ⊨ P.conSentence`, then `M` admits a `Language.arithmetic`
end extension `f : M ↪[Language.arithmetic] N` (in the same universe `Type u`, with order induced
by `leOfStructure N`) into a model `N ⊨ P.theory`. -/
theorem ArithTheoryPresentation.exists_endExtension_models_of_conSentence
    (P : ArithTheoryPresentation) (hPA : peanoTheory ⊆ P.theory)
    (M : Type u) [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    (hCon : M ⊨ P.conSentence) :
    ∃ (N : Type u) (_ : Language.arithmetic.Structure N) (_ : N ⊨ P.theory)
      (f : M ↪[Language.arithmetic] N),
      let _ := leOfStructure N
      f.IsEndExtension := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  let N : Type u := Quotient (henkinSetoid hPA hCon)
  let _ : Language.arithmetic.Structure N := henkinStructure hPA hCon
  exact ⟨N, inferInstance, henkinModel_models_theory hPA hCon, henkinNumeralEmbedding hPA hCon,
    henkinNumeralEmbedding_isEndExtension hPA hCon⟩

/-- **Inconsistent-`PA` End-Extension Theorem**: every model `M ⊨ peanoTheory` admits an end
extension `f : M ↪[Language.arithmetic] N` (in the same universe `Type u`, with order induced by
`leOfStructure N`) into a model `N ⊨ peanoTheory` that refutes `peanoPresentation.conSentence`. -/
theorem exists_endExtension_models_peanoTheory_not_conSentence
    (M : Type u) [Language.arithmetic.Structure M] [M ⊨ peanoTheory] :
    ∃ (N : Type u) (_ : Language.arithmetic.Structure N) (_ : N ⊨ peanoTheory)
      (f : M ↪[Language.arithmetic] N),
      let _ := leOfStructure N
      f.IsEndExtension ∧ N ⊨ ∼peanoPresentation.conSentence := by
  by_cases hCon : M ⊨ peanoPresentation.conSentence
  · have : Nonempty M := by let _ := commSemiringOfPaMinus M; exact ⟨0⟩
    have hConAdd :
        M ⊨ (peanoPresentation.addSentence (∼peanoPresentation.conSentence)).conSentence := by
      have h := models_peano_conSentence_imp_conAdd_not_conSentence.realize_sentence M
      rw [Sentence.realize_imp] at h; exact h hCon
    let P := peanoPresentation.addSentence (∼peanoPresentation.conSentence)
    have hPA : peanoTheory ⊆ P.theory := by
      change peanoTheory ⊆ insert (∼peanoPresentation.conSentence) peanoPresentation.theory
      rw [peanoPresentation_def]; exact Set.subset_insert _ _
    obtain ⟨N, instN, hNP, f, hf_end⟩ := P.exists_endExtension_models_of_conSentence hPA M hConAdd
    exact ⟨N, instN, hNP.mono hPA, f, hf_end,
      @Theory.realize_sentence_of_mem _ N instN P.theory hNP _ (Set.mem_insert _ _)⟩
  · let _ := leOfStructure M
    exact ⟨M, inferInstance, inferInstance, Embedding.refl Language.arithmetic M,
      Embedding.IsEndExtension.refl,
      by change Sentence.Realize M (∼peanoPresentation.conSentence); rwa [Sentence.realize_not]⟩

/-- **Proper End Extension Refuting `Con(PA)`**: whenever `M ⊨ peanoTheory` satisfies
`M ⊨ peanoPresentation.conSentence`, there exists a *proper* end extension
`f : M ↪[Language.arithmetic] N` (in the same universe `Type u`, with order induced by
`leOfStructure N`) into a model `N ⊨ peanoTheory` refuting `peanoPresentation.conSentence`. -/
theorem exists_properEndExtension_models_peanoTheory_not_conSentence
    (M : Type u) [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    (hCon : M ⊨ peanoPresentation.conSentence) :
    ∃ (N : Type u) (_ : Language.arithmetic.Structure N) (_ : N ⊨ peanoTheory)
      (f : M ↪[Language.arithmetic] N),
      let _ := leOfStructure N
      f.IsProperEndExtension ∧ N ⊨ ∼peanoPresentation.conSentence := by
  obtain ⟨N, instN, hN_PA, f, hf_end, hN_notCon⟩ :=
    exists_endExtension_models_peanoTheory_not_conSentence M
  let _ := leOfStructure N
  refine ⟨N, instN, hN_PA, f, Embedding.isProperEndExtension_iff.mpr ⟨hf_end, fun hsurj ↦ ?_⟩,
    hN_notCon⟩
  let e : M ≃[Language.arithmetic] N :=
    { Equiv.ofBijective f ⟨f.injective, hsurj⟩ with
      map_fun' := f.map_fun'
      map_rel' := f.map_rel' }
  have hN_con : N ⊨ peanoPresentation.conSentence :=
    (StrongHomClass.realize_sentence e peanoPresentation.conSentence).mp hCon
  change Sentence.Realize N (∼peanoPresentation.conSentence) at hN_notCon
  rw [Sentence.realize_not] at hN_notCon
  exact hN_notCon hN_con

/-- Non-vacuity witness on `ℕ`: there exists a proper end extension
`f : ℕ ↪[Language.arithmetic] N` (with order induced by `leOfStructure N`) into a model
`N ⊨ peanoTheory` refuting `peanoPresentation.conSentence`. -/
theorem exists_nat_properEndExtension_not_conSentence :
    ∃ (N : Type) (_ : Language.arithmetic.Structure N) (_ : N ⊨ peanoTheory)
      (f : ℕ ↪[Language.arithmetic] N),
      let _ := leOfStructure N
      f.IsProperEndExtension ∧ N ⊨ ∼peanoPresentation.conSentence :=
  exists_properEndExtension_models_peanoTheory_not_conSentence ℕ
    (peanoPresentation.realize_conSentence_iff.mpr
      (by simpa [peanoPresentation_def] using peanoTheory_isSyntacticallyConsistent))

end FirstOrder.Arithmetic
