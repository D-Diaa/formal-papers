/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.AlgebraicLogic.BlokPigozzi

import PaperLib.Logic.AlgebraicLogic.DeductionEDPC

/-!
# Positive `{→, ∧}` Intuitionistic Logic and Brouwerian Semilattices

Formalizes the positive implicational-conjunctive Hilbert calculus `posImplConjCalculus` over the
pure binary signature `posImplConjLang` (`{→, ∧}`) and the equational variety `brouwerianClass` of
Brouwerian semilattices, establishing its single-formula deduction–detachment property
(`HasDedProp`), strong algebraizability (`IsStronglyAlgebraizable`), and Equationally Definable
Principal Congruences (`HasEDPC`) via the Blok–Pigozzi DDT ↔ EDPC bridge.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicLogic.PosImplConjSymbol`, `PaperLib.AlgebraicLogic.posImplConjLang`,
  `PaperLib.AlgebraicLogic.posImplConjImp`, `PaperLib.AlgebraicLogic.posImplConjInf`:
  binary `{→, ∧}` signature and term constructors.
- `PaperLib.AlgebraicLogic.posImplConjCalculus`: finitary Hilbert calculus
  `(K, S, ∧I, ∧E₁, ∧E₂, MP)` for the positive `{→, ∧}`-fragment of intuitionistic propositional
  logic.
- `PaperLib.AlgebraicLogic.brouwerianFinEqs`, `PaperLib.AlgebraicLogic.brouwerianClass`:
  six-equation `{→, ∧}`-basis and equational variety of Brouwerian semilattices.

## Main results

- `PaperLib.AlgebraicLogic.posImplConjCalculus_hasDedProp`: single-formula deduction–detachment
  theorem `Γ, φ ⊢ ψ ↔ Γ ⊢ φ → ψ` for `posImplConjCalculus`.
- `PaperLib.AlgebraicLogic.mem_brouwerianClass_iff`,
  `PaperLib.AlgebraicLogic.satisfiesAlgInv_brouwerianClass`: equational characterization and
  algebraic inverse property for `brouwerianClass`.
- `PaperLib.AlgebraicLogic.posImplConjCalculus_stronglyAlgebraizable`: strong algebraizability of
  `posImplConjCalculus` with equivalent algebraic semantics `brouwerianClass`, equivalence formula
  `(p → q) ∧ (q → p)`, and defining equation `p ≈ p → p`.
- `PaperLib.AlgebraicLogic.hasEDPC_brouwerianClass`: `brouwerianClass` has Equationally Definable
  Principal Congruences (`HasEDPC`).

## References

* W. J. Blok and D. Pigozzi, *Algebraizable Logics* (1989), Memoirs of the American Mathematical
  Society 77(396), Ch. 2 & Ch. 5, doi:10.1090/memo/0396.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, Ch. I–II
  (Semilattices, Pseudocomplementation, and Congruences), doi:10.1007/978-3-0348-0018-1, ISBN
  978-3-0348-0018-1, MR2768581.

## Tags

algebraic logic, Brouwerian semilattice, deduction theorem, strong algebraizability, EDPC
-/

public section

universe w w'

open FirstOrder FirstOrder.Language CategoryTheory AlgebraicLogic MatrixLogic

namespace PaperLib.AlgebraicLogic

/-! ### 1. Positive `{→, ∧}` Signature and Term Operations -/

section Signature

/-- Operation symbols for the positive implicational-conjunctive signature `{→, ∧}`. -/
inductive PosImplConjSymbol : Type
  /-- Binary intuitionistic implication `→`. -/
  | imp
  /-- Binary conjunction / meet `∧`. -/
  | inf
  deriving DecidableEq

/-- Positive implicational-conjunctive algebraic language `{→, ∧}`. -/
abbrev posImplConjLang : Language.{0, 0} where
  Functions | 2 => PosImplConjSymbol | _ => Empty
  Relations _ := Empty

instance instIsAlgebraicPosImplConjLang : posImplConjLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Implication term `s → t` in `posImplConjLang`. -/
@[expose]
def posImplConjImp {α : Type*} (s t : posImplConjLang.Term α) : posImplConjLang.Term α :=
  Term.func (l := 2) PosImplConjSymbol.imp ![s, t]

/-- Conjunction term `s ∧ t` in `posImplConjLang`. -/
@[expose]
def posImplConjInf {α : Type*} (s t : posImplConjLang.Term α) : posImplConjLang.Term α :=
  Term.func (l := 2) PosImplConjSymbol.inf ![s, t]

/-- Substitution distributes over `posImplConjImp`. -/
@[simp, grind =]
theorem posImplConjImp_subst {α β : Type*} (s t : posImplConjLang.Term α)
    (σ : α → posImplConjLang.Term β) :
    (posImplConjImp s t).subst σ = posImplConjImp (s.subst σ) (t.subst σ) := by
  simp only [posImplConjImp, Term.subst]
  congr 1; funext i; fin_cases i <;> rfl

/-- Substitution distributes over `posImplConjInf`. -/
@[simp, grind =]
theorem posImplConjInf_subst {α β : Type*} (s t : posImplConjLang.Term α)
    (σ : α → posImplConjLang.Term β) :
    (posImplConjInf s t).subst σ = posImplConjInf (s.subst σ) (t.subst σ) := by
  simp only [posImplConjInf, Term.subst]
  congr 1; funext i; fin_cases i <;> rfl

/-- Unary schema application distributes over `posImplConjImp`. -/
@[simp, grind =]
theorem posImplConjImp_applyUnary {α : Type*} (u v : posImplConjLang.Term Unit)
    (s : posImplConjLang.Term α) :
    (posImplConjImp u v).applyUnary s = posImplConjImp (u.applyUnary s) (v.applyUnary s) :=
  posImplConjImp_subst u v _

/-- Unary schema application distributes over `posImplConjInf`. -/
@[simp, grind =]
theorem posImplConjInf_applyUnary {α : Type*} (u v : posImplConjLang.Term Unit)
    (s : posImplConjLang.Term α) :
    (posImplConjInf u v).applyUnary s = posImplConjInf (u.applyUnary s) (v.applyUnary s) :=
  posImplConjInf_subst u v _

/-- Binary schema application distributes over `posImplConjImp`. -/
@[simp, grind =]
theorem posImplConjImp_applyBin {α : Type*} (u v : posImplConjLang.Term (Fin 2))
    (s t : posImplConjLang.Term α) :
    (posImplConjImp u v).applyBin s t = posImplConjImp (u.applyBin s t) (v.applyBin s t) :=
  posImplConjImp_subst u v _

/-- Binary schema application distributes over `posImplConjInf`. -/
@[simp, grind =]
theorem posImplConjInf_applyBin {α : Type*} (u v : posImplConjLang.Term (Fin 2))
    (s t : posImplConjLang.Term α) :
    (posImplConjInf u v).applyBin s t = posImplConjInf (u.applyBin s t) (v.applyBin s t) :=
  posImplConjInf_subst u v _

/-- Realization of `posImplConjImp s t` evaluates `PosImplConjSymbol.imp` on `s` and `t`. -/
@[simp, grind =]
theorem realize_posImplConjImp {A : Type*} [posImplConjLang.Structure A] {α : Type*}
    (s t : posImplConjLang.Term α) (v : α → A) :
    (posImplConjImp s t).realize v =
      Structure.funMap (L := posImplConjLang) (n := 2) PosImplConjSymbol.imp
        ![s.realize v, t.realize v] := by
  simp only [posImplConjImp, Term.realize_func]
  congr 1; funext i; fin_cases i <;> rfl

/-- Realization of `posImplConjInf s t` evaluates `PosImplConjSymbol.inf` on `s` and `t`. -/
@[simp, grind =]
theorem realize_posImplConjInf {A : Type*} [posImplConjLang.Structure A] {α : Type*}
    (s t : posImplConjLang.Term α) (v : α → A) :
    (posImplConjInf s t).realize v =
      Structure.funMap (L := posImplConjLang) (n := 2) PosImplConjSymbol.inf
        ![s.realize v, t.realize v] := by
  simp only [posImplConjInf, Term.realize_func]
  congr 1; funext i; fin_cases i <;> rfl

end Signature

/-! ### 2. Positive `{→, ∧}` Hilbert Calculus and Deduction–Detachment Theorem -/

section HilbertCalculus

/-- Hilbert calculus for positive implicational-conjunctive intuitionistic logic (`(K)`, `(S)`,
`(∧I)`, `(∧E₁)`, `(∧E₂)`, and `(MP)`). -/
noncomputable def posImplConjCalculus (P : Type w) [Infinite P] :
    SetFmlaCalculus posImplConjLang P where
  schemas :=
    let v : Fin 3 → posImplConjLang.Term P := fun i ↦ Term.var (Infinite.natEmbedding P i.1)
    { ⟨∅, posImplConjImp (v 0) (posImplConjImp (v 1) (v 0))⟩,
      ⟨∅, posImplConjImp (posImplConjImp (v 0) (posImplConjImp (v 1) (v 2)))
        (posImplConjImp (posImplConjImp (v 0) (v 1)) (posImplConjImp (v 0) (v 2)))⟩,
      ⟨∅, posImplConjImp (v 0) (posImplConjImp (v 1) (posImplConjInf (v 0) (v 1)))⟩,
      ⟨∅, posImplConjImp (posImplConjInf (v 0) (v 1)) (v 0)⟩,
      ⟨∅, posImplConjImp (posImplConjInf (v 0) (v 1)) (v 1)⟩,
      ⟨{v 0, posImplConjImp (v 0) (v 1)}, v 1⟩ }

private lemma posImplConjCalculus_schemas_aux (P : Type w) [Infinite P] :
    (posImplConjCalculus P).schemas =
      let v : Fin 3 → posImplConjLang.Term P := fun i ↦ Term.var (Infinite.natEmbedding P i.1)
      { ⟨∅, posImplConjImp (v 0) (posImplConjImp (v 1) (v 0))⟩,
        ⟨∅, posImplConjImp (posImplConjImp (v 0) (posImplConjImp (v 1) (v 2)))
          (posImplConjImp (posImplConjImp (v 0) (v 1)) (posImplConjImp (v 0) (v 2)))⟩,
        ⟨∅, posImplConjImp (v 0) (posImplConjImp (v 1) (posImplConjInf (v 0) (v 1)))⟩,
        ⟨∅, posImplConjImp (posImplConjInf (v 0) (v 1)) (v 0)⟩,
        ⟨∅, posImplConjImp (posImplConjInf (v 0) (v 1)) (v 1)⟩,
        ⟨{v 0, posImplConjImp (v 0) (v 1)}, v 1⟩ } := rfl

/-- Rule schema set of `posImplConjCalculus P`. -/
theorem posImplConjCalculus_schemas (P : Type w) [Infinite P] :
    (posImplConjCalculus P).schemas =
      let v : Fin 3 → posImplConjLang.Term P := fun i ↦ Term.var (Infinite.natEmbedding P i.1)
      { ⟨∅, posImplConjImp (v 0) (posImplConjImp (v 1) (v 0))⟩,
        ⟨∅, posImplConjImp (posImplConjImp (v 0) (posImplConjImp (v 1) (v 2)))
          (posImplConjImp (posImplConjImp (v 0) (v 1)) (posImplConjImp (v 0) (v 2)))⟩,
        ⟨∅, posImplConjImp (v 0) (posImplConjImp (v 1) (posImplConjInf (v 0) (v 1)))⟩,
        ⟨∅, posImplConjImp (posImplConjInf (v 0) (v 1)) (v 0)⟩,
        ⟨∅, posImplConjImp (posImplConjInf (v 0) (v 1)) (v 1)⟩,
        ⟨{v 0, posImplConjImp (v 0) (v 1)}, v 1⟩ } :=
  posImplConjCalculus_schemas_aux P

/-- Every rule schema in `posImplConjCalculus P` has finite premises. -/
theorem isFinitary_posImplConjCalculus {P : Type w} [Infinite P] :
    (posImplConjCalculus P).IsFinitary := by
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-- `SetFmlaProvable (posImplConjCalculus P)` is a finitary Tarskian `SetFmlaLogic`. -/
theorem isSetFmlaLogic_posImplConjCalculus {P : Type w} [Infinite P] :
    IsSetFmlaLogic (SetFmlaProvable (posImplConjCalculus P)) :=
  (posImplConjCalculus P).isSetFmlaLogic isFinitary_posImplConjCalculus

private noncomputable def posSubst3 {P : Type w} [Infinite P]
    (a b c : posImplConjLang.Term P) : P → posImplConjLang.Term P :=
  Function.extend (Fin.valEmbedding.trans (Infinite.natEmbedding P)) ![a, b, c] Term.var

private lemma posSubst3_apply {P : Type w} [Infinite P] (a b c : posImplConjLang.Term P) :
    posSubst3 a b c (Infinite.natEmbedding P (0 : Fin 3).1) = a ∧
    posSubst3 a b c (Infinite.natEmbedding P (1 : Fin 3).1) = b ∧
    posSubst3 a b c (Infinite.natEmbedding P (2 : Fin 3).1) = c := by
  let emb : Fin 3 ↪ P := Fin.valEmbedding.trans (Infinite.natEmbedding P)
  exact ⟨emb.injective.extend_apply ![a, b, c] Term.var 0,
    emb.injective.extend_apply ![a, b, c] Term.var 1,
    emb.injective.extend_apply ![a, b, c] Term.var 2⟩

private lemma pos_rule_empty {P : Type w} [Infinite P] (Γ : Set (posImplConjLang.Term P))
    {r : SetFmlaRule posImplConjLang P} (hr : r ∈ (posImplConjCalculus P).schemas)
    (hpre : r.premises = ∅) (σ : P → posImplConjLang.Term P) :
    SetFmlaProvable (posImplConjCalculus P) Γ (r.conclusion.subst σ) := by
  have hd := SetFmlaDeriv.subst σ
    (SetFmlaDeriv.rule_base (H := posImplConjCalculus P) (Γ := ∅) hr
      fun _ h ↦ False.elim (by rw [hpre] at h; exact h))
  rw [Set.image_empty] at hd
  exact SetFmlaDeriv.mono hd (Set.empty_subset Γ)

/-- Axiom schema `(K)`: `Γ ⊢ a → (b → a)`. -/
theorem posImplConjCalculus_axiom_K {P : Type w} [Infinite P] (Γ : Set (posImplConjLang.Term P))
    (a b : posImplConjLang.Term P) :
    SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjImp a (posImplConjImp b a)) := by
  have h := posSubst3_apply a b a
  simpa only [posImplConjImp_subst, Term.subst, h.1, h.2.1] using
    pos_rule_empty Γ (Or.inl rfl) rfl (posSubst3 a b a)

/-- Axiom schema `(S)`: `Γ ⊢ (a → (b → c)) → ((a → b) → (a → c))`. -/
theorem posImplConjCalculus_axiom_S {P : Type w} [Infinite P] (Γ : Set (posImplConjLang.Term P))
    (a b c : posImplConjLang.Term P) :
    SetFmlaProvable (posImplConjCalculus P) Γ
      (posImplConjImp (posImplConjImp a (posImplConjImp b c))
        (posImplConjImp (posImplConjImp a b) (posImplConjImp a c))) := by
  have h := posSubst3_apply a b c
  simpa only [posImplConjImp_subst, Term.subst, h.1, h.2.1, h.2.2] using
    pos_rule_empty Γ (Or.inr (Or.inl rfl)) rfl (posSubst3 a b c)

/-- Axiom schema `(∧I)`: `Γ ⊢ a → (b → (a ∧ b))`. -/
theorem posImplConjCalculus_axiom_conjI {P : Type w} [Infinite P]
    (Γ : Set (posImplConjLang.Term P)) (a b : posImplConjLang.Term P) :
    SetFmlaProvable (posImplConjCalculus P) Γ
      (posImplConjImp a (posImplConjImp b (posImplConjInf a b))) := by
  have h := posSubst3_apply a b a
  simpa only [posImplConjImp_subst, posImplConjInf_subst, Term.subst, h.1, h.2.1] using
    pos_rule_empty Γ (Or.inr (Or.inr (Or.inl rfl))) rfl (posSubst3 a b a)

/-- Axiom schema `(∧E₁)`: `Γ ⊢ (a ∧ b) → a`. -/
theorem posImplConjCalculus_axiom_conjE1 {P : Type w} [Infinite P]
    (Γ : Set (posImplConjLang.Term P)) (a b : posImplConjLang.Term P) :
    SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjImp (posImplConjInf a b) a) := by
  have h := posSubst3_apply a b a
  simpa only [posImplConjImp_subst, posImplConjInf_subst, Term.subst, h.1, h.2.1] using
    pos_rule_empty Γ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl (posSubst3 a b a)

/-- Axiom schema `(∧E₂)`: `Γ ⊢ (a ∧ b) → b`. -/
theorem posImplConjCalculus_axiom_conjE2 {P : Type w} [Infinite P]
    (Γ : Set (posImplConjLang.Term P)) (a b : posImplConjLang.Term P) :
    SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjImp (posImplConjInf a b) b) := by
  have h := posSubst3_apply a b a
  simpa only [posImplConjImp_subst, posImplConjInf_subst, Term.subst, h.1, h.2.1] using
    pos_rule_empty Γ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl (posSubst3 a b a)

/-- Modus ponens rule `(MP)`: if `Γ ⊢ a` and `Γ ⊢ a → b`, then `Γ ⊢ b`. -/
theorem posImplConjCalculus_mp {P : Type w} [Infinite P] {Γ : Set (posImplConjLang.Term P)}
    {a b : posImplConjLang.Term P}
    (ha : SetFmlaProvable (posImplConjCalculus P) Γ a)
    (hab : SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjImp a b)) :
    SetFmlaProvable (posImplConjCalculus P) Γ b := by
  have h := posSubst3_apply a b a
  have hr := SetFmlaDeriv.subst (posSubst3 a b a)
    (SetFmlaDeriv.rule_base (H := posImplConjCalculus P)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      fun _ hγ ↦ SetFmlaDeriv.refl (posImplConjCalculus P) hγ)
  simp only [Set.image_insert_eq, Set.image_singleton, posImplConjImp_subst, Term.subst,
    h.1, h.2.1] at hr
  refine SetFmlaDeriv.cut hr fun χ hχ ↦ ?_
  rcases hχ with rfl | rfl <;> assumption

/-- Derived reflexivity schema: `Γ ⊢ a → a`. -/
theorem posImplConjCalculus_imp_self {P : Type w} [Infinite P] (Γ : Set (posImplConjLang.Term P))
    (a : posImplConjLang.Term P) :
    SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjImp a a) :=
  posImplConjCalculus_mp (posImplConjCalculus_axiom_K Γ a a)
    (posImplConjCalculus_mp (posImplConjCalculus_axiom_K Γ a (posImplConjImp a a))
      (posImplConjCalculus_axiom_S Γ a (posImplConjImp a a) a))

/-- **Deduction Theorem for Positive `{→, ∧}` Calculus**: `Γ, φ ⊢ ψ` iff `Γ ⊢ φ → ψ`. -/
theorem posImplConjCalculus_hasDedProp {P : Type w} [Infinite P] :
    HasDedProp (posImplConjImp (Term.var 0) (Term.var 1))
      (SetFmlaProvable (posImplConjCalculus P)) := by
  intro Γ φ ψ
  simp only [posImplConjImp_applyBin, Term.applyBin_var_zero, Term.applyBin_var_one]
  constructor
  · intro hd
    rw [setFmlaProvable_iff] at hd
    induction hd with
    | @hyp χ hχ =>
      rcases hχ with rfl | hΓ
      · exact posImplConjCalculus_imp_self Γ χ
      · exact posImplConjCalculus_mp (SetFmlaDeriv.refl (posImplConjCalculus P) hΓ)
          (posImplConjCalculus_axiom_K Γ χ φ)
    | @rule r σ hr _ ih =>
      have hax : r.premises = ∅ → SetFmlaProvable (posImplConjCalculus P) Γ
          (posImplConjImp φ (r.conclusion.subst σ)) := fun hpre ↦
        posImplConjCalculus_mp (pos_rule_empty Γ hr hpre σ) (posImplConjCalculus_axiom_K Γ _ φ)
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> try exact hax rfl
      dsimp only
      have h1 := ih _ (Or.inl rfl)
      have h2 := ih _ (Or.inr rfl)
      simp only [posImplConjImp_subst] at h2
      exact posImplConjCalculus_mp h1
        (posImplConjCalculus_mp h2 (posImplConjCalculus_axiom_S Γ φ _ _))
  · intro hd
    exact posImplConjCalculus_mp (SetFmlaDeriv.refl (posImplConjCalculus P) (Set.mem_insert _ _))
      (SetFmlaDeriv.mono hd (Set.subset_insert _ _))

/-- Derived conjunction introduction rule: if `Γ ⊢ a` and `Γ ⊢ b`, then `Γ ⊢ a ∧ b`. -/
theorem posImplConjCalculus_conjI {P : Type w} [Infinite P] {Γ : Set (posImplConjLang.Term P)}
    {a b : posImplConjLang.Term P}
    (ha : SetFmlaProvable (posImplConjCalculus P) Γ a)
    (hb : SetFmlaProvable (posImplConjCalculus P) Γ b) :
    SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjInf a b) :=
  posImplConjCalculus_mp hb (posImplConjCalculus_mp ha (posImplConjCalculus_axiom_conjI Γ a b))

/-- Derived left conjunction elimination rule: if `Γ ⊢ a ∧ b`, then `Γ ⊢ a`. -/
theorem posImplConjCalculus_conjE1 {P : Type w} [Infinite P] {Γ : Set (posImplConjLang.Term P)}
    {a b : posImplConjLang.Term P}
    (h : SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjInf a b)) :
    SetFmlaProvable (posImplConjCalculus P) Γ a :=
  posImplConjCalculus_mp h (posImplConjCalculus_axiom_conjE1 Γ a b)

/-- Derived right conjunction elimination rule: if `Γ ⊢ a ∧ b`, then `Γ ⊢ b`. -/
theorem posImplConjCalculus_conjE2 {P : Type w} [Infinite P] {Γ : Set (posImplConjLang.Term P)}
    {a b : posImplConjLang.Term P}
    (h : SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjInf a b)) :
    SetFmlaProvable (posImplConjCalculus P) Γ b :=
  posImplConjCalculus_mp h (posImplConjCalculus_axiom_conjE2 Γ a b)

private def posBiimp {α : Type*} (a b : posImplConjLang.Term α) : posImplConjLang.Term α :=
  posImplConjInf (posImplConjImp a b) (posImplConjImp b a)

private lemma pos_applyBin_biimp {α : Type*} (a b : posImplConjLang.Term α) :
    (posBiimp (Term.var 0) (Term.var 1)).applyBin a b = posBiimp a b := by
  simp only [posBiimp, posImplConjInf_applyBin, posImplConjImp_applyBin,
    Term.applyBin_var_zero, Term.applyBin_var_one]

private lemma pos_ded_mpr {P : Type w} [Infinite P] {Γ : Set (posImplConjLang.Term P)}
    {a b : posImplConjLang.Term P}
    (h : SetFmlaProvable (posImplConjCalculus P) (insert a Γ) b) :
    SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjImp a b) := by
  have h' := (posImplConjCalculus_hasDedProp Γ a b).mp h
  simpa only [posImplConjImp_applyBin, Term.applyBin_var_zero, Term.applyBin_var_one] using h'

private lemma pos_equiv_of_biimp {P : Type w} [Infinite P] {Γ : Set (posImplConjLang.Term P)}
    {a b : posImplConjLang.Term P}
    (h1 : SetFmlaProvable (posImplConjCalculus P) (insert a Γ) b)
    (h2 : SetFmlaProvable (posImplConjCalculus P) (insert b Γ) a) :
    SetFmlaProvable (posImplConjCalculus P) Γ (posBiimp a b) :=
  posImplConjCalculus_conjI (pos_ded_mpr h1) (pos_ded_mpr h2)

private lemma pos_imp_cong_half {P : Type w} [Infinite P] {Γ : Set (posImplConjLang.Term P)}
    {a₁ a₂ b₁ b₂ : posImplConjLang.Term P}
    (ha : SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjImp a₂ a₁))
    (hb : SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjImp b₁ b₂)) :
    SetFmlaProvable (posImplConjCalculus P) (insert (posImplConjImp a₁ b₁) Γ)
      (posImplConjImp a₂ b₂) := by
  refine pos_ded_mpr ?_
  let Γ₁ := insert (posImplConjImp a₁ b₁) Γ
  have hsub := Set.subset_insert a₂ Γ₁
  have ha₂ := SetFmlaDeriv.refl (posImplConjCalculus P) (Set.mem_insert a₂ Γ₁)
  have ha₁ := posImplConjCalculus_mp ha₂ (SetFmlaDeriv.mono ha ((Set.subset_insert _ _).trans hsub))
  have hf := SetFmlaDeriv.mono (SetFmlaDeriv.refl (posImplConjCalculus P)
    (Set.mem_insert (posImplConjImp a₁ b₁) Γ)) hsub
  exact posImplConjCalculus_mp (posImplConjCalculus_mp ha₁ hf)
    (SetFmlaDeriv.mono hb ((Set.subset_insert _ _).trans hsub))

private lemma pos_inf_cong_half {P : Type w} [Infinite P] {Γ : Set (posImplConjLang.Term P)}
    {a₁ a₂ b₁ b₂ : posImplConjLang.Term P}
    (ha : SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjImp a₁ a₂))
    (hb : SetFmlaProvable (posImplConjCalculus P) Γ (posImplConjImp b₁ b₂)) :
    SetFmlaProvable (posImplConjCalculus P) (insert (posImplConjInf a₁ b₁) Γ)
      (posImplConjInf a₂ b₂) := by
  have hf := SetFmlaDeriv.refl (posImplConjCalculus P) (Set.mem_insert (posImplConjInf a₁ b₁) Γ)
  exact posImplConjCalculus_conjI
    (posImplConjCalculus_mp (posImplConjCalculus_conjE1 hf)
      (SetFmlaDeriv.mono ha (Set.subset_insert _ _)))
    (posImplConjCalculus_mp (posImplConjCalculus_conjE2 hf)
      (SetFmlaDeriv.mono hb (Set.subset_insert _ _)))

private lemma pos_biimp_symm {P : Type w} [Infinite P]
    (Δ : Fin 1 → posImplConjLang.Term (Fin 2))
    (hΔ : ∀ x y : posImplConjLang.Term P, (Δ 0).applyBin x y = posBiimp x y)
    (φ ψ : posImplConjLang.Term P) :
    SetFmlaProvable (posImplConjCalculus P) (equivFmlSet Δ φ ψ) (posBiimp ψ φ) := by
  have hmem : SetFmlaProvable (posImplConjCalculus P) (equivFmlSet Δ φ ψ) (posBiimp φ ψ) := by
    rw [← hΔ φ ψ]; exact SetFmlaDeriv.refl _ ⟨0, rfl⟩
  refine pos_equiv_of_biimp
    (posImplConjCalculus_mp (SetFmlaDeriv.refl _ (Set.mem_insert _ _))
      (posImplConjCalculus_conjE2 (SetFmlaDeriv.mono hmem (Set.subset_insert _ _))))
    (posImplConjCalculus_mp (SetFmlaDeriv.refl _ (Set.mem_insert _ _))
      (posImplConjCalculus_conjE1 (SetFmlaDeriv.mono hmem (Set.subset_insert _ _))))

private lemma pos_biimp_trans {P : Type w} [Infinite P]
    (Δ : Fin 1 → posImplConjLang.Term (Fin 2))
    (hΔ : ∀ x y : posImplConjLang.Term P, (Δ 0).applyBin x y = posBiimp x y)
    (φ ψ χ : posImplConjLang.Term P) :
    SetFmlaProvable (posImplConjCalculus P) (equivFmlSet Δ φ ψ ∪ equivFmlSet Δ ψ χ)
      (posBiimp φ χ) := by
  have h1 : SetFmlaProvable (posImplConjCalculus P)
      (equivFmlSet Δ φ ψ ∪ equivFmlSet Δ ψ χ) (posBiimp φ ψ) := by
    rw [← hΔ φ ψ]; exact SetFmlaDeriv.refl _ (Or.inl ⟨0, rfl⟩)
  have h2 : SetFmlaProvable (posImplConjCalculus P)
      (equivFmlSet Δ φ ψ ∪ equivFmlSet Δ ψ χ) (posBiimp ψ χ) := by
    rw [← hΔ ψ χ]; exact SetFmlaDeriv.refl _ (Or.inr ⟨0, rfl⟩)
  refine pos_equiv_of_biimp ?_ ?_
  · have hψ := posImplConjCalculus_mp (SetFmlaDeriv.refl _ (Set.mem_insert _ _))
      (posImplConjCalculus_conjE1 (SetFmlaDeriv.mono h1 (Set.subset_insert _ _)))
    exact posImplConjCalculus_mp hψ
      (posImplConjCalculus_conjE1 (SetFmlaDeriv.mono h2 (Set.subset_insert _ _)))
  · have hψ := posImplConjCalculus_mp (SetFmlaDeriv.refl _ (Set.mem_insert _ _))
      (posImplConjCalculus_conjE2 (SetFmlaDeriv.mono h2 (Set.subset_insert _ _)))
    exact posImplConjCalculus_mp hψ
      (posImplConjCalculus_conjE2 (SetFmlaDeriv.mono h1 (Set.subset_insert _ _)))

private lemma pos_biimp_func {P : Type w} [Infinite P]
    (Δ : Fin 1 → posImplConjLang.Term (Fin 2))
    (hΔ : ∀ x y : posImplConjLang.Term P, (Δ 0).applyBin x y = posBiimp x y)
    {ar : ℕ} (f : posImplConjLang.Functions ar) (ts₁ ts₂ : Fin ar → posImplConjLang.Term P) :
    SetFmlaProvable (posImplConjCalculus P) (⋃ q : Fin ar, equivFmlSet Δ (ts₁ q) (ts₂ q))
      (posBiimp (Term.func f ts₁) (Term.func f ts₂)) := by
  rcases ar with _ | _ | _ | _ <;> try exact Empty.elim f
  have hts₁ : ts₁ = ![ts₁ 0, ts₁ 1] := funext fun i ↦ by fin_cases i <;> rfl
  have hts₂ : ts₂ = ![ts₂ 0, ts₂ 1] := funext fun i ↦ by fin_cases i <;> rfl
  have lift : ∀ idx : Fin 2, SetFmlaProvable (posImplConjCalculus P)
      (⋃ q : Fin 2, equivFmlSet Δ (ts₁ q) (ts₂ q)) (posBiimp (ts₁ idx) (ts₂ idx)) := by
    intro idx
    rw [← hΔ (ts₁ idx) (ts₂ idx)]
    exact SetFmlaDeriv.refl _ (Set.mem_iUnion.mpr ⟨idx, ⟨0, rfl⟩⟩)
  cases f
  · rw [show Term.func (l := 2) PosImplConjSymbol.imp ts₁ = posImplConjImp (ts₁ 0) (ts₁ 1) from
        congrArg (Term.func (l := 2) PosImplConjSymbol.imp) hts₁,
      show Term.func (l := 2) PosImplConjSymbol.imp ts₂ = posImplConjImp (ts₂ 0) (ts₂ 1) from
        congrArg (Term.func (l := 2) PosImplConjSymbol.imp) hts₂]
    exact pos_equiv_of_biimp
      (pos_imp_cong_half (posImplConjCalculus_conjE2 (lift 0))
        (posImplConjCalculus_conjE1 (lift 1)))
      (pos_imp_cong_half (posImplConjCalculus_conjE1 (lift 0))
        (posImplConjCalculus_conjE2 (lift 1)))
  · rw [show Term.func (l := 2) PosImplConjSymbol.inf ts₁ = posImplConjInf (ts₁ 0) (ts₁ 1) from
        congrArg (Term.func (l := 2) PosImplConjSymbol.inf) hts₁,
      show Term.func (l := 2) PosImplConjSymbol.inf ts₂ = posImplConjInf (ts₂ 0) (ts₂ 1) from
        congrArg (Term.func (l := 2) PosImplConjSymbol.inf) hts₂]
    exact pos_equiv_of_biimp
      (pos_inf_cong_half (posImplConjCalculus_conjE1 (lift 0))
        (posImplConjCalculus_conjE1 (lift 1)))
      (pos_inf_cong_half (posImplConjCalculus_conjE2 (lift 0))
        (posImplConjCalculus_conjE2 (lift 1)))

private lemma pos_hasEquivCongruence {P : Type w} [Infinite P] :
    HasEquivCongruence (SetFmlaProvable (posImplConjCalculus P))
      (fun _ : Fin 1 ↦ posBiimp (Term.var 0) (Term.var 1)) := by
  let Δ : Fin 1 → posImplConjLang.Term (Fin 2) := fun _ ↦ posBiimp (Term.var 0) (Term.var 1)
  have hΔ_app : ∀ (x y : posImplConjLang.Term P), (Δ 0).applyBin x y = posBiimp x y :=
    pos_applyBin_biimp
  let _ := isSetFmlaLogic_posImplConjCalculus (P := P)
  refine ⟨fun φ _ ↦ ?_, fun φ ψ _ ↦ ?_, fun φ ψ χ _ ↦ ?_, fun f ts₁ ts₂ _ ↦ ?_⟩
  · rw [pos_applyBin_biimp]
    exact pos_equiv_of_biimp (SetFmlaDeriv.refl _ (Set.mem_insert _ _))
      (SetFmlaDeriv.refl _ (Set.mem_insert _ _))
  · rw [pos_applyBin_biimp]
    exact pos_biimp_symm Δ hΔ_app φ ψ
  · rw [pos_applyBin_biimp]
    exact pos_biimp_trans Δ hΔ_app φ ψ χ
  · rw [pos_applyBin_biimp]
    exact pos_biimp_func Δ hΔ_app f ts₁ ts₂

end HilbertCalculus

/-! ### 3. Equational Variety of Brouwerian Semilattices -/

section BrouwerianVariety

/-- Equational basis for Brouwerian semilattices in signature `posImplConjLang` (`{→, ∧}`):
associativity, commutativity, idempotence of `∧`, modus ponens `x ∧ (x → y) ≈ x ∧ y`,
distributivity `x → (y ∧ z) ≈ (x → y) ∧ (x → z)`, and residuation `x ∧ (y → (x ∧ y)) ≈ x`. -/
def brouwerianFinEqs : Set posImplConjLang.FinEquation :=
  { ⟨3, posImplConjInf (posImplConjInf (Term.var 0) (Term.var 1)) (Term.var 2),
      posImplConjInf (Term.var 0) (posImplConjInf (Term.var 1) (Term.var 2))⟩,
    ⟨2, posImplConjInf (Term.var 0) (Term.var 1), posImplConjInf (Term.var 1) (Term.var 0)⟩,
    ⟨1, posImplConjInf (Term.var 0) (Term.var 0), Term.var 0⟩,
    ⟨2, posImplConjInf (Term.var 0) (posImplConjImp (Term.var 0) (Term.var 1)),
      posImplConjInf (Term.var 0) (Term.var 1)⟩,
    ⟨3, posImplConjImp (Term.var 0) (posImplConjInf (Term.var 1) (Term.var 2)),
      posImplConjInf (posImplConjImp (Term.var 0) (Term.var 1))
        (posImplConjImp (Term.var 0) (Term.var 2))⟩,
    ⟨2, posImplConjInf (Term.var 0) (posImplConjImp (Term.var 1)
      (posImplConjInf (Term.var 0) (Term.var 1))), Term.var 0⟩ }

/-- Membership characterization for `brouwerianFinEqs`. -/
theorem mem_brouwerianFinEqs_iff (e : posImplConjLang.FinEquation) :
    e ∈ brouwerianFinEqs ↔
      e = ⟨3, posImplConjInf (posImplConjInf (Term.var 0) (Term.var 1)) (Term.var 2),
            posImplConjInf (Term.var 0) (posImplConjInf (Term.var 1) (Term.var 2))⟩ ∨
      e = ⟨2, posImplConjInf (Term.var 0) (Term.var 1),
            posImplConjInf (Term.var 1) (Term.var 0)⟩ ∨
      e = ⟨1, posImplConjInf (Term.var 0) (Term.var 0), Term.var 0⟩ ∨
      e = ⟨2, posImplConjInf (Term.var 0) (posImplConjImp (Term.var 0) (Term.var 1)),
            posImplConjInf (Term.var 0) (Term.var 1)⟩ ∨
      e = ⟨3, posImplConjImp (Term.var 0) (posImplConjInf (Term.var 1) (Term.var 2)),
            posImplConjInf (posImplConjImp (Term.var 0) (Term.var 1))
              (posImplConjImp (Term.var 0) (Term.var 2))⟩ ∨
      e = ⟨2, posImplConjInf (Term.var 0) (posImplConjImp (Term.var 1)
            (posImplConjInf (Term.var 0) (Term.var 1))), Term.var 0⟩ :=
  Iff.rfl

/-- The equational variety `brouwerianClass` of Brouwerian semilattices over `posImplConjLang`. -/
@[expose]
def brouwerianClass : Set (Bundled.{w'} posImplConjLang.Structure) :=
  modelsFinEquations brouwerianFinEqs

/-- `brouwerianClass` is an equational variety. -/
theorem isEquationalVariety_brouwerianClass : IsEquationalVariety brouwerianClass.{w'} :=
  isEquationalVariety_modelsFinEquations brouwerianFinEqs

/-- Characterization of membership in `brouwerianClass` via the six Brouwerian semilattice
identities on `→` and `∧`. -/
theorem mem_brouwerianClass_iff (A : Bundled.{w'} posImplConjLang.Structure) :
    let _ := A.str
    let imp : A → A → A := fun x y ↦
      Structure.funMap (L := posImplConjLang) (n := 2) PosImplConjSymbol.imp ![x, y]
    let inf : A → A → A := fun x y ↦
      Structure.funMap (L := posImplConjLang) (n := 2) PosImplConjSymbol.inf ![x, y]
    A ∈ brouwerianClass.{w'} ↔
      (∀ a b c : A, inf (inf a b) c = inf a (inf b c)) ∧ (∀ a b : A, inf a b = inf b a) ∧
      (∀ a : A, inf a a = a) ∧ (∀ a b : A, inf a (imp a b) = inf a b) ∧
      (∀ a b c : A, imp a (inf b c) = inf (imp a b) (imp a c)) ∧
      (∀ a b : A, inf a (imp b (inf a b)) = a) := by
  let _ := A.str
  constructor
  · intro hA
    have law : ∀ {n : ℕ} {s t : posImplConjLang.Term (Fin n)},
        (⟨n, s, t⟩ : posImplConjLang.FinEquation) ∈ brouwerianFinEqs →
        ∀ v : Fin n → A, s.realize v = t.realize v :=
      fun h v ↦ satisfiesEquation_iff.mp (hA _ h) v
    refine ⟨fun a b c ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, fun a b c ↦ ?_, fun a b ↦ ?_⟩
    · have q := law (Or.inl rfl) ![a, b, c]
      simp only [realize_posImplConjInf, Term.realize_var] at q; exact q
    · have q := law (Or.inr (Or.inl rfl)) ![a, b]
      simp only [realize_posImplConjInf, Term.realize_var] at q; exact q
    · have q := law (Or.inr (Or.inr (Or.inl rfl))) ![a]
      simp only [realize_posImplConjInf, Term.realize_var] at q; exact q
    · have q := law (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ![a, b]
      simp only [realize_posImplConjInf, realize_posImplConjImp, Term.realize_var] at q; exact q
    · have q := law (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ![a, b, c]
      simp only [realize_posImplConjInf, realize_posImplConjImp, Term.realize_var] at q; exact q
    · have q := law (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) ![a, b]
      simp only [realize_posImplConjInf, realize_posImplConjImp, Term.realize_var] at q; exact q
  · rintro ⟨hAssoc, hComm, hIdem, hMP, hDist, hAdj⟩ e he
    rw [satisfiesEquation_iff]
    intro v
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [realize_posImplConjInf, realize_posImplConjImp, Term.realize_var]
    · exact hAssoc _ _ _
    · exact hComm _ _
    · exact hIdem _
    · exact hMP _ _
    · exact hDist _ _ _
    · exact hAdj _ _

section BrouwerianAlg

variable {A : Type w'} {imp inf : A → A → A}
  (hAssoc : ∀ a b c : A, inf (inf a b) c = inf a (inf b c))
  (hComm : ∀ a b : A, inf a b = inf b a) (hIdem : ∀ a : A, inf a a = a)
  (hMP : ∀ a b : A, inf a (imp a b) = inf a b)
  (hDist : ∀ a b c : A, imp a (inf b c) = inf (imp a b) (imp a c))
  (hAdj : ∀ a b : A, inf a (imp b (inf a b)) = a)
include hAssoc hComm hIdem hMP hDist hAdj

omit hIdem in
private lemma brouwerian_adj_iff (a b c : A) :
    inf (inf a b) c = inf a b ↔ inf a (imp b c) = a := by
  constructor
  · intro h
    calc inf a (imp b c) = inf (inf a (imp b (inf a b))) (imp b c) := by rw [hAdj]
      _ = inf a (inf (imp b (inf a b)) (imp b c)) := hAssoc _ _ _
      _ = inf a (imp b (inf (inf a b) c)) := by rw [← hDist]
      _ = a := by rw [h, hAdj]
  · intro h
    calc inf (inf a b) c = inf a (inf b (imp b c)) := by rw [hAssoc, hMP]
      _ = inf (inf a (imp b c)) b := by rw [hComm b, ← hAssoc]
      _ = inf a b := by rw [h]

private lemma brouwerian_leTop (a b : A) : inf a (imp b b) = a :=
  (brouwerian_adj_iff hAssoc hComm hMP hDist hAdj a b b).mp (by rw [hAssoc, hIdem])

private lemma brouwerian_topConst (a b : A) : imp a a = imp b b := by
  have h1 := brouwerian_leTop hAssoc hComm hIdem hMP hDist hAdj (imp a a) b
  have h2 := brouwerian_leTop hAssoc hComm hIdem hMP hDist hAdj (imp b b) a
  rw [← h1, hComm, h2]

private lemma brouwerian_imp_eq_top_iff (x y z : A) : imp x y = imp z z ↔ inf x y = x := by
  have htop := brouwerian_topConst hAssoc hComm hIdem hMP hDist hAdj x z
  have hle := brouwerian_leTop hAssoc hComm hIdem hMP hDist hAdj
  rw [← htop]
  constructor
  · intro h; rw [← hMP x y, h, hle]
  · intro h
    have h1 : inf (imp x x) (imp x y) = imp x x :=
      (brouwerian_adj_iff hAssoc hComm hMP hDist hAdj (imp x x) x y).mp
        (by rw [hComm (imp x x) x, hle x x, h])
    rw [← h1, hComm, hle]

private lemma brouwerian_sound_K (a b : A) :
    imp a (imp b a) = imp (imp a (imp b a)) (imp a (imp b a)) :=
  (brouwerian_imp_eq_top_iff hAssoc hComm hIdem hMP hDist hAdj _ _ _).mpr <|
    (brouwerian_adj_iff hAssoc hComm hMP hDist hAdj a b a).mp
      (by rw [hAssoc, hComm b a, ← hAssoc, hIdem])

private lemma brouwerian_sound_S (a b c : A) :
    inf (imp a (imp b c)) (imp (imp a b) (imp a c)) = imp a (imp b c) := by
  have hadj := brouwerian_adj_iff hAssoc hComm hMP hDist hAdj
  rw [← hadj, ← hadj]
  -- Step 1: let `L = ((a → (b → c)) ∧ (a → b)) ∧ a` and verify `L ≤ a`, `L ≤ a → b`, `L ≤ a → (b →
  -- c)`.
  let L := inf (inf (imp a (imp b c)) (imp a b)) a
  have ha : inf L a = L := by simp only [L, hAssoc, hIdem]
  have hab : inf L (imp a b) = L := by
    calc inf L (imp a b)
        = inf (inf (imp a (imp b c)) (imp a b)) (inf a (imp a b)) := by simp only [L, hAssoc]
      _ = inf (inf (inf (imp a (imp b c)) (imp a b)) (imp a b)) a := by
          rw [hComm a (imp a b), ← hAssoc]
      _ = L := by simp only [L, hAssoc, hIdem]
  have habc : inf L (imp a (imp b c)) = L := by
    calc inf L (imp a (imp b c))
        = inf (inf (imp a (imp b c)) (imp a b)) (inf a (imp a (imp b c))) := by
          simp only [L, hAssoc]
      _ = inf (imp a (imp b c)) (inf (imp a b) (inf (imp a (imp b c)) a)) := by
          rw [hAssoc, hComm a (imp a (imp b c))]
      _ = inf (imp a (imp b c)) (inf (imp a (imp b c)) (inf (imp a b) a)) := by
          rw [hComm (imp a b), hAssoc, hComm a (imp a b)]
      _ = inf (inf (imp a (imp b c)) (imp a (imp b c))) (inf (imp a b) a) := (hAssoc _ _ _).symm
      _ = L := by simp only [L, hIdem, hAssoc]
  -- Step 2: deduce `L ≤ b`, `L ≤ b → c`, and hence `L ≤ c` by modus ponens.
  have hb : inf L b = L := by
    calc inf L b = inf (inf L a) b := by rw [ha]
      _ = inf L (inf a b) := hAssoc _ _ _
      _ = inf L (inf a (imp a b)) := by rw [hMP]
      _ = inf (inf L a) (imp a b) := (hAssoc _ _ _).symm
      _ = L := by rw [ha, hab]
  have hbc : inf L (imp b c) = L := by
    calc inf L (imp b c) = inf (inf L a) (imp b c) := by rw [ha]
      _ = inf L (inf a (imp b c)) := hAssoc _ _ _
      _ = inf L (inf a (imp a (imp b c))) := by rw [hMP]
      _ = inf (inf L a) (imp a (imp b c)) := (hAssoc _ _ _).symm
      _ = L := by rw [ha, habc]
  calc inf (inf (inf (imp a (imp b c)) (imp a b)) a) c
      = inf L c := rfl
    _ = inf (inf L b) c := by rw [hb]
    _ = inf L (inf b c) := hAssoc _ _ _
    _ = inf L (inf b (imp b c)) := by rw [hMP]
    _ = inf (inf L b) (imp b c) := (hAssoc _ _ _).symm
    _ = L := by rw [hb, hbc]

private lemma brouwerian_sound_S' (a b c : A) :
    imp (imp a (imp b c)) (imp (imp a b) (imp a c)) =
      imp (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
        (imp (imp a (imp b c)) (imp (imp a b) (imp a c))) :=
  (brouwerian_imp_eq_top_iff hAssoc hComm hIdem hMP hDist hAdj _ _ _).mpr
    (brouwerian_sound_S hAssoc hComm hIdem hMP hDist hAdj a b c)

private lemma brouwerian_sound_conjI (a b : A) :
    imp a (imp b (inf a b)) = imp (imp a (imp b (inf a b))) (imp a (imp b (inf a b))) :=
  (brouwerian_imp_eq_top_iff hAssoc hComm hIdem hMP hDist hAdj _ _ _).mpr <|
    (brouwerian_adj_iff hAssoc hComm hMP hDist hAdj a b (inf a b)).mp (hIdem _)

private lemma brouwerian_sound_conjE1 (a b : A) :
    imp (inf a b) a = imp (imp (inf a b) a) (imp (inf a b) a) :=
  (brouwerian_imp_eq_top_iff hAssoc hComm hIdem hMP hDist hAdj _ _ _).mpr
    (by rw [hAssoc, hComm b a, ← hAssoc, hIdem])

private lemma brouwerian_sound_conjE2 (a b : A) :
    imp (inf a b) b = imp (imp (inf a b) b) (imp (inf a b) b) :=
  (brouwerian_imp_eq_top_iff hAssoc hComm hIdem hMP hDist hAdj _ _ _).mpr (by rw [hAssoc, hIdem])

private lemma brouwerian_sound_MP {a b : A} (ha : a = imp a a)
    (hab : imp a b = imp (imp a b) (imp a b)) : b = imp b b := by
  have hle := (brouwerian_imp_eq_top_iff hAssoc hComm hIdem hMP hDist hAdj a b (imp a b)).mp hab
  calc b = inf b (imp b b) := (brouwerian_leTop hAssoc hComm hIdem hMP hDist hAdj b b).symm
    _ = inf b (imp a a) := by rw [brouwerian_topConst hAssoc hComm hIdem hMP hDist hAdj b a]
    _ = inf b a := by rw [← ha]
    _ = inf a b := hComm b a
    _ = a := hle
    _ = imp a a := ha
    _ = imp b b := brouwerian_topConst hAssoc hComm hIdem hMP hDist hAdj a b

private lemma brouwerian_eq_of_biimp_top {a b : A}
    (h : inf (imp a b) (imp b a) = imp (inf (imp a b) (imp b a)) (inf (imp a b) (imp b a))) :
    a = b := by
  have hlt := brouwerian_leTop hAssoc hComm hIdem hMP hDist hAdj
  have htc := brouwerian_topConst hAssoc hComm hIdem hMP hDist hAdj
  have hie := brouwerian_imp_eq_top_iff hAssoc hComm hIdem hMP hDist hAdj
  let u := inf (imp a b) (imp b a)
  have hu : u = imp u u := h
  have hab_top : imp a b = imp a a := by
    calc imp a b = inf (imp a b) (imp u u) := (hlt (imp a b) u).symm
      _ = inf (imp a b) u := by rw [← hu]
      _ = inf (inf (imp a b) (imp a b)) (imp b a) := (hAssoc _ _ _).symm
      _ = inf (imp a b) (imp b a) := by rw [hIdem]
      _ = imp a a := hu.trans (htc u a)
  have hba_top : imp b a = imp b b := by
    calc imp b a = inf (imp b a) (imp u u) := (hlt (imp b a) u).symm
      _ = inf (imp b a) u := by rw [← hu]
      _ = inf (inf (imp b a) (imp b a)) (imp a b) := by
          dsimp only [u]; rw [hComm (imp a b), ← hAssoc]
      _ = inf (imp b a) (imp a b) := by rw [hIdem]
      _ = imp b b := by rw [hComm]; exact hu.trans (htc u b)
  rw [← (hie a b a).mp hab_top, hComm, (hie b a b).mp hba_top]

end BrouwerianAlg

/-- Algebraic inverse property for `brouwerianClass` with equivalence formula
`(p → q) ∧ (q → p)` and defining equation `p ≈ p → p`. -/
theorem satisfiesAlgInv_brouwerianClass :
    SatisfiesAlgInv brouwerianClass.{w'}
      (fun _ : Fin 1 ↦
        posImplConjInf (posImplConjImp (Term.var 0) (Term.var 1))
          (posImplConjImp (Term.var 1) (Term.var 0)))
      (fun _ : Fin 1 ↦ Term.var ())
      (fun _ : Fin 1 ↦ posImplConjImp (Term.var ()) (Term.var ())) := by
  intro A hA a b
  let _ := A.str
  obtain ⟨hAssoc, hComm, hIdem, hMP, hDist, hAdj⟩ := (mem_brouwerianClass_iff A).mp hA
  have hTC := brouwerian_topConst hAssoc hComm hIdem hMP hDist hAdj
  refine ⟨fun h ↦ ?_, fun h _ _ ↦ ?_⟩
  · have h00 := h 0 0
    simp only [realize_posImplConjInf, realize_posImplConjImp, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    exact brouwerian_eq_of_biimp_top hAssoc hComm hIdem hMP hDist hAdj h00
  · subst h
    simp only [realize_posImplConjInf, realize_posImplConjImp, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, hIdem]
    exact hTC a _

end BrouwerianVariety

/-! ### 4. Strong Algebraizability and EDPC for Brouwerian Semilattices -/

section AlgebraizationAndEDPC

private lemma pos_refl0 {P : Type w} [Infinite P] {a : posImplConjLang.Term P} :
    SetFmlaProvable (posImplConjCalculus P) (insert a ∅) a :=
  SetFmlaDeriv.refl _ (Set.mem_insert a ∅)

private lemma pos_rules_sound {P : Type w} [Infinite P] :
    let δ : Fin 1 → posImplConjLang.Term Unit := fun _ ↦ Term.var ()
    let ε : Fin 1 → posImplConjLang.Term Unit :=
      fun _ ↦ posImplConjImp (Term.var ()) (Term.var ())
    ∀ r ∈ (posImplConjCalculus P).schemas, ∀ i : Fin 1,
      EqSemantic brouwerianClass.{max w w'} (defEqsOfSet δ ε r.premises)
        ((δ i).applyUnary r.conclusion, (ε i).applyUnary r.conclusion) := by
  intro δ ε r hr i A hA v hv
  rw [Fin.eq_zero i]
  let _ := A.str
  obtain ⟨hAssoc, hComm, hIdem, hMP, hDist, hAdj⟩ := (mem_brouwerianClass_iff A).mp hA
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [δ, ε] <;> simp only [Term.applyUnary_var, posImplConjImp_applyUnary]
  · simp only [realize_posImplConjImp]
    exact brouwerian_sound_K hAssoc hComm hIdem hMP hDist hAdj _ _
  · simp only [realize_posImplConjImp]
    exact brouwerian_sound_S' hAssoc hComm hIdem hMP hDist hAdj _ _ _
  · simp only [realize_posImplConjImp, realize_posImplConjInf]
    exact brouwerian_sound_conjI hAssoc hComm hIdem hMP hDist hAdj _ _
  · simp only [realize_posImplConjImp, realize_posImplConjInf]
    exact brouwerian_sound_conjE1 hAssoc hComm hIdem hMP hDist hAdj _ _
  · simp only [realize_posImplConjImp, realize_posImplConjInf]
    exact brouwerian_sound_conjE2 hAssoc hComm hIdem hMP hDist hAdj _ _
  · have ha := hv _ (mem_defEqsOfSet_iff.mpr ⟨_, Or.inl rfl, 0, rfl⟩)
    have hab := hv _ (mem_defEqsOfSet_iff.mpr ⟨_, Or.inr rfl, 0, rfl⟩)
    dsimp only [δ, ε] at ha hab
    simp only [Term.applyUnary_var, posImplConjImp_applyUnary, realize_posImplConjImp,
      Term.realize_var] at ha hab
    simp only [realize_posImplConjImp, Term.realize_var]
    exact brouwerian_sound_MP hAssoc hComm hIdem hMP hDist hAdj ha hab

private lemma pos_brouwerianFinEqs_biimp {P : Type w} [Infinite P] :
    ∀ e ∈ brouwerianFinEqs, ∀ (σ : Fin e.1 → posImplConjLang.Term P),
      SetFmlaProvable (posImplConjCalculus P) ∅
        (posBiimp (e.2.1.subst σ) (e.2.2.subst σ)) := by
  intro e he σ
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [posImplConjInf_subst, Term.subst]
    exact pos_equiv_of_biimp
      (posImplConjCalculus_conjI
        (posImplConjCalculus_conjE1 (posImplConjCalculus_conjE1 pos_refl0))
        (posImplConjCalculus_conjI
          (posImplConjCalculus_conjE2 (posImplConjCalculus_conjE1 pos_refl0))
          (posImplConjCalculus_conjE2 pos_refl0)))
      (posImplConjCalculus_conjI
        (posImplConjCalculus_conjI
          (posImplConjCalculus_conjE1 pos_refl0)
          (posImplConjCalculus_conjE1 (posImplConjCalculus_conjE2 pos_refl0)))
        (posImplConjCalculus_conjE2 (posImplConjCalculus_conjE2 pos_refl0)))
  · simp only [posImplConjInf_subst, Term.subst]
    exact pos_equiv_of_biimp
      (posImplConjCalculus_conjI
        (posImplConjCalculus_conjE2 pos_refl0) (posImplConjCalculus_conjE1 pos_refl0))
      (posImplConjCalculus_conjI
        (posImplConjCalculus_conjE2 pos_refl0) (posImplConjCalculus_conjE1 pos_refl0))
  · simp only [posImplConjInf_subst, Term.subst]
    exact pos_equiv_of_biimp
      (posImplConjCalculus_conjE1 pos_refl0)
      (posImplConjCalculus_conjI pos_refl0 pos_refl0)
  · simp only [posImplConjInf_subst, posImplConjImp_subst, Term.subst]
    exact pos_equiv_of_biimp
      (posImplConjCalculus_conjI (posImplConjCalculus_conjE1 pos_refl0)
        (posImplConjCalculus_mp (posImplConjCalculus_conjE1 pos_refl0)
          (posImplConjCalculus_conjE2 pos_refl0)))
      (posImplConjCalculus_conjI (posImplConjCalculus_conjE1 pos_refl0)
        (posImplConjCalculus_mp (posImplConjCalculus_conjE2 pos_refl0)
          (posImplConjCalculus_axiom_K _ _ _)))
  · simp only [posImplConjImp_subst, posImplConjInf_subst, Term.subst]
    refine pos_equiv_of_biimp ?_ (pos_ded_mpr ?_)
    · exact posImplConjCalculus_conjI
        (pos_ded_mpr (posImplConjCalculus_conjE1
          (posImplConjCalculus_mp (SetFmlaDeriv.refl _ (Set.mem_insert _ _))
            (SetFmlaDeriv.mono pos_refl0 (Set.subset_insert _ _)))))
        (pos_ded_mpr (posImplConjCalculus_conjE2
          (posImplConjCalculus_mp (SetFmlaDeriv.refl _ (Set.mem_insert _ _))
            (SetFmlaDeriv.mono pos_refl0 (Set.subset_insert _ _)))))
    · have h0 := SetFmlaDeriv.mono (pos_refl0 (P := P)
        (a := posImplConjInf (posImplConjImp (σ 0) (σ 1)) (posImplConjImp (σ 0) (σ 2))))
        (Set.subset_insert (σ 0) _)
      have ha := SetFmlaDeriv.refl (posImplConjCalculus P) (Set.mem_insert (σ 0)
        (insert (posImplConjInf (posImplConjImp (σ 0) (σ 1)) (posImplConjImp (σ 0) (σ 2))) ∅))
      exact posImplConjCalculus_conjI
        (posImplConjCalculus_mp ha (posImplConjCalculus_conjE1 h0))
        (posImplConjCalculus_mp ha (posImplConjCalculus_conjE2 h0))
  · simp only [posImplConjInf_subst, posImplConjImp_subst, Term.subst]
    refine pos_equiv_of_biimp (posImplConjCalculus_conjE1 pos_refl0)
      (posImplConjCalculus_conjI pos_refl0 (pos_ded_mpr ?_))
    exact posImplConjCalculus_conjI (SetFmlaDeriv.mono pos_refl0 (Set.subset_insert _ _))
      (SetFmlaDeriv.refl _ (Set.mem_insert _ _))

/-- **Strong Algebraizability of Positive `{→, ∧}` Logic**: `posImplConjCalculus P` is strongly
algebraizable with equational variety `brouwerianClass.{max w w'}`, equivalence formula
`(p → q) ∧ (q → p)`, and defining equation `p ≈ p → p`. -/
theorem posImplConjCalculus_stronglyAlgebraizable {P : Type w} [Infinite P] :
    IsStronglyAlgebraizable (SetFmlaProvable (posImplConjCalculus P))
      brouwerianClass.{max w w'}
      (fun _ : Fin 1 ↦
        posImplConjInf (posImplConjImp (Term.var 0) (Term.var 1))
          (posImplConjImp (Term.var 1) (Term.var 0)))
      (fun _ : Fin 1 ↦ Term.var ())
      (fun _ : Fin 1 ↦ posImplConjImp (Term.var ()) (Term.var ())) := by
  let Δ : Fin 1 → posImplConjLang.Term (Fin 2) := fun _ ↦ posBiimp (Term.var 0) (Term.var 1)
  let δ : Fin 1 → posImplConjLang.Term Unit := fun _ ↦ Term.var ()
  let ε : Fin 1 → posImplConjLang.Term Unit := fun _ ↦ posImplConjImp (Term.var ()) (Term.var ())
  refine isStronglyAlgebraizable_modelsFinEquations_of_hilbert
    (posImplConjCalculus P) isFinitary_posImplConjCalculus brouwerianFinEqs
    Δ pos_hasEquivCongruence δ ε ?_ ?_ ?_ ?_ ?_
  · -- Step 1: `{φ} ⊢ Δ(δ(φ), ε(φ))`
    intro φ _ _
    rw [pos_applyBin_biimp]
    simp only [δ, ε, Term.applyUnary_var, posImplConjImp_applyUnary]
    exact pos_equiv_of_biimp (posImplConjCalculus_imp_self _ φ)
      (SetFmlaDeriv.refl _ (Set.mem_insert_of_mem _ rfl))
  · -- Step 2: `Δ(δ(φ), ε(φ)) ⊢ φ`
    intro φ
    have hmem : SetFmlaProvable (posImplConjCalculus P)
        (⋃ i : Fin 1, equivFmlSet Δ ((δ i).applyUnary φ) ((ε i).applyUnary φ))
        ((Δ 0).applyBin ((δ 0).applyUnary φ) ((ε 0).applyUnary φ)) :=
      SetFmlaDeriv.refl _ (Set.mem_iUnion.mpr ⟨0, ⟨0, rfl⟩⟩)
    have hconc : (Δ 0).applyBin ((δ 0).applyUnary φ) ((ε 0).applyUnary φ) =
        posBiimp φ (posImplConjImp φ φ) := by
      rw [pos_applyBin_biimp]
      simp only [δ, ε, Term.applyUnary_var, posImplConjImp_applyUnary]
    rw [hconc] at hmem
    exact posImplConjCalculus_mp (posImplConjCalculus_imp_self _ φ)
      (posImplConjCalculus_conjE2 hmem)
  · -- Step 3: Hilbert rule soundness wrt `δ ≈ ε`
    exact pos_rules_sound
  · -- Step 4: algebraic inverse property on `brouwerianClass`
    exact satisfiesAlgInv_brouwerianClass
  · -- Step 5: syntactic `Δ`-derivability of `brouwerianFinEqs`
    intro e he σ _
    rw [pos_applyBin_biimp]
    exact pos_brouwerianFinEqs_biimp e he σ

/-- **EDPC for Brouwerian Semilattices**: the equational variety `brouwerianClass.{w'}` has
Equationally Definable Principal Congruences (`HasEDPC`). -/
theorem hasEDPC_brouwerianClass : HasEDPC brouwerianClass.{w'} :=
  let _ := isSetFmlaLogic_posImplConjCalculus (P := ℕ)
  hasEDPC_of_hasMultiDedProp isEquationalVariety_brouwerianClass
    (posImplConjCalculus_stronglyAlgebraizable.{0, w'} (P := ℕ)).1
    (HasMultiDedProp.of_hasDedProp posImplConjCalculus_hasDedProp)

end AlgebraizationAndEDPC

/-! ### 5. Non-Vacuity Witness -/

section NonVacuity

private local instance instPosImplConjStructULiftBool :
    posImplConjLang.Structure (ULift.{w'} Bool) where
  funMap {n} f x :=
    match n, f with
    | 2, .imp => ULift.up (!(x 0).down || (x 1).down)
    | 2, .inf => ULift.up ((x 0).down && (x 1).down)
  RelMap r _ := Empty.elim r

example : ∃ A ∈ brouwerianClass.{w'}, Nontrivial A := by
  refine ⟨Bundled.of (ULift.{w'} Bool), (mem_brouwerianClass_iff _).mpr ?_,
    inferInstanceAs (Nontrivial (ULift.{w'} Bool))⟩
  refine ⟨fun a b c ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, fun a b c ↦ ?_, fun a b ↦ ?_⟩ <;>
    apply ULift.ext
  · change ((a.down && b.down) && c.down) = (a.down && (b.down && c.down))
    cases a.down <;> cases b.down <;> cases c.down <;> rfl
  · change (a.down && b.down) = (b.down && a.down)
    cases a.down <;> cases b.down <;> rfl
  · change (a.down && a.down) = a.down
    cases a.down <;> rfl
  · change (a.down && (!a.down || b.down)) = (a.down && b.down)
    cases a.down <;> cases b.down <;> rfl
  · change (!a.down || (b.down && c.down)) = ((!a.down || b.down) && (!a.down || c.down))
    cases a.down <;> cases b.down <;> cases c.down <;> rfl
  · change (a.down && (!b.down || (a.down && b.down))) = a.down
    cases a.down <;> cases b.down <;> rfl

end NonVacuity

end PaperLib.AlgebraicLogic
