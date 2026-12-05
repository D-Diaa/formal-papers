/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Intuitionistic.Predicate.Completeness
public import PaperLib.Logic.Modal.Quantified.Completeness

/-!
# Gödel–McKinsey–Tarski Modal Embedding of First-Order Intuitionistic Logic into $\mathbf{QS4}$

Formalizes the Gödel–McKinsey–Tarski modal box translation `gmt` from first-order intuitionistic
bounded formulas (`L.IntBoundedFormula α n`) into quantified modal bounded formulas
(`QuantifiedModal.BoundedFormula L α n`) over an arbitrary first-order language
`L : FirstOrder.Language.{u, v}` and free-variable type `α : Type u'`, and proves full syntactic
and semantic faithfulness (`⊢_QS4 g(φ) ↔ ⊢_∀INT φ`), all under standard Lean axioms:

1. **Syntactic Translation (`PaperLib.IntuitionisticPredicate.gmt`)**: prefixes `box` to atomic
   relations, implications, and universal quantifiers while mapping `falsum`, `and`, `or`, and `ex`
   homomorphically via classical modal connectives.
2. **Syntactic Naturality, Injectivity, and Conjunctions**: `freeVarFinset_gmt`, commutation with
   `castLE`, `liftAt`, `liftSentence`, `relabel`, `subst`, `substBound`, `substIdx`, `substLast`,
   `openVar`, and `abstractVar`, syntactic injectivity (`gmt_injective`), and finite conjunction
   bi-implication (`provable_gmt_bigAnd_biimp`).
3. **`QS4`-Persistence and Forward Translation**: `provableS4_gmt_imp_box` (`⊢_QS4 g(φ) → □g(φ)`),
   `provableS4_gmt_of_provable`, and `provableS4_gmt_of_empty`.
4. **Intuitionistic-to-`QS4` Kripke Bridge**: `toModalS4Carrier` turning an expanding-domain
   intuitionistic Kripke carrier into an expanding-domain `QS4` Kripke carrier (`IsQS4`) with the
   forcing-to-satisfaction identity `forces_iff_satisfies_toModalS4_gmt`.
5. **Full Faithfulness and Separation Witness**: `gmt_faithfulness_tfae` and pairwise equivalences
   at arbitrary bound depth `n`, open-assumption strong faithfulness
   (`openDerivableIPC_strong_faithfulness_tfae`), closed-sentence theory faithfulness
   (`provable_iff_provableS4_gmt_of_closed`), and a `propZeroLang` separation witness for classical
   excluded middle (`p ∨ ¬p`).

## Main definitions

- `PaperLib.IntuitionisticPredicate.gmt`: Gödel–McKinsey–Tarski modal box translation.
- `PaperLib.IntuitionisticPredicate.toModalS4Carrier`: `QS4` carrier induced by a preorder
  intuitionistic Kripke carrier.
- `PaperLib.IntuitionisticPredicate.intPropZeroAtom`: intuitionistic `0`-ary proposition symbol `p`
  over `QuantifiedModal.propZeroLang`.

## Main results

- `PaperLib.IntuitionisticPredicate.freeVarFinset_gmt`, `gmt_castLE`, `gmt_liftAt`,
  `gmt_liftSentence`, `gmt_relabel`, `gmt_subst`, `gmt_substBound`, `gmt_substIdx`,
  `gmt_substLast`, `gmt_openVar`, `gmt_abstractVar`, `gmt_injective`,
  `provable_gmt_bigAnd_biimp`: syntactic naturality, injectivity, and conjunction equivalence.
- `PaperLib.IntuitionisticPredicate.provableS4_gmt_imp_box`, `provableS4_gmt_of_provable`:
  `QS4`-persistence and forward derivation preservation.
- `PaperLib.IntuitionisticPredicate.forces_iff_satisfies_toModalS4_gmt`,
  `validInKripke_iff_validIn_toModalS4_gmt`: Kripke semantic bridge.
- `PaperLib.IntuitionisticPredicate.gmt_faithfulness_tfae`, `provable_iff_provableS4_gmt`,
  `openDerivableIPC_iff_openDerivableQS4_gmt`, `openDerivableIPC_strong_faithfulness_tfae`,
  `provable_iff_provableS4_gmt_of_closed`, `provableS4_propZero_em`,
  `not_provableS4_gmt_intPropZero_em`, `not_provable_intPropZero_em`: full faithfulness and
  excluded-middle separation.

## References

- A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd ed., Cambridge Tracts in
  Theoretical Computer Science **43**, Cambridge University Press, 2000, §9.2 (Theorem 9.2.8),
  ISBN 978-0-521-77911-1.
- G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996,
  doi:10.4324/9780203028100.
- M. Fitting and R. L. Mendelsohn, *First-Order Modal Logic*, Kluwer Academic Publishers, 1998,
  ISBN 978-0-7923-5334-8.

## Tags

intuitionistic predicate logic, quantified modal logic, QS4, Godel-McKinsey-Tarski translation,
Kripke semantics, faithfulness
-/

public section

universe u u' v v' w z

namespace PaperLib

namespace IntuitionisticPredicate

open FirstOrder FirstOrder.Language
open QuantifiedModal

/-! ### 1. The Gödel–McKinsey–Tarski Translation `gmt` -/

section Translation

variable {L : Language.{u, v}} {α : Type u'}

/-- The Gödel–McKinsey–Tarski modal box translation `g : L.IntBoundedFormula α n →
QuantifiedModal.BoundedFormula L α n` sending `⊥ ↦ ⊥`, `R(t) ↦ □R(t)`, `∧, ∨, ∃`
homomorphically, `φ → ψ ↦ □(g(φ) → g(ψ))`, and `∀φ ↦ □∀g(φ)`. -/
@[expose] def gmt :
    ∀ {n : ℕ}, L.IntBoundedFormula α n → QuantifiedModal.BoundedFormula L α n
  | _, .falsum => .falsum
  | _, .rel R ts => (QuantifiedModal.BoundedFormula.rel R ts).box
  | _, .and φ ψ => (gmt φ).and (gmt ψ)
  | _, .or φ ψ => (gmt φ).or (gmt ψ)
  | _, .imp φ ψ => ((gmt φ).imp (gmt ψ)).box
  | _, .all φ => (gmt φ).all.box
  | _, .ex φ => (gmt φ).ex

section Clauses

variable {n : ℕ}

/-- Definitional unfolding of `PaperLib.IntuitionisticPredicate.gmt`. -/
@[grind =] lemma gmt_def (φ : L.IntBoundedFormula α n) :
    gmt φ = IntBoundedFormula.casesOn φ
      .falsum
      (fun R ts ↦ (QuantifiedModal.BoundedFormula.rel R ts).box)
      (fun φ₁ φ₂ ↦ (gmt φ₁).and (gmt φ₂))
      (fun φ₁ φ₂ ↦ (gmt φ₁).or (gmt φ₂))
      (fun φ₁ φ₂ ↦ ((gmt φ₁).imp (gmt φ₂)).box)
      (fun ψ ↦ (gmt ψ).all.box)
      (fun ψ ↦ (gmt ψ).ex) := by cases φ <;> rfl

@[simp, grind =] theorem gmt_falsum :
    gmt (IntBoundedFormula.falsum : L.IntBoundedFormula α n) =
      QuantifiedModal.BoundedFormula.falsum := rfl

@[simp, grind =] theorem gmt_bot :
    gmt (⊥ : L.IntBoundedFormula α n) = (⊥ : QuantifiedModal.BoundedFormula L α n) := rfl

@[simp, grind =] theorem gmt_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    gmt (IntBoundedFormula.rel R ts) = (QuantifiedModal.BoundedFormula.rel R ts).box := rfl

@[simp, grind =] theorem gmt_and (φ ψ : L.IntBoundedFormula α n) :
    gmt (φ.and ψ) = (gmt φ).and (gmt ψ) := rfl

@[simp, grind =] theorem gmt_or (φ ψ : L.IntBoundedFormula α n) :
    gmt (φ.or ψ) = (gmt φ).or (gmt ψ) := rfl

@[simp, grind =] theorem gmt_imp (φ ψ : L.IntBoundedFormula α n) :
    gmt (φ.imp ψ) = ((gmt φ).imp (gmt ψ)).box := rfl

@[simp, grind =] theorem gmt_all (φ : L.IntBoundedFormula α (n + 1)) :
    gmt φ.all = (gmt φ).all.box := rfl

@[simp, grind =] theorem gmt_ex (φ : L.IntBoundedFormula α (n + 1)) :
    gmt φ.ex = (gmt φ).ex := rfl

@[simp, grind =] theorem gmt_top :
    gmt (IntBoundedFormula.top : L.IntBoundedFormula α n) =
      QuantifiedModal.BoundedFormula.top.box := by
  rw [IntBoundedFormula.top_def, gmt_imp, gmt_falsum, QuantifiedModal.BoundedFormula.top_def]

@[simp, grind =] theorem gmt_neg (φ : L.IntBoundedFormula α n) :
    gmt φ.neg = (gmt φ).neg.box := by
  rw [IntBoundedFormula.neg_def, gmt_imp, gmt_falsum, QuantifiedModal.BoundedFormula.neg_def]

@[simp, grind =] theorem gmt_biimp (φ ψ : L.IntBoundedFormula α n) :
    gmt (φ.biimp ψ) = (((gmt φ).imp (gmt ψ)).box).and (((gmt ψ).imp (gmt φ)).box) := by
  rw [IntBoundedFormula.biimp_def, gmt_and, gmt_imp, gmt_imp]

end Clauses

end Translation

/-! ### 2. Syntactic Naturality, Injectivity, and Finite Conjunctions -/

section SyntacticNaturality

variable {L : Language.{u, v}} {α : Type u'} {β : Type v'}

/-- `gmt` preserves finite free-variable supports `freeVarFinset`. -/
@[simp, grind =] theorem freeVarFinset_gmt [DecidableEq α] :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n), (gmt φ).freeVarFinset = φ.freeVarFinset
  | _, .falsum => rfl
  | _, .rel _ _ => rfl
  | _, .and φ ψ => by simp [freeVarFinset_gmt φ, freeVarFinset_gmt ψ]
  | _, .or φ ψ => by simp [freeVarFinset_gmt φ, freeVarFinset_gmt ψ]
  | _, .imp φ ψ => by simp [freeVarFinset_gmt φ, freeVarFinset_gmt ψ]
  | _, .all φ => by simp [freeVarFinset_gmt φ]
  | _, .ex φ => by simp [freeVarFinset_gmt φ]

/-- `gmt` commutes strictly with bound weakening `castLE`. -/
@[simp, grind =] theorem gmt_castLE :
    ∀ {m n : ℕ} (h : m ≤ n) (φ : L.IntBoundedFormula α m),
      gmt (φ.castLE h) = (gmt φ).castLE h
  | _, _, _, .falsum => rfl
  | _, _, _, .rel _ _ => rfl
  | _, _, h, .and φ ψ => by simp [gmt_castLE h φ, gmt_castLE h ψ]
  | _, _, h, .or φ ψ => by simp [gmt_castLE h φ, gmt_castLE h ψ]
  | _, _, h, .imp φ ψ => by simp [gmt_castLE h φ, gmt_castLE h ψ]
  | _, _, h, .all φ => by simp [gmt_castLE (Nat.add_le_add_right h 1) φ]
  | _, _, h, .ex φ => by
      simp [BoundedFormula.ex_def, gmt_castLE (Nat.add_le_add_right h 1) φ]

/-- `gmt` commutes strictly with bound-level lifting `liftAt`. -/
@[simp, grind =] theorem gmt_liftAt (n' m : ℕ) :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n), gmt (φ.liftAt n' m) = (gmt φ).liftAt n' m
  | _, .falsum => rfl
  | _, .rel _ _ => rfl
  | _, .and φ ψ => by simp [gmt_liftAt n' m φ, gmt_liftAt n' m ψ]
  | _, .or φ ψ => by simp [gmt_liftAt n' m φ, gmt_liftAt n' m ψ]
  | _, .imp φ ψ => by simp [gmt_liftAt n' m φ, gmt_liftAt n' m ψ]
  | _, .all φ => by simp [gmt_liftAt n' m φ]
  | _, .ex φ => by
      simp [BoundedFormula.ex_def, gmt_liftAt n' m φ]

/-- `gmt` commutes strictly with `liftSentence n`. -/
@[simp, grind =] theorem gmt_liftSentence :
    ∀ (n : ℕ) (σ : L.IntFormula α),
      gmt (IntBoundedFormula.liftSentence n σ) = BoundedFormula.liftSentence n (gmt σ)
  | 0, _ => rfl
  | n + 1, σ => by
      simp [IntBoundedFormula.liftSentence_succ, BoundedFormula.liftSentence_succ,
        gmt_liftSentence n σ]

/-- `gmt` commutes strictly with free-variable relabeling `relabel`. -/
@[simp, grind =] theorem gmt_relabel (g : α → β) :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n), gmt (φ.relabel g) = (gmt φ).relabel g
  | _, .falsum => rfl
  | _, .rel _ _ => rfl
  | _, .and φ ψ => by simp [gmt_relabel g φ, gmt_relabel g ψ]
  | _, .or φ ψ => by simp [gmt_relabel g φ, gmt_relabel g ψ]
  | _, .imp φ ψ => by simp [gmt_relabel g φ, gmt_relabel g ψ]
  | _, .all φ => by simp [gmt_relabel g φ]
  | _, .ex φ => by simp [gmt_relabel g φ]

/-- `gmt` commutes strictly with free-variable substitution `subst`. -/
@[simp, grind =] theorem gmt_subst :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n) (f : α → L.Term β),
      gmt (φ.subst f) = (gmt φ).subst f
  | _, .falsum, _ => rfl
  | _, .rel _ _, _ => rfl
  | _, .and φ ψ, f => by simp [gmt_subst φ f, gmt_subst ψ f]
  | _, .or φ ψ, f => by simp [gmt_subst φ f, gmt_subst ψ f]
  | _, .imp φ ψ, f => by simp [gmt_subst φ f, gmt_subst ψ f]
  | _, .all φ, f => by simp [gmt_subst φ f]
  | _, .ex φ, f => by simp [gmt_subst φ f]

private lemma termSubstBound_eq {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (t : L.Term (α ⊕ Fin n)) :
    Term.substBound ρ t = BoundedFormula.termSubstBound ρ t := by
  induction t with
  | var z => rcases z with a | i <;> rfl
  | func f ts ih =>
    rw [Term.substBound_func, BoundedFormula.termSubstBound_func]
    exact congrArg (Term.func f) (funext ih)

/-- `gmt` commutes strictly with simultaneous bound substitution `substBound`. -/
@[simp, grind =] theorem gmt_substBound :
    ∀ {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m)) (φ : L.IntBoundedFormula α n),
      gmt (φ.substBound ρ) = (gmt φ).substBound ρ
  | _, _, _, .falsum => rfl
  | _, _, ρ, .rel R ts => by
      simp [IntBoundedFormula.substBound_rel, BoundedFormula.substBound_rel, termSubstBound_eq]
  | _, _, ρ, .and φ ψ => by simp [gmt_substBound ρ φ, gmt_substBound ρ ψ]
  | _, _, ρ, .or φ ψ => by simp [gmt_substBound ρ φ, gmt_substBound ρ ψ]
  | _, _, ρ, .imp φ ψ => by simp [gmt_substBound ρ φ, gmt_substBound ρ ψ]
  | _, _, ρ, .all φ => by simp [gmt_substBound _ φ]
  | _, _, ρ, .ex φ => by simp [gmt_substBound _ φ]

private lemma substIdxVar_eq {k n : ℕ} (hk : k ≤ n) (u : L.Term (α ⊕ Fin k)) :
    (IntBoundedFormula.substIdxVar hk u : α ⊕ Fin (n + 1) → L.Term (α ⊕ Fin n)) =
      BoundedFormula.substIdxVar hk u := by
  funext z; cases z with
  | inl _ => rfl
  | inr i => rfl

/-- `gmt` commutes strictly with single-index substitution `substIdx`. -/
@[simp, grind =] theorem gmt_substIdx :
    ∀ {k n : ℕ} (hk : k ≤ n) (φ : L.IntBoundedFormula α (n + 1)) (u : L.Term (α ⊕ Fin k)),
      gmt (φ.substIdx hk u) = (gmt φ).substIdx hk u
  | _, _, _, .falsum, _ => by simp
  | _, _, hk, .rel R ts, u => by
      simp [IntBoundedFormula.substIdx_rel, BoundedFormula.substIdx_rel, substIdxVar_eq hk u]
  | _, _, hk, .and φ ψ, u => by
      simp [BoundedFormula.and_def, BoundedFormula.neg_def, gmt_substIdx hk φ u,
        gmt_substIdx hk ψ u]
  | _, _, hk, .or φ ψ, u => by
      simp [BoundedFormula.or_def, BoundedFormula.neg_def, gmt_substIdx hk φ u,
        gmt_substIdx hk ψ u]
  | _, _, hk, .imp φ ψ, u => by simp [gmt_substIdx hk φ u, gmt_substIdx hk ψ u]
  | _, _, hk, .all φ, u => by
      simp [IntBoundedFormula.substIdx_all, BoundedFormula.substIdx_all,
        gmt_substIdx (hk.trans (Nat.le_succ _)) φ u]
  | _, _, hk, .ex φ, u => by
      simp [BoundedFormula.ex_def, BoundedFormula.neg_def,
        gmt_substIdx (hk.trans (Nat.le_succ _)) φ u]

/-- `gmt` commutes strictly with outermost bound-variable substitution `substLast`. -/
@[simp, grind =] theorem gmt_substLast {k : ℕ} (φ : L.IntBoundedFormula α (k + 1))
    (u : L.Term (α ⊕ Fin k)) : gmt (φ.substLast u) = (gmt φ).substLast u :=
  gmt_substIdx le_rfl φ u

/-- `gmt` commutes strictly with opening the outermost bound variable `openVar`. -/
@[simp, grind =] theorem gmt_openVar {n : ℕ} (x : α) (φ : L.IntBoundedFormula α (n + 1)) :
    gmt (φ.openVar x) = (gmt φ).openVar x :=
  gmt_substLast φ (Term.var (.inl x))

private lemma abstractIdxVar_eq [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α) :
    (IntBoundedFormula.abstractIdxVar (α := α) hk x : α ⊕ Fin n → α ⊕ Fin (n + 1)) =
      BoundedFormula.abstractIdxVar hk x := by
  funext z; cases z with
  | inl _ => rfl
  | inr i => rfl

private lemma gmt_abstractIdx [DecidableEq α] :
    ∀ {k n : ℕ} (hk : k ≤ n) (x : α) (φ : L.IntBoundedFormula α n),
      gmt (φ.abstractIdx hk x) = (gmt φ).abstractIdx hk x
  | _, _, _, _, .falsum => rfl
  | _, _, hk, x, .rel R ts => by
      simp only [gmt_rel, IntBoundedFormula.abstractIdx, BoundedFormula.abstractIdx,
        abstractIdxVar_eq hk x]
  | _, _, hk, x, .and φ ψ => by
      simp [IntBoundedFormula.abstractIdx, BoundedFormula.and_def, BoundedFormula.neg_def,
        BoundedFormula.abstractIdx, gmt_abstractIdx hk x φ, gmt_abstractIdx hk x ψ]
  | _, _, hk, x, .or φ ψ => by
      simp [IntBoundedFormula.abstractIdx, BoundedFormula.or_def, BoundedFormula.neg_def,
        BoundedFormula.abstractIdx, gmt_abstractIdx hk x φ, gmt_abstractIdx hk x ψ]
  | _, _, hk, x, .imp φ ψ => by
      simp [IntBoundedFormula.abstractIdx, BoundedFormula.abstractIdx,
        gmt_abstractIdx hk x φ, gmt_abstractIdx hk x ψ]
  | _, _, hk, x, .all φ => by
      simp [IntBoundedFormula.abstractIdx, BoundedFormula.abstractIdx,
        gmt_abstractIdx (hk.trans (Nat.le_succ _)) x φ]
  | _, _, hk, x, .ex φ => by
      simp [IntBoundedFormula.abstractIdx, BoundedFormula.ex_def, BoundedFormula.neg_def,
        BoundedFormula.abstractIdx, gmt_abstractIdx (hk.trans (Nat.le_succ _)) x φ]

/-- `gmt` commutes strictly with free-variable abstraction `abstractVar`. -/
@[simp, grind =] theorem gmt_abstractVar [DecidableEq α] {n : ℕ} (x : α)
    (φ : L.IntBoundedFormula α n) :
    gmt (φ.abstractVar x) = (gmt φ).abstractVar x :=
  gmt_abstractIdx le_rfl x φ

private lemma gmt_injective_aux :
    ∀ {n : ℕ} (φ ψ : L.IntBoundedFormula α n), gmt φ = gmt ψ → φ = ψ
  | _, .falsum, .falsum, _ => rfl
  | _, .falsum, .rel _ _, h => by simp [gmt] at h
  | _, .falsum, .and _ _, h => by simp [gmt, BoundedFormula.and_def, BoundedFormula.neg_def] at h
  | _, .falsum, .or _ _, h => by simp [gmt, BoundedFormula.or_def, BoundedFormula.neg_def] at h
  | _, .falsum, .imp _ _, h => by simp [gmt] at h
  | _, .falsum, .all _, h => by simp [gmt] at h
  | _, .falsum, .ex _, h => by simp [gmt, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .rel _ _, .falsum, h => by simp [gmt] at h
  | _, .rel R₁ ts₁, .rel R₂ ts₂, h => by
      simp only [gmt, BoundedFormula.box.injEq, QuantifiedModal.BoundedFormula.rel.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
  | _, .rel _ _, .and _ _, h => by simp [gmt, BoundedFormula.and_def, BoundedFormula.neg_def] at h
  | _, .rel _ _, .or _ _, h => by simp [gmt, BoundedFormula.or_def, BoundedFormula.neg_def] at h
  | _, .rel _ _, .imp _ _, h => by simp [gmt] at h
  | _, .rel _ _, .all _, h => by simp [gmt] at h
  | _, .rel _ _, .ex _, h => by simp [gmt, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .and _ _, .falsum, h => by simp [gmt, BoundedFormula.and_def, BoundedFormula.neg_def] at h
  | _, .and _ _, .rel _ _, h => by simp [gmt, BoundedFormula.and_def, BoundedFormula.neg_def] at h
  | _, .and φ₁ φ₂, .and ψ₁ ψ₂, h => by
      simp only [gmt, BoundedFormula.and_inj] at h
      rw [gmt_injective_aux φ₁ ψ₁ h.1, gmt_injective_aux φ₂ ψ₂ h.2]
  | _, .and _ _, .or _ _, h => by
      simp [gmt, BoundedFormula.and_def, BoundedFormula.or_def, BoundedFormula.neg_def] at h
  | _, .and _ _, .imp _ _, h => by simp [gmt, BoundedFormula.and_def, BoundedFormula.neg_def] at h
  | _, .and _ _, .all _, h => by simp [gmt, BoundedFormula.and_def, BoundedFormula.neg_def] at h
  | _, .and _ _, .ex _, h => by
      simp [gmt, BoundedFormula.and_def, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .or _ _, .falsum, h => by simp [gmt, BoundedFormula.or_def, BoundedFormula.neg_def] at h
  | _, .or _ _, .rel _ _, h => by simp [gmt, BoundedFormula.or_def, BoundedFormula.neg_def] at h
  | _, .or _ _, .and _ _, h => by
      simp [gmt, BoundedFormula.and_def, BoundedFormula.or_def, BoundedFormula.neg_def] at h
  | _, .or φ₁ φ₂, .or ψ₁ ψ₂, h => by
      simp only [gmt, BoundedFormula.or_inj] at h
      rw [gmt_injective_aux φ₁ ψ₁ h.1, gmt_injective_aux φ₂ ψ₂ h.2]
  | _, .or _ _, .imp _ _, h => by simp [gmt, BoundedFormula.or_def, BoundedFormula.neg_def] at h
  | _, .or _ _, .all _, h => by simp [gmt, BoundedFormula.or_def, BoundedFormula.neg_def] at h
  | _, .or _ _, .ex _, h => by
      simp [gmt, BoundedFormula.or_def, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .imp _ _, .falsum, h => by simp [gmt] at h
  | _, .imp _ _, .rel _ _, h => by simp [gmt] at h
  | _, .imp _ _, .and _ _, h => by simp [gmt, BoundedFormula.and_def, BoundedFormula.neg_def] at h
  | _, .imp _ _, .or _ _, h => by simp [gmt, BoundedFormula.or_def, BoundedFormula.neg_def] at h
  | _, .imp φ₁ φ₂, .imp ψ₁ ψ₂, h => by
      simp only [gmt, BoundedFormula.box.injEq, QuantifiedModal.BoundedFormula.imp.injEq] at h
      rw [gmt_injective_aux φ₁ ψ₁ h.1, gmt_injective_aux φ₂ ψ₂ h.2]
  | _, .imp _ _, .all _, h => by simp [gmt] at h
  | _, .imp _ _, .ex _, h => by simp [gmt, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .all _, .falsum, h => by simp [gmt] at h
  | _, .all _, .rel _ _, h => by simp [gmt] at h
  | _, .all _, .and _ _, h => by simp [gmt, BoundedFormula.and_def, BoundedFormula.neg_def] at h
  | _, .all _, .or _ _, h => by simp [gmt, BoundedFormula.or_def, BoundedFormula.neg_def] at h
  | _, .all _, .imp _ _, h => by simp [gmt] at h
  | _, .all φ, .all ψ, h => by
      simp only [gmt, BoundedFormula.box.injEq, QuantifiedModal.BoundedFormula.all.injEq] at h
      rw [gmt_injective_aux φ ψ h]
  | _, .all _, .ex _, h => by simp [gmt, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .ex _, .falsum, h => by simp [gmt, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .ex _, .rel _ _, h => by simp [gmt, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .ex _, .and _ _, h => by
      simp [gmt, BoundedFormula.and_def, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .ex _, .or _ _, h => by
      simp [gmt, BoundedFormula.or_def, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .ex _, .imp _ _, h => by simp [gmt, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .ex _, .all _, h => by simp [gmt, BoundedFormula.ex_def, BoundedFormula.neg_def] at h
  | _, .ex φ, .ex ψ, h => by
      simp only [gmt, BoundedFormula.ex_inj] at h
      rw [gmt_injective_aux φ ψ h]

/-- Syntactic injectivity of `gmt`: `g(φ) = g(ψ) → φ = ψ`. -/
theorem gmt_injective {n : ℕ} :
    Function.Injective (gmt : L.IntBoundedFormula α n → QuantifiedModal.BoundedFormula L α n) :=
  fun φ ψ h ↦ gmt_injective_aux φ ψ h

/-- Syntactic injectivity biconditional `g(φ) = g(ψ) ↔ φ = ψ`. -/
@[simp] theorem gmt_inj {n : ℕ} (φ ψ : L.IntBoundedFormula α n) :
    gmt φ = gmt ψ ↔ φ = ψ :=
  gmt_injective.eq_iff

private abbrev pvG {k : ℕ} (i : Fin k) : _root_.PropForm (Fin k) := _root_.PropForm.var i

private lemma modal_taut {k : ℕ} {S : ModalSystemSpec} {A : Set (QuantifiedModal.Formula L α)}
    {n : ℕ} (v : Fin k → QuantifiedModal.BoundedFormula L α n) (θ : _root_.PropForm (Fin k))
    (h : ∀ w : Fin k → Bool, θ.eval w = true) :
    BoundedFormula.Provable S A (BoundedFormula.PropForm.toModalFormula v θ) :=
  BoundedFormula.Provable.of_propForm_semanticEntails v (fun w _ ↦ h w)
    (fun _ hm ↦ False.elim (Set.notMem_empty _ hm))

private abbrev propAnd {k : ℕ} (a b : _root_.PropForm (Fin k)) : _root_.PropForm (Fin k) :=
  (a.imp (b.imp .bot)).imp .bot

private abbrev propOr {k : ℕ} (a b : _root_.PropForm (Fin k)) : _root_.PropForm (Fin k) :=
  (a.imp .bot).imp b

/-- Finite conjunction equivalence in any modal system `S`: `⊢_S g(⋀ fs) ↔ ⋀ (fs.map g)`. -/
theorem provable_gmt_bigAnd_biimp (S : ModalSystemSpec) (A : Set (QuantifiedModal.Formula L α))
    {n : ℕ} :
    ∀ (fs : List (L.IntBoundedFormula α n)),
      BoundedFormula.Provable S A
        ((gmt (IntBoundedFormula.bigAnd fs)).biimp (BoundedFormula.bigAnd (fs.map gmt)))
  | [] => by
      refine BoundedFormula.Provable.biimp_intro ?_ ?_
      · exact .mp (.propI1 BoundedFormula.top _) BoundedFormula.Provable.top
      · exact .mp (.propI1 BoundedFormula.top.box _) (.nec BoundedFormula.Provable.top)
  | σ :: fs => by
      have ih := provable_gmt_bigAnd_biimp S A fs
      have hl := BoundedFormula.Provable.biimp_elim_left ih
      have hr := BoundedFormula.Provable.biimp_elim_right ih
      have hcongr_l : BoundedFormula.Provable S A
          (((gmt (IntBoundedFormula.bigAnd fs)).imp (BoundedFormula.bigAnd (fs.map gmt))).imp
            (((gmt σ).and (gmt (IntBoundedFormula.bigAnd fs))).imp
              ((gmt σ).and (BoundedFormula.bigAnd (fs.map gmt))))) := by
        simpa [BoundedFormula.and_def, BoundedFormula.neg_def] using modal_taut
          ![gmt σ, gmt (IntBoundedFormula.bigAnd fs), BoundedFormula.bigAnd (fs.map gmt)]
          (((pvG 1).imp (pvG 2)).imp ((propAnd (pvG 0) (pvG 1)).imp (propAnd (pvG 0) (pvG 2))))
          (by decide)
      have hcongr_r : BoundedFormula.Provable S A
          (((BoundedFormula.bigAnd (fs.map gmt)).imp (gmt (IntBoundedFormula.bigAnd fs))).imp
            (((gmt σ).and (BoundedFormula.bigAnd (fs.map gmt))).imp
              ((gmt σ).and (gmt (IntBoundedFormula.bigAnd fs))))) := by
        simpa [BoundedFormula.and_def, BoundedFormula.neg_def] using modal_taut
          ![gmt σ, BoundedFormula.bigAnd (fs.map gmt), gmt (IntBoundedFormula.bigAnd fs)]
          (((pvG 1).imp (pvG 2)).imp ((propAnd (pvG 0) (pvG 1)).imp (propAnd (pvG 0) (pvG 2))))
          (by decide)
      simpa using BoundedFormula.Provable.biimp_intro (.mp hcongr_l hl) (.mp hcongr_r hr)

end SyntacticNaturality

/-! ### 3. `QS4`-Persistence and Forward Derivation Translation -/

section ForwardTranslation

variable {L : Language.{u, v}} {α : Type u'}

/-- `QS4`-persistence of translated formulas: `A ⊢_QS4 g(φ) → □g(φ)` at every depth `n`. -/
theorem provableS4_gmt_imp_box {A : Set (QuantifiedModal.Formula L α)} :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n),
      BoundedFormula.ProvableS4 A ((gmt φ).imp (gmt φ).box)
  | _, .falsum => BoundedFormula.Provable.efq _
  | _, .rel _ _ => BoundedFormula.Provable.axiom4 rfl _
  | _, .imp _ _ => BoundedFormula.Provable.axiom4 rfl _
  | _, .all _ => BoundedFormula.Provable.axiom4 rfl _
  | _, .and φ ψ => by
      have ih₁ := provableS4_gmt_imp_box (A := A) φ
      have ih₂ := provableS4_gmt_imp_box (A := A) ψ
      have hcomb : BoundedFormula.ProvableS4 A
          (((gmt φ).imp (gmt φ).box).imp (((gmt ψ).imp (gmt ψ).box).imp
            (((gmt φ).and (gmt ψ)).imp ((gmt φ).box.and (gmt ψ).box)))) := by
        simpa [BoundedFormula.provableS4_def, BoundedFormula.and_def, BoundedFormula.neg_def] using
          modal_taut ![gmt φ, (gmt φ).box, gmt ψ, (gmt ψ).box]
            (((pvG 0).imp (pvG 1)).imp (((pvG 2).imp (pvG 3)).imp
              ((propAnd (pvG 0) (pvG 2)).imp (propAnd (pvG 1) (pvG 3)))))
            (by decide)
      exact BoundedFormula.Provable.imp_trans
        (BoundedFormula.Provable.mp (BoundedFormula.Provable.mp hcomb ih₁) ih₂)
        (BoundedFormula.Provable.box_and_of_and_box _ _)
  | _, .or φ ψ => by
      have ih₁ := provableS4_gmt_imp_box (A := A) φ
      have ih₂ := provableS4_gmt_imp_box (A := A) ψ
      have hcomb : BoundedFormula.ProvableS4 A
          (((gmt φ).imp (gmt φ).box).imp (((gmt ψ).imp (gmt ψ).box).imp
            (((gmt φ).or (gmt ψ)).imp ((gmt φ).box.or (gmt ψ).box)))) := by
        simpa [BoundedFormula.provableS4_def, BoundedFormula.or_def, BoundedFormula.neg_def] using
          modal_taut ![gmt φ, (gmt φ).box, gmt ψ, (gmt ψ).box]
            (((pvG 0).imp (pvG 1)).imp (((pvG 2).imp (pvG 3)).imp
              ((propOr (pvG 0) (pvG 2)).imp (propOr (pvG 1) (pvG 3)))))
            (by decide)
      exact BoundedFormula.Provable.imp_trans
        (BoundedFormula.Provable.mp (BoundedFormula.Provable.mp hcomb ih₁) ih₂)
        (BoundedFormula.Provable.box_or_of_or_box _ _)
  | _, .ex φ => by
      have ih := provableS4_gmt_imp_box (A := A) φ
      have h1 : BoundedFormula.ProvableS4 A ((gmt φ).box.neg.all.imp (gmt φ).neg.all) :=
        BoundedFormula.Provable.all_imp_all (BoundedFormula.Provable.contrapose ih)
      have h2 : BoundedFormula.ProvableS4 A ((gmt φ).ex.imp (gmt φ).box.ex) :=
        BoundedFormula.Provable.contrapose h1
      exact BoundedFormula.Provable.imp_trans h2 (BoundedFormula.Provable.ex_box_imp_box_ex _)

/-- Forward derivation translation: `A ⊢_∀INT φ` implies `g '' A ⊢_QS4 g(φ)`. -/
theorem provableS4_gmt_of_provable {A : Set (L.IntFormula α)} :
    ∀ {n : ℕ} {φ : L.IntBoundedFormula α n},
      IntBoundedFormula.Provable A φ → BoundedFormula.ProvableS4 (gmt '' A) (gmt φ)
  | _, _, .hyp h => BoundedFormula.Provable.hyp ⟨_, h, rfl⟩
  | _, _, .mp h₁ h₂ => by
      have ih₁ := provableS4_gmt_of_provable h₁
      have ih₂ := provableS4_gmt_of_provable h₂
      exact BoundedFormula.Provable.mp
        (BoundedFormula.Provable.mp (BoundedFormula.Provable.axiomT rfl _) ih₁) ih₂
  | _, _, .gen h => BoundedFormula.Provable.nec
      (BoundedFormula.Provable.gen (provableS4_gmt_of_provable h))
  | _, _, @IntBoundedFormula.Provable.genFree _ _ _ inst x _ h => by
      let _ := inst
      simp only [gmt_all, gmt_abstractVar]
      exact BoundedFormula.Provable.nec
        (BoundedFormula.Provable.genFree x (provableS4_gmt_of_provable h))
  | _, _, .weaken h => by
      simp only [gmt_liftAt]
      exact BoundedFormula.Provable.weaken (provableS4_gmt_of_provable h)
  | _, _, .propI1 φ ψ => by
      have hp : BoundedFormula.ProvableS4 (gmt '' A) ((gmt φ).imp (gmt φ).box) :=
        provableS4_gmt_imp_box φ
      have hk : BoundedFormula.ProvableS4 (gmt '' A)
          ((gmt φ).box.imp ((gmt ψ).imp (gmt φ)).box) :=
        BoundedFormula.Provable.box_mono (BoundedFormula.Provable.propI1 (gmt φ) (gmt ψ))
      exact BoundedFormula.Provable.nec (BoundedFormula.Provable.imp_trans hp hk)
  | _, _, .propI2 φ ψ χ => by
      let a := gmt φ
      let b := gmt ψ
      let c := gmt χ
      let h := (a.imp (b.imp c).box).box
      have htaut : BoundedFormula.ProvableS4 (gmt '' A)
          (((b.imp c).box.imp (b.imp c)).imp
            ((a.imp (b.imp c).box).imp ((a.imp b).imp (a.imp c)))) :=
        modal_taut ![a, b, c, (b.imp c).box]
          (((pvG 3).imp ((pvG 1).imp (pvG 2))).imp
            (((pvG 0).imp (pvG 3)).imp (((pvG 0).imp (pvG 1)).imp ((pvG 0).imp (pvG 2)))))
          (by decide)
      have h1 : BoundedFormula.ProvableS4 (gmt '' A)
          ((a.imp (b.imp c).box).imp ((a.imp b).imp (a.imp c))) :=
        BoundedFormula.Provable.mp htaut (BoundedFormula.Provable.axiomT rfl (b.imp c))
      have h2 : BoundedFormula.ProvableS4 (gmt '' A)
          (h.imp ((a.imp b).imp (a.imp c)).box) :=
        BoundedFormula.Provable.box_mono h1
      have h3 : BoundedFormula.ProvableS4 (gmt '' A)
          (((a.imp b).imp (a.imp c)).box.imp ((a.imp b).box.imp (a.imp c).box)) :=
        BoundedFormula.Provable.axiomK _ _
      have h4 : BoundedFormula.ProvableS4 (gmt '' A)
          (h.imp ((a.imp b).box.imp (a.imp c).box)) :=
        BoundedFormula.Provable.imp_trans h2 h3
      have h5 : BoundedFormula.ProvableS4 (gmt '' A)
          (h.box.imp (((a.imp b).box.imp (a.imp c).box)).box) :=
        BoundedFormula.Provable.box_mono h4
      exact BoundedFormula.Provable.nec
        (BoundedFormula.Provable.imp_trans (BoundedFormula.Provable.axiom4 rfl _) h5)
  | _, _, .propC1 φ ψ => by
      simpa [BoundedFormula.provableS4_def, BoundedFormula.and_def, BoundedFormula.neg_def] using
        BoundedFormula.Provable.nec
          (modal_taut ![gmt φ, gmt ψ] ((propAnd (pvG 0) (pvG 1)).imp (pvG 0)) (by decide))
  | _, _, .propC2 φ ψ => by
      simpa [BoundedFormula.provableS4_def, BoundedFormula.and_def, BoundedFormula.neg_def] using
        BoundedFormula.Provable.nec
          (modal_taut ![gmt φ, gmt ψ] ((propAnd (pvG 0) (pvG 1)).imp (pvG 1)) (by decide))
  | _, _, .propC3 φ ψ => by
      have hp : BoundedFormula.ProvableS4 (gmt '' A) ((gmt φ).imp (gmt φ).box) :=
        provableS4_gmt_imp_box φ
      have hinner : BoundedFormula.ProvableS4 (gmt '' A)
          ((gmt φ).imp ((gmt ψ).imp ((gmt φ).and (gmt ψ)))) := by
        simpa [BoundedFormula.provableS4_def, BoundedFormula.and_def, BoundedFormula.neg_def] using
          modal_taut ![gmt φ, gmt ψ]
            ((pvG 0).imp ((pvG 1).imp (propAnd (pvG 0) (pvG 1)))) (by decide)
      exact BoundedFormula.Provable.nec
        (BoundedFormula.Provable.imp_trans hp (BoundedFormula.Provable.box_mono hinner))
  | _, _, .propD1 φ ψ =>
      BoundedFormula.Provable.nec (BoundedFormula.Provable.or_inl (gmt φ) (gmt ψ))
  | _, _, .propD2 φ ψ =>
      BoundedFormula.Provable.nec (BoundedFormula.Provable.or_inr (gmt φ) (gmt ψ))
  | _, _, .propD3 φ ψ χ => by
      let a := gmt φ
      let b := gmt ψ
      let c := gmt χ
      let h₁ := (a.imp c).box
      let h₂ := (b.imp c).box
      have htaut : BoundedFormula.ProvableS4 (gmt '' A)
          ((a.imp c).imp ((b.imp c).imp ((a.or b).imp c))) := by
        simpa [BoundedFormula.provableS4_def, BoundedFormula.or_def, BoundedFormula.neg_def] using
          modal_taut ![a, b, c]
            (((pvG 0).imp (pvG 2)).imp (((pvG 1).imp (pvG 2)).imp
              ((propOr (pvG 0) (pvG 1)).imp (pvG 2)))) (by decide)
      have hbox1 : BoundedFormula.ProvableS4 (gmt '' A)
          (h₁.imp (h₂.imp ((a.or b).imp c).box)) :=
        BoundedFormula.Provable.imp_trans (BoundedFormula.Provable.box_mono htaut)
          (BoundedFormula.Provable.axiomK _ _)
      have hbox2 : BoundedFormula.ProvableS4 (gmt '' A)
          (h₁.box.imp (h₂.imp ((a.or b).imp c).box).box) :=
        BoundedFormula.Provable.box_mono hbox1
      exact BoundedFormula.Provable.nec
        (BoundedFormula.Provable.imp_trans (BoundedFormula.Provable.axiom4 rfl _) hbox2)
  | _, _, .propEFQ φ =>
      BoundedFormula.Provable.nec (BoundedFormula.Provable.efq (gmt φ))
  | _, _, .allInst φ t => by
      simp only [gmt_imp, gmt_all, gmt_substLast]
      exact BoundedFormula.Provable.nec
        (BoundedFormula.Provable.imp_trans (BoundedFormula.Provable.axiomT rfl _)
          (BoundedFormula.Provable.allInst (gmt φ) t))
  | _, _, .allDist φ ψ => by
      let a := gmt φ
      let b := gmt ψ
      let h := ((a.imp b).box).all.box
      have hinner : BoundedFormula.ProvableS4 (gmt '' A)
          ((a.imp b).box.all.imp (a.all.imp b.all)) :=
        BoundedFormula.Provable.imp_trans
          (BoundedFormula.Provable.all_imp_all (BoundedFormula.Provable.axiomT rfl (a.imp b)))
          (BoundedFormula.Provable.allDist a b)
      have h1 : BoundedFormula.ProvableS4 (gmt '' A) (h.imp (a.all.imp b.all).box) :=
        BoundedFormula.Provable.box_mono hinner
      have h2 : BoundedFormula.ProvableS4 (gmt '' A)
          (h.imp (a.all.box.imp b.all.box)) :=
        BoundedFormula.Provable.imp_trans h1 (BoundedFormula.Provable.axiomK _ _)
      have h3 : BoundedFormula.ProvableS4 (gmt '' A)
          (h.box.imp (a.all.box.imp b.all.box).box) :=
        BoundedFormula.Provable.box_mono h2
      exact BoundedFormula.Provable.nec
        (BoundedFormula.Provable.imp_trans (BoundedFormula.Provable.axiom4 rfl _) h3)
  | _, _, .allVac φ => by
      simp only [gmt_imp, gmt_all, gmt_liftAt]
      exact BoundedFormula.Provable.nec
        (BoundedFormula.Provable.imp_trans (provableS4_gmt_imp_box φ)
          (BoundedFormula.Provable.box_mono (BoundedFormula.Provable.allVac (gmt φ))))
  | _, _, .allNonempty φ => by
      simp only [gmt_imp, gmt_all, gmt_liftAt]
      exact BoundedFormula.Provable.nec
        (BoundedFormula.Provable.imp_trans (BoundedFormula.Provable.axiomT rfl _)
          (BoundedFormula.Provable.allNonempty (gmt φ)))
  | _, _, .exIntro φ t => by
      simp only [gmt_imp, gmt_substLast, gmt_ex]
      exact BoundedFormula.Provable.nec (BoundedFormula.Provable.exIntro (gmt φ) t)
  | _, _, .exElim φ ψ => by
      let a := gmt φ
      let b := gmt ψ
      have hinner : BoundedFormula.ProvableS4 (gmt '' A)
          ((a.imp (b.liftAt 1 _)).box.all.imp (a.ex.imp b)) :=
        BoundedFormula.Provable.imp_trans
          (BoundedFormula.Provable.all_imp_all (BoundedFormula.Provable.axiomT rfl _))
          (BoundedFormula.Provable.exElim a b)
      simpa only [BoundedFormula.provableS4_def, gmt_imp, gmt_all, gmt_ex, gmt_liftAt] using
        BoundedFormula.Provable.nec (BoundedFormula.Provable.box_mono hinner)

/-- Empty-context forward derivation translation: `∅ ⊢_∀INT φ` implies `∅ ⊢_QS4 g(φ)`. -/
theorem provableS4_gmt_of_empty {n : ℕ} {φ : L.IntBoundedFormula α n}
    (h : IntBoundedFormula.Provable (∅ : Set (L.IntFormula α)) φ) :
    BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Formula L α)) (gmt φ) := by
  simpa using provableS4_gmt_of_provable h

end ForwardTranslation

/-! ### 4. Intuitionistic-to-`QS4` Kripke Semantic Bridge -/

section KripkeBridge

/-- Converts an intuitionistic Kripke carrier `M` over a preorder `(W, ≤)` into a quantified modal
carrier `M^{S4}` with accessibility `R(w, u) := (w ≤ u)` and identical domains, structures, and
transitions. -/
@[expose] def toModalS4Carrier {L : Language.{u, v}} {W : Type w} [Preorder W]
    (M : IntKripkeCarrier.{u, v, w, z} L W) : ModalKripkeCarrier.{u, v, w, z} L W where
  rel := {p : W × W | p.1 ≤ p.2}
  domain := M.domain
  struct := M.struct
  trans hwu := M.trans hwu

/-- Definitional unfolding of `PaperLib.IntuitionisticPredicate.toModalS4Carrier`. -/
@[grind =] lemma toModalS4Carrier_def {L : Language.{u, v}} {W : Type w} [Preorder W]
    (M : IntKripkeCarrier.{u, v, w, z} L W) :
    toModalS4Carrier M =
      { rel := {p : W × W | p.1 ≤ p.2}
        domain := M.domain
        struct := M.struct
        trans := fun hwu ↦ M.trans hwu } := rfl

/-- When `[IsIntKripke M]`, `toModalS4Carrier M` is a valid expanding-domain `QS4` model. -/
instance instIsQS4ToModalS4Carrier {L : Language.{u, v}} {W : Type w} [Preorder W]
    (M : IntKripkeCarrier.{u, v, w, z} L W) [IsIntKripke M] : IsQS4 (toModalS4Carrier M) where
  nonempty_domain := IsIntKripke.nonempty_domain
  trans_funMap := fun {_ _} hwu {_} f xs ↦ IsIntKripke.trans_funMap hwu f xs
  rel_refl _ := le_rfl
  rel_trans hwu huv := hwu.trans huv
  trans_refl _ a := IsIntKripke.trans_refl a
  trans_comp hwu huv _ a := IsIntKripke.trans_comp hwu huv a

/-- Term realizations in `M` and `toModalS4Carrier M` coincide definitionally. -/
theorem realizeTerm_toModalS4 {L : Language.{u, v}} {W : Type w} [Preorder W]
    (M : IntKripkeCarrier.{u, v, w, z} L W) {α : Type u'} {n : ℕ} (w : W)
    (ν : α → M.domain w) (a : Fin n → M.domain w) (t : L.Term (α ⊕ Fin n)) :
    (toModalS4Carrier M).realizeTerm w ν a t = M.realizeTerm w ν a t :=
  rfl

/-- Forcing-to-satisfaction semantic bridge at arbitrary bound depth `n`:
`M.Forces w ν a ψ ↔ (toModalS4Carrier M).Satisfies w ν a (gmt ψ)`. -/
theorem forces_iff_satisfies_toModalS4_gmt {L : Language.{u, v}} {W : Type w} [Preorder W]
    (M : IntKripkeCarrier.{u, v, w, z} L W) [IsIntKripke M] {α : Type u'} :
    ∀ {n : ℕ} (w : W) (ν : α → M.domain w) (a : Fin n → M.domain w)
      (ψ : L.IntBoundedFormula α n),
      M.Forces w ν a ψ ↔ (toModalS4Carrier M).Satisfies w ν a (gmt ψ)
  | _, _, _, _, .falsum => Iff.rfl
  | _, w, ν, a, .rel R ts => by
      constructor
      · intro h u hwu
        change @Structure.RelMap L (M.domain u) (M.struct u) _ R
          (fun i ↦ M.realizeTerm u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) (ts i))
        have hrel := IsIntKripke.trans_relMap hwu R
          (fun i ↦ M.realizeTerm w ν a (ts i)) h
        simpa only [Function.comp_def, M.trans_realizeTerm hwu] using hrel
      · intro h
        have hw := h le_rfl
        change @Structure.RelMap L (M.domain w) (M.struct w) _ R
          (fun i ↦ M.realizeTerm w (M.trans le_rfl ∘ ν) (M.trans le_rfl ∘ a) (ts i)) at hw
        have hid_ν : M.trans (le_rfl : w ≤ w) ∘ ν = ν := funext fun x ↦ M.trans_self le_rfl (ν x)
        have hid_a : M.trans (le_rfl : w ≤ w) ∘ a = a := funext fun i ↦ M.trans_self le_rfl (a i)
        rw [IntKripkeCarrier.forces_rel]
        simpa only [hid_ν, hid_a] using hw
  | _, w, ν, a, .and φ₁ φ₂ => by
      have ih₁ := forces_iff_satisfies_toModalS4_gmt M w ν a φ₁
      have ih₂ := forces_iff_satisfies_toModalS4_gmt M w ν a φ₂
      rw [IntKripkeCarrier.forces_and, gmt_and]
      erw [ModalKripkeCarrier.satisfies_and]
      exact and_congr ih₁ ih₂
  | _, w, ν, a, .or φ₁ φ₂ => by
      have ih₁ := forces_iff_satisfies_toModalS4_gmt M w ν a φ₁
      have ih₂ := forces_iff_satisfies_toModalS4_gmt M w ν a φ₂
      rw [IntKripkeCarrier.forces_or, gmt_or]
      erw [ModalKripkeCarrier.satisfies_or]
      exact or_congr ih₁ ih₂
  | _, w, ν, a, .imp φ₁ φ₂ => by
      rw [IntKripkeCarrier.forces_imp, gmt_imp]
      erw [ModalKripkeCarrier.satisfies_box]
      refine forall₂_congr fun u hwu ↦ ?_
      have ih₁ := forces_iff_satisfies_toModalS4_gmt M u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) φ₁
      have ih₂ := forces_iff_satisfies_toModalS4_gmt M u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) φ₂
      exact imp_congr ih₁ ih₂
  | _, w, ν, a, .all φ => by
      rw [IntKripkeCarrier.forces_all, gmt_all]
      erw [ModalKripkeCarrier.satisfies_box]
      refine forall₂_congr fun u hwu ↦ forall_congr' fun d ↦ ?_
      exact forces_iff_satisfies_toModalS4_gmt M u
        (M.trans hwu ∘ ν) (Fin.snoc (M.trans hwu ∘ a) d) φ
  | _, w, ν, a, .ex φ => by
      rw [IntKripkeCarrier.forces_ex, gmt_ex]
      erw [ModalKripkeCarrier.satisfies_ex]
      exact exists_congr fun d ↦ forces_iff_satisfies_toModalS4_gmt M w ν (Fin.snoc a d) φ

/-- Global validity equivalence on `M` and `toModalS4Carrier M`:
`M.ValidInKripke ψ ↔ (toModalS4Carrier M).ValidIn (gmt ψ)`. -/
theorem validInKripke_iff_validIn_toModalS4_gmt {L : Language.{u, v}} {W : Type w} [Preorder W]
    (M : IntKripkeCarrier.{u, v, w, z} L W) [IsIntKripke M] {α : Type u'} {n : ℕ}
    (ψ : L.IntBoundedFormula α n) :
    M.ValidInKripke ψ ↔ (toModalS4Carrier M).ValidIn (gmt ψ) := by
  refine forall₃_congr fun w ν a ↦ forces_iff_satisfies_toModalS4_gmt M w ν a ψ

end KripkeBridge

/-! ### 5. Faithfulness of the Gödel–McKinsey–Tarski Embedding -/

section Faithfulness

/-- Four-way equivalence (`List.TFAE`) for Gödel–McKinsey–Tarski faithfulness at arbitrary bound
depth `n` (Troelstra & Schwichtenberg 2000, §9.2):
1. Intuitionistic provability `∅ ⊢_∀INT φ`;
2. Quantified `S4` provability `∅ ⊢_QS4 g(φ)`;
3. Global `QS4` Kripke validity `⊨_QS4 g(φ)`;
4. Global expanding-domain intuitionistic Kripke validity of `φ`. -/
theorem gmt_faithfulness_tfae {L : Language.{u, v}} {V : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula V n) :
    [IntBoundedFormula.Provable (∅ : Set (L.IntFormula V)) φ,
      BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Formula L V)) (gmt φ),
      ValidQS4.{u, u', v, max u v u', max u v u'} (gmt φ),
      ∀ ⦃W : Type max u v u'⦄ [Preorder W]
        (M : IntKripkeCarrier.{u, v, max u v u', max u v u'} L W) [IsIntKripke M],
        M.ValidInKripke φ].TFAE := by
  tfae_have 1 → 2 := provableS4_gmt_of_empty
  tfae_have 2 → 3 := BoundedFormula.sound_qs4
  tfae_have 3 → 4 := fun h W _ M _ ↦
    (validInKripke_iff_validIn_toModalS4_gmt M φ).mpr (h (toModalS4Carrier M))
  tfae_have 4 → 1 := (provable_iff_validInKripke φ).mpr
  tfae_finish

/-- Syntactic faithfulness of `gmt` at arbitrary bound depth `n`:
`∅ ⊢_∀INT φ ↔ ∅ ⊢_QS4 g(φ)`. -/
theorem provable_iff_provableS4_gmt {L : Language.{u, v}} {V : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula V n) :
    IntBoundedFormula.Provable (∅ : Set (L.IntFormula V)) φ ↔
      BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Formula L V)) (gmt φ) :=
  (gmt_faithfulness_tfae φ).out 1 2

/-- Semantic faithfulness of `gmt` against expanding-domain `QS4` validity at arbitrary depth `n`:
`∅ ⊢_∀INT φ ↔ ⊨_QS4 g(φ)`. -/
theorem provable_iff_validQS4_gmt {L : Language.{u, v}} {V : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula V n) :
    IntBoundedFormula.Provable (∅ : Set (L.IntFormula V)) φ ↔
      ValidQS4.{u, u', v, max u v u', max u v u'} (gmt φ) :=
  (gmt_faithfulness_tfae φ).out 1 3

/-- Kripke equivalence `∅ ⊢_QS4 g(φ) ↔` global intuitionistic Kripke validity of `φ`. -/
theorem provableS4_gmt_iff_validInKripke {L : Language.{u, v}} {V : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula V n) :
    BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Formula L V)) (gmt φ) ↔
      ∀ ⦃W : Type max u v u'⦄ [Preorder W]
        (M : IntKripkeCarrier.{u, v, max u v u', max u v u'} L W) [IsIntKripke M],
        M.ValidInKripke φ :=
  (gmt_faithfulness_tfae φ).out 2 4

/-- Four-way strong open-assumption faithfulness (`List.TFAE`):
1. `Γ ⊢^{open}_{IPC, V} φ`;
2. `g '' Γ ⊢^{open}_{QS4, V} g(φ)`;
3. `g '' Γ ⊨^{local}_{QS4} g(φ)`;
4. `Γ ⊨_{IPC} φ`. -/
theorem openDerivableIPC_strong_faithfulness_tfae {L : Language.{u, v}} {V : Type u'}
    (Γ : Set (L.IntFormula V)) (φ : L.IntFormula V) :
    [OpenDerivableIPC Γ φ,
      OpenDerivableQS4 (gmt '' Γ) (gmt φ),
      LocalEntailsQS4.{u, u', v, max u v u', max u v u'} (gmt '' Γ) (gmt φ),
      KripkeEntailsIPC.{u, u', v, max u v u', max u v u'} Γ φ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨fs, hfs, hprov⟩
    have hs4 : BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Formula L V))
        ((gmt (IntBoundedFormula.bigAnd fs)).imp (gmt φ)) := by
      have hbox := provableS4_gmt_of_empty hprov
      rw [gmt_imp] at hbox
      exact BoundedFormula.Provable.mp (BoundedFormula.Provable.axiomT rfl _) hbox
    refine ⟨fs.map gmt, ?_, BoundedFormula.Provable.imp_trans
      (BoundedFormula.Provable.biimp_elim_right (provable_gmt_bigAnd_biimp modalS4 ∅ fs)) hs4⟩
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨σ, hσ, rfl⟩
    exact ⟨σ, hfs σ hσ, rfl⟩
  tfae_have 2 ↔ 3 := openDerivableQS4_iff_localEntailsQS4 (gmt '' Γ) (gmt φ)
  tfae_have 3 → 4 := by
    intro hent W _ M _ w v hΓ
    refine (forces_iff_satisfies_toModalS4_gmt M w v Fin.elim0 φ).mpr ?_
    refine hent (toModalS4Carrier M) w v ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact (forces_iff_satisfies_toModalS4_gmt M w v Fin.elim0 σ).mp (hΓ σ hσ)
  tfae_have 4 → 1 := (openDerivableIPC_iff_kripkeEntailsIPC Γ φ).mpr
  tfae_finish

/-- Open-assumption syntactic faithfulness: `Γ ⊢^{open}_{IPC, V} φ ↔ g '' Γ ⊢^{open}_{QS4, V} g(φ)`.
-/
theorem openDerivableIPC_iff_openDerivableQS4_gmt {L : Language.{u, v}} {V : Type u'}
    (Γ : Set (L.IntFormula V)) (φ : L.IntFormula V) :
    OpenDerivableIPC Γ φ ↔ OpenDerivableQS4 (gmt '' Γ) (gmt φ) :=
  (openDerivableIPC_strong_faithfulness_tfae Γ φ).out 1 2

/-- Strong semantic faithfulness linking open `∀INT` derivability to local `QS4` entailment. -/
theorem openDerivableIPC_iff_localEntailsQS4_gmt {L : Language.{u, v}} {V : Type u'}
    (Γ : Set (L.IntFormula V)) (φ : L.IntFormula V) :
    OpenDerivableIPC Γ φ ↔
      LocalEntailsQS4.{u, u', v, max u v u', max u v u'} (gmt '' Γ) (gmt φ) :=
  (openDerivableIPC_strong_faithfulness_tfae Γ φ).out 1 3

private lemma provableS4_list_deduct {L : Language.{u, v}} {V : Type u'} [DecidableEq V]
    {A : Set (L.IntFormula V)} (hclosed : ∀ σ ∈ A, σ.freeVarFinset = ∅) (n : ℕ) :
    ∀ {fs : List (L.IntFormula V)}, (∀ σ ∈ fs, σ ∈ A) →
      ∀ {ψ : QuantifiedModal.BoundedFormula L V n},
        BoundedFormula.ProvableS4 {τ | τ ∈ fs.map gmt} ψ →
          BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Formula L V))
            ((BoundedFormula.liftSentence n (BoundedFormula.bigAnd (fs.map gmt))).imp ψ)
  | [], _, ψ, h => by
      have h0 : BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Formula L V)) ψ :=
        BoundedFormula.Provable.mono (fun _ hx ↦ False.elim (by simp at hx)) h
      simp only [List.map_nil, BoundedFormula.bigAnd_nil, BoundedFormula.liftSentence_top]
      exact BoundedFormula.Provable.mp (BoundedFormula.Provable.propI1 ψ _) h0
  | σ :: fs', hfs, ψ, h => by
      have hσ_mem : σ ∈ A := hfs σ List.mem_cons_self
      have hσ_fv : (gmt σ).freeVarSet = ∅ := by
        ext x
        rw [← BoundedFormula.mem_freeVarFinset_iff, freeVarFinset_gmt, hclosed σ hσ_mem]
        simp
      have hsub : {τ | τ ∈ (σ :: fs').map gmt} = insert (gmt σ) {τ | τ ∈ fs'.map gmt} := by
        ext τ; simp [eq_comm]
      rw [hsub] at h
      have h1 : BoundedFormula.ProvableS4 {τ | τ ∈ fs'.map gmt}
          ((BoundedFormula.liftSentence n (gmt σ)).imp ψ) :=
        BoundedFormula.provable_imp_liftSentence_of_persistent hσ_fv
          (provableS4_gmt_imp_box σ) h
      have ih := provableS4_list_deduct hclosed n (fun τ hτ ↦ hfs τ (List.mem_cons_of_mem σ hτ)) h1
      have h2 := BoundedFormula.Provable.mp
        (BoundedFormula.Provable.imp_imp_to_and_imp
          (BoundedFormula.liftSentence n (BoundedFormula.bigAnd (fs'.map gmt)))
          (BoundedFormula.liftSentence n (gmt σ)) ψ) ih
      have hcomm : BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Formula L V))
          (((BoundedFormula.liftSentence n (gmt σ)).and
              (BoundedFormula.liftSentence n (BoundedFormula.bigAnd (fs'.map gmt)))).imp
            ((BoundedFormula.liftSentence n (BoundedFormula.bigAnd (fs'.map gmt))).and
              (BoundedFormula.liftSentence n (gmt σ)))) := by
        simpa [BoundedFormula.provableS4_def, BoundedFormula.and_def, BoundedFormula.neg_def] using
          modal_taut
            ![BoundedFormula.liftSentence n (gmt σ),
              BoundedFormula.liftSentence n (BoundedFormula.bigAnd (fs'.map gmt))]
            ((propAnd (pvG 0) (pvG 1)).imp (propAnd (pvG 1) (pvG 0)))
            (by decide)
      rw [List.map_cons, BoundedFormula.bigAnd_cons, BoundedFormula.liftSentence_and]
      exact BoundedFormula.Provable.imp_trans hcomm h2

/-- Closed-sentence theory faithfulness (Troelstra & Schwichtenberg 2000, Theorem 9.2.8): if every
formula in `A` is closed (`freeVarFinset = ∅`), then `A ⊢_∀INT φ ↔ g '' A ⊢_QS4 g(φ)` at every
bound depth `n`. -/
theorem provable_iff_provableS4_gmt_of_closed {L : Language.{u, v}} {V : Type u'} [DecidableEq V]
    {A : Set (L.IntFormula V)} (hclosed : ∀ σ ∈ A, σ.freeVarFinset = ∅) {n : ℕ}
    (φ : L.IntBoundedFormula V n) :
    IntBoundedFormula.Provable A φ ↔ BoundedFormula.ProvableS4 (gmt '' A) (gmt φ) := by
  refine ⟨provableS4_gmt_of_provable, fun h ↦ ?_⟩
  rcases BoundedFormula.Provable.exists_finset_subset h with ⟨Fmod, hFsub, hF⟩
  have hex_pre : ∀ τ ∈ Fmod.toList, ∃ σ ∈ A, gmt σ = τ :=
    fun τ hτ ↦ hFsub (Finset.mem_toList.mp hτ)
  choose σfn hσA hσeq using hex_pre
  let fs : List (L.IntFormula V) := Fmod.toList.attach.map fun p ↦ σfn p.1 p.2
  have hfs_mem : ∀ σ ∈ fs, σ ∈ A := by
    intro σ hσ
    rcases List.mem_map.mp hσ with ⟨⟨τ, hτ⟩, _, rfl⟩
    exact hσA τ hτ
  have hfs_map : fs.map gmt = Fmod.toList := by
    calc
      fs.map gmt = Fmod.toList.attach.map fun p ↦ gmt (σfn p.1 p.2) := by
        simp [fs, List.map_map, Function.comp_def]
      _ = Fmod.toList.attach.map Subtype.val := by
        refine List.map_congr_left fun p _ ↦ hσeq p.1 p.2
      _ = Fmod.toList := by simp
  have hFs : BoundedFormula.ProvableS4 {τ | τ ∈ fs.map gmt} (gmt φ) := by
    refine BoundedFormula.Provable.mono ?_ hF
    intro τ hτ
    change τ ∈ fs.map gmt
    rw [hfs_map]
    exact Finset.mem_toList.mpr hτ
  have hded := provableS4_list_deduct hclosed n hfs_mem hFs
  have hconj_lift : BoundedFormula.liftSentence n (BoundedFormula.bigAnd (fs.map gmt)) =
      BoundedFormula.bigAnd ((fs.map (IntBoundedFormula.liftSentence n)).map gmt) := by
    simp only [BoundedFormula.liftSentence_bigAnd, List.map_map, Function.comp_def,
      gmt_liftSentence]
  have hbiimp := BoundedFormula.Provable.biimp_elim_left
    (provable_gmt_bigAnd_biimp modalS4 (∅ : Set (QuantifiedModal.Formula L V))
      (fs.map (IntBoundedFormula.liftSentence n)))
  rw [← hconj_lift] at hbiimp
  have himp_qs4 : BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Formula L V))
      (gmt ((IntBoundedFormula.liftSentence n (IntBoundedFormula.bigAnd fs)).imp φ)) := by
    rw [gmt_imp, IntBoundedFormula.liftSentence_bigAnd]
    exact BoundedFormula.Provable.nec (BoundedFormula.Provable.imp_trans hbiimp hded)
  have himp_ipc : IntBoundedFormula.Provable (∅ : Set (L.IntFormula V))
      ((IntBoundedFormula.liftSentence n (IntBoundedFormula.bigAnd fs)).imp φ) :=
    (provable_iff_provableS4_gmt _).mpr himp_qs4
  have hbig_ipc : IntBoundedFormula.Provable A (IntBoundedFormula.bigAnd fs) :=
    IntBoundedFormula.Provable.bigAnd_iff.mpr fun σ hσ ↦ .hyp (hfs_mem σ hσ)
  exact .mp (IntBoundedFormula.Provable.mono (Set.empty_subset A) himp_ipc)
    (IntBoundedFormula.Provable.liftSentence_of_provable hbig_ipc n)

/-! ### 6. Excluded-Middle Separation Witness on `propZeroLang` -/

/-- The `0`-ary proposition symbol `p` viewed as an intuitionistic sentence over
`QuantifiedModal.propZeroLang`. -/
@[expose] def intPropZeroAtom : propZeroLang.IntSentence :=
  IntBoundedFormula.rel (by change (if (0 : ℕ) = 0 then Unit else Empty); exact ()) Fin.elim0

/-- Classical excluded middle `p ∨ ¬p` is provable in `QS4`. -/
theorem provableS4_propZero_em :
    BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Sentence propZeroLang))
      (propZeroAtom.or propZeroAtom.neg) :=
  BoundedFormula.Provable.imp_refl propZeroAtom.neg

private def propZeroCounterCarrier : IntKripkeCarrier propZeroLang Bool where
  domain _ := Unit
  struct w :=
    { funMap := fun f _ ↦ nomatch f
      RelMap := fun {l} R _ ↦ match l, R with
        | 0, _ => w = true
        | _ + 1, R => nomatch R }
  trans _ _ := ()

private instance instIsIntKripkePropZeroCounterCarrier :
    IsIntKripke propZeroCounterCarrier where
  nonempty_domain _ := ⟨()⟩
  trans_refl _ := rfl
  trans_comp _ _ _ := rfl
  trans_funMap _ f _ := nomatch f
  trans_relMap {w u} hwu {l} R _ h := by
    cases l with
    | zero =>
        change w = true at h
        change u = true
        subst h
        cases u
        · exact absurd hwu (by decide)
        · rfl
    | succ _ => exact nomatch R

/-- Intuitionistic excluded middle `p ∨ ¬p` is unprovable in `∀INT`. -/
theorem not_provable_intPropZero_em :
    ¬ IntBoundedFormula.Provable (∅ : Set propZeroLang.IntSentence)
      (intPropZeroAtom.or intPropZeroAtom.neg) := by
  intro h
  have hvalid := IntBoundedFormula.Provable.validInKripke (M := propZeroCounterCarrier)
    (fun _ hx ↦ False.elim hx) h
  have h0 := hvalid false Empty.elim Fin.elim0
  rw [IntKripkeCarrier.forces_or, IntKripkeCarrier.forces_neg] at h0
  rcases h0 with hleft | hright
  · rw [intPropZeroAtom, IntKripkeCarrier.forces_rel] at hleft
    change (false : Bool) = true at hleft
    exact Bool.false_ne_true hleft
  · refine hright (by decide : (false : Bool) ≤ true) ?_
    rw [intPropZeroAtom, IntKripkeCarrier.forces_rel]
    change (true : Bool) = true
    rfl

/-- The Gödel–McKinsey–Tarski translation `g(p ∨ ¬p)` is unprovable in `QS4`. -/
theorem not_provableS4_gmt_intPropZero_em :
    ¬ BoundedFormula.ProvableS4 (∅ : Set (QuantifiedModal.Sentence propZeroLang))
      (gmt (intPropZeroAtom.or intPropZeroAtom.neg)) :=
  fun h ↦ not_provable_intPropZero_em ((provable_iff_provableS4_gmt _).mpr h)

end Faithfulness

end IntuitionisticPredicate

end PaperLib
