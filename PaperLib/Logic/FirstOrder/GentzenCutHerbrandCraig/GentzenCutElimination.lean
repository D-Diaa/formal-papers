module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.MapFold
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Gentzen LK and LJ Sequent Calculi and Cut-Elimination

Syntactic proof theory for first-order logic over an arbitrary language `L`, proved under
standard Lean axioms. Using a locally nameless formula representation (`Sum.inl` free variables,
`Sum.inr` De Bruijn bound indices), this module develops the classical multi-succedent sequent
calculus `LK` and the intuitionistic single-succedent sequent calculus `LJ` and establishes
Gentzen's Hauptsatz (cut-elimination), the subformula property, syntactic consistency, and the
intuitionistic disjunction and existence witness properties.

## Main definitions

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SeqFormula`: locally nameless first-order sequent
  formulas with rank, local closure, opening/closing, polarity, relation renaming, and
  subformula relation.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.LKDeriv` and
  `PaperLib.Logic.KripkeJoyalGentzenBuchi.LKDerivable`: classical sequent calculus `LK`
  indexed by a cut-permission flag.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.LJDeriv` and
  `PaperLib.Logic.KripkeJoyalGentzenBuchi.LJDerivable`: intuitionistic sequent calculus `LJ`
  indexed by a cut-permission flag.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.gentzenLK_cutElimination_subformula`: Gentzen's
  cut-elimination theorem, subformula property, and syntactic consistency for `LK`.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.gentzenLJ_cutElimination_disjunctionWitness`: Gentzen's
  cut-elimination theorem, syntactic consistency, disjunction property, and existence property
  for `LJ`.

## References

* G. Gentzen, *Untersuchungen über das logische Schließen*, Math. Z. 39 (1935), 176–210,
  405–431.
* G. Takeuti, *Proof Theory*, 2nd ed., North-Holland, 1987.
* A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd ed., Cambridge University
  Press, 2000.
-/

public section

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

open FirstOrder FirstOrder.Language

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Section 1: Locally Nameless First-Order Sequent Formulas -/

/-- Locally nameless first-order formulas (`Sum.inl` free, `Sum.inr` De Bruijn bound). -/
inductive SeqFormula (L : FirstOrder.Language.{u, v}) : Type (max u v)
  | bot | top | rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (ℕ ⊕ ℕ))
  | and (A B : SeqFormula L) | or (A B : SeqFormula L) | imp (A B : SeqFormula L)
  | all (A : SeqFormula L) | ex (A : SeqFormula L)

private abbrev SF (L : FirstOrder.Language.{u, v}) := SeqFormula L

private abbrev MS (L : FirstOrder.Language.{u, v}) := Multiset (SeqFormula L)

private abbrev OS (L : FirstOrder.Language.{u, v}) := Option (SeqFormula L)

private abbrev TM (L : FirstOrder.Language.{u, v}) := L.Term ℕ

private abbrev TM2 (L : FirstOrder.Language.{u, v}) := L.Term (ℕ ⊕ ℕ)

private abbrev TMap (L : FirstOrder.Language.{u, v}) := ℕ → L.Term (ℕ ⊕ ℕ) → L.Term (ℕ ⊕ ℕ)

private abbrev RMap (L : FirstOrder.Language.{u, v}) := ∀ {l : ℕ}, L.Relations l → L.Relations l

private abbrev RPair (L : FirstOrder.Language.{u, v}) := Σ n, L.Relations n

namespace SeqFormula

/-- Logical complexity (rank) of a sequent formula. -/
def rank : SeqFormula L → ℕ
  | .bot | .top | .rel _ _ => 0 | .all A | .ex A => A.rank + 1
  | .and A B | .or A B | .imp A B => A.rank + B.rank + 1

/-- Local closure of a locally nameless term at binder depth `k`. -/
@[expose] def termIsLC (k : ℕ) : L.Term (ℕ ⊕ ℕ) → Prop
  | .var (.inl _) => True | .var (.inr j) => j < k | .func _ ts => ∀ i, termIsLC k (ts i)

/-- Local closure of a sequent formula at binder depth `k`. -/
@[expose] def IsLC (k : ℕ) : SeqFormula L → Prop
  | .bot | .top => True | .rel _ ts => ∀ i, termIsLC k (ts i)
  | .and A B | .or A B | .imp A B => A.IsLC k ∧ B.IsLC k | .all A | .ex A => A.IsLC (k + 1)

/-- Free variables in a locally nameless term. -/
def termFreeVars : L.Term (ℕ ⊕ ℕ) → Finset ℕ
  | .var (.inl x) => {x} | .var (.inr _) => ∅
  | .func _ ts => Finset.univ.biUnion (fun i => termFreeVars (ts i))

/-- Free variables in a sequent formula. -/
@[expose] def freeVars : SeqFormula L → Finset ℕ
  | .bot | .top => ∅ | .rel _ ts => Finset.univ.biUnion (fun i => termFreeVars (ts i))
  | .and A B | .or A B | .imp A B => A.freeVars ∪ B.freeVars | .all A | .ex A => A.freeVars

/-- Free variables across a multiset of sequent formulas. -/
def msFreeVars (Γ : Multiset (SeqFormula L)) : Finset ℕ := (Γ.map freeVars).fold (· ∪ ·) ∅

/-- Free variables in an optional sequent formula (for `LJ`). -/
def optFreeVars : Option (SeqFormula L) → Finset ℕ | none => ∅ | some A => A.freeVars

@[simp] theorem msFreeVars_zero : msFreeVars (0 : Multiset (SeqFormula L)) = ∅ := by rfl

@[simp] theorem msFreeVars_cons (A : SeqFormula L) (Γ : Multiset (SeqFormula L)) :
    msFreeVars (A ::ₘ Γ) = A.freeVars ∪ msFreeVars Γ := by simp [msFreeVars]

@[simp] theorem msFreeVars_singleton (A : SeqFormula L) :
    msFreeVars ({A} : Multiset (SeqFormula L)) = A.freeVars := by
  rw [← Multiset.cons_zero, msFreeVars_cons]; simp

@[simp] theorem msFreeVars_add (Γ Δ : Multiset (SeqFormula L)) :
    msFreeVars (Γ + Δ) = msFreeVars Γ ∪ msFreeVars Δ :=
  Multiset.induction_on Γ (by simp) fun _ _ i => by simp [i, Finset.union_assoc]

private theorem freeVars_sub_ms {A : SF L} {Γ : MS L} (hA : A ∈ Γ) : A.freeVars ⊆ msFreeVars Γ :=
  Multiset.induction_on Γ (by simp) (fun _ _ ih h => by
    rw [msFreeVars_cons]; exact (Multiset.mem_cons.mp h).elim (· ▸ Finset.subset_union_left)
      fun h' => (ih h').trans Finset.subset_union_right) hA

private def freshVar (s : Finset ℕ) : ℕ := s.sup id + 1

private theorem freshVar_not_mem (s : Finset ℕ) : freshVar s ∉ s := fun h =>
  have : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) h; by omega

/-- Depth-indexed term transformation over a sequent formula. -/
@[expose] def mapTerm (f : ℕ → L.Term (ℕ ⊕ ℕ) → L.Term (ℕ ⊕ ℕ)) (k : ℕ) :
    SeqFormula L → SeqFormula L
  | .bot => .bot | .top => .top | .rel R ts => .rel R (fun i => f k (ts i))
  | .and A B => (A.mapTerm f k).and (B.mapTerm f k) | .or A B => (A.mapTerm f k).or (B.mapTerm f k)
  | .imp A B => .imp (A.mapTerm f k) (B.mapTerm f k)
  | .all A => .all (A.mapTerm f (k + 1)) | .ex A => .ex (A.mapTerm f (k + 1))

private theorem term_subst_comp {α β γ} (f : α → L.Term β) (g : β → L.Term γ) (t : L.Term α) :
    (t.subst f).subst g = t.subst (fun a => (f a).subst g) := by
      induction t <;> simp [Term.subst, *]

private theorem term_rel_subst {α β} (f : α → β) (t : L.Term α) :
    t.relabel f = t.subst (Term.var ∘ f) := by induction t <;> simp [Term.relabel, Term.subst, *]

private theorem mapTerm_comp (f g : TMap L) (k : ℕ) (A : SF L) :
    (A.mapTerm f k).mapTerm g k = A.mapTerm (fun j s => g j (f j s)) k := by
  induction A generalizing k <;> simp [mapTerm, *]

/-- Open bound variable `k` in a term with free-variable term `t`. -/
def termOpenBVarAt (k : ℕ) (t : L.Term ℕ) (s : L.Term (ℕ ⊕ ℕ)) : L.Term (ℕ ⊕ ℕ) :=
  s.subst (Sum.elim (fun x => .var (.inl x))
    (fun j => if j = k then t.relabel Sum.inl else .var (.inr j)))

/-- Open bound variable `k` in a sequent formula with `t`. -/
@[expose] def openBVarAt (k : ℕ) (t : L.Term ℕ) (A : SeqFormula L) : SeqFormula L :=
  A.mapTerm (fun j s => termOpenBVarAt j t s) k

/-- Open the outermost bound variable (`0`) with `t`. -/
@[expose] def openBVar (t : L.Term ℕ) (A : SeqFormula L) : SeqFormula L := A.openBVarAt 0 t

theorem openBVar_eq_openBVarAt (t : L.Term ℕ) (A : SeqFormula L) :
    A.openBVar t = A.openBVarAt 0 t := rfl

/-- Abstract free variable `x` into bound index `k` within a term. -/
@[expose] def termCloseFVarAt (k x : ℕ) (s : L.Term (ℕ ⊕ ℕ)) : L.Term (ℕ ⊕ ℕ) :=
  s.subst (Sum.elim (fun y => if y = x then .var (.inr k) else .var (.inl y)) (.var ∘ .inr))

/-- Abstract free variable `x` into bound index `k` throughout `A`. -/
@[expose] def closeFVarAt (k x : ℕ) (A : SeqFormula L) : SeqFormula L :=
  A.mapTerm (fun j => termCloseFVarAt j x) k

/-- Abstract free variable `x` into the outermost bound index `0`. -/
@[expose] def closeFVar (x : ℕ) (A : SeqFormula L) : SeqFormula L := A.closeFVarAt 0 x

theorem closeFVar_eq_closeFVarAt (x : ℕ) (A : SeqFormula L) :
    A.closeFVar x = A.closeFVarAt 0 x := by rfl

private def termSubstFVars (σ : ℕ → TM L) (s : TM2 L) : TM2 L :=
  s.subst (Sum.elim (fun x => (σ x).relabel Sum.inl) (.var ∘ .inr))

private theorem mapTerm_const (f : TM2 L → TM2 L) (k : ℕ) (A : SF L) :
    A.mapTerm (fun _ => f) k = A.mapTerm (fun _ => f) 0 := by
  induction A generalizing k <;> simp [mapTerm, *]

private def substFVars (σ : ℕ → TM L) (A : SF L) : SF L := A.mapTerm (fun _ => termSubstFVars σ) 0

private theorem substFVars_def (σ : ℕ → TM L) (A : SF L) :
    A.substFVars σ = A.mapTerm (fun _ => termSubstFVars σ) 0 := rfl

private theorem rank_openBVar (t : TM L) (A : SF L) : (A.openBVar t).rank = A.rank := by
  suffices ∀ (f : TMap L) k, (A.mapTerm f k).rank = A.rank from this _ 0
  intro f k; induction A generalizing k <;> simp [mapTerm, rank, *]

private theorem substFVars_openBVar (σ : ℕ → TM L) (u : TM L) (A : SF L) :
    (A.openBVar u).substFVars σ = (A.substFVars σ).openBVar (u.subst σ) := by
  simp only [substFVars, openBVar, openBVarAt, mapTerm_comp]; congr 1; funext j s
  simp only [termSubstFVars, termOpenBVarAt, term_subst_comp]; congr 1; funext v; cases v with
  | inl _ => simp only [Sum.elim_inl, term_rel_subst, term_subst_comp]; rfl
  | inr i => by_cases h : i = j <;> simp [h, term_rel_subst, term_subst_comp, Term.subst]

private theorem substFVars_upd {A : SF L} {σ : ℕ → TM L} {x : ℕ} {t : TM L} (hx : x ∉ A.freeVars) :
    A.substFVars (Function.update σ x t) = A.substFVars σ := by
  have ht : ∀ (s : TM2 L), x ∉ termFreeVars s →
      termSubstFVars (Function.update σ x t) s = termSubstFVars σ s := fun s => by
    induction s with
    | var v => intro hs; rcases v with y | _ <;> [simp [termSubstFVars, Term.subst, Function.update,
        show y ≠ x from fun e => hs (by simp [termFreeVars, e])]; rfl]
    | func _ _ ih => intro hs; simp only [termSubstFVars, Term.subst]; congr 1; funext i
                     exact ih i fun h => hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
  induction A with
  | bot | top => rfl
  | all _ ih | ex _ ih => simp only [substFVars, mapTerm, mapTerm_const]; exact congrArg _ (ih hx)
  | rel _ _ => simp only [substFVars, mapTerm]; congr 1; funext i
               exact ht _ fun h => hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ =>
    unfold substFVars; simp only [mapTerm]; congr 1
    exacts [i₁ fun h => hx (Finset.mem_union_left _ h), i₂ fun h => hx (Finset.mem_union_right _ h)]

private theorem substFVars_var (A : SF L) : A.substFVars Term.var = A := by
  have hfn : ∀ s : TM2 L, termSubstFVars Term.var s = s := fun s => by induction s with
    | var v => cases v <;> rfl
    | func _ _ ih => simp only [termSubstFVars, Term.subst]; congr 1; funext i; exact ih i
  suffices ∀ k, A.mapTerm (fun _ => termSubstFVars Term.var) k = A from this 0
  intro k; induction A generalizing k <;> simp [mapTerm, *]

private theorem substFVar_openBVar_self {x : ℕ} {t : TM L} {A : SF L} (hx : x ∉ A.freeVars) :
    (A.openBVar (.var x)).substFVars (Function.update Term.var x t) = A.openBVar t := by
  rw [substFVars_openBVar, Term.subst, Function.update_self, substFVars_upd hx, substFVars_var]

private theorem isLC_mapTerm {f : TMap L} {δ₁ δ₂ k : ℕ} {A : SF L}
    (hf : ∀ j s, termIsLC (j + δ₁) s → termIsLC (j + δ₂) (f j s)) (hA : A.IsLC (k + δ₁)) :
    (A.mapTerm f k).IsLC (k + δ₂) := by induction A generalizing k with
  | bot | top => trivial | rel _ _ => exact fun i => hf k _ (hA i)
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ => exact ⟨i₁ hA.1, i₂ hA.2⟩
  | all _ ih | ex _ ih =>
    simpa [IsLC, mapTerm, Nat.add_right_comm] using
      ih (k := k + 1) (by simpa [IsLC, Nat.add_right_comm] using hA)

theorem isLC_openBVarAt {k : ℕ} {t : L.Term ℕ} {A : SeqFormula L} (hA : A.IsLC (k + 1)) :
    (A.openBVarAt k t).IsLC k := by
  have hrel : ∀ j (u : TM L), termIsLC j (u.relabel Sum.inl) := fun j u => by
    induction u with | var _ => trivial | func _ _ ih => exact ih
  refine isLC_mapTerm (δ₁ := 1) (δ₂ := 0) (fun j s hs => ?_) hA; induction s with
  | func _ _ ih => exact fun i => ih i (hs i)
  | var v => rcases v with _ | m; · trivial
             by_cases h : m = j; · subst h; simpa [termOpenBVarAt, Term.subst] using hrel m t
             · simp [termOpenBVarAt, Term.subst, h, termIsLC] at hs ⊢; omega

theorem isLC_closeFVarAt {k x : ℕ} {A : SeqFormula L} (hA : A.IsLC k) :
    (A.closeFVarAt k x).IsLC (k + 1) := by
  refine isLC_mapTerm (δ₁ := 0) (δ₂ := 1) (fun j s hs => ?_) hA; induction s with
  | func _ _ ih => exact fun i => ih i (hs i)
  | var v => rcases v with y | m
             · by_cases h : y = x <;> simp [termCloseFVarAt, Term.subst, h, termIsLC]
             · simp only [termIsLC] at hs; change m < j + 1; omega

theorem openBVarAt_closeFVarAt {k x : ℕ} {A : SeqFormula L} (hA : A.IsLC k) :
    (A.closeFVarAt k x).openBVarAt k (.var x) = A := by
  have ht : ∀ j (s : TM2 L), termIsLC j s →
      termOpenBVarAt j (.var x) (termCloseFVarAt j x s) = s := fun j s hs => by induction s with
    | func _ _ ih => simp only [termCloseFVarAt, termOpenBVarAt, Term.subst] at ih ⊢
                     congr 1; funext i; exact ih i (hs i)
    | var v => rcases v with y | m
               · by_cases h : y = x <;>
                   simp [termCloseFVarAt, termOpenBVarAt, Term.subst, Term.relabel, h]
               · simp only [termIsLC] at hs
                 simp [termCloseFVarAt, termOpenBVarAt, Term.subst, show m ≠ j by omega]
  rw [closeFVarAt, openBVarAt, mapTerm_comp]; induction A generalizing k with
  | bot | top => rfl | rel _ _ => simp only [mapTerm]; congr 1; funext i; exact ht k _ (hA i)
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ => simp only [mapTerm]; rw [i₁ hA.1, i₂ hA.2]
  | all _ ih | ex _ ih => simp only [mapTerm]; rw [ih hA]

theorem freeVars_closeFVarAt (k x : ℕ) (A : SeqFormula L) :
    (A.closeFVarAt k x).freeVars = A.freeVars.erase x := by
  have ht : ∀ j (s : TM2 L), termFreeVars (termCloseFVarAt j x s) = (termFreeVars s).erase x :=
    fun j s => by induction s with
    | var v => rcases v with y | _
               · by_cases h : y = x <;> simp [termCloseFVarAt, Term.subst, h, termFreeVars, Ne.symm]
               · simp [termCloseFVarAt, Term.subst, termFreeVars]
    | func f ts ih => change termFreeVars (.func f (fun i => termCloseFVarAt j x (ts i))) = _
                      ext; simp [termFreeVars, ih]
  induction A generalizing k with
  | bot | top => simp [closeFVarAt, mapTerm, freeVars] | all _ ih | ex _ ih => exact ih (k + 1)
  | rel _ _ => ext; simp [closeFVarAt, mapTerm, freeVars, ht]
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ =>
    simp only [freeVars, Finset.erase_union_distrib]; exact congrArg₂ (· ∪ ·) (i₁ k) (i₂ k)

/-- Relation symbols occurring with polarity `pol` (`true` = positive, `false` = negative). -/
@[expose] def relsPol (pol : Bool) : SeqFormula L → Set (Σ n, L.Relations n)
  | .bot | .top => ∅ | .rel (l := l) R _ => if pol then {⟨l, R⟩} else ∅
  | .and A B | .or A B => A.relsPol pol ∪ B.relsPol pol
  | .imp A B => A.relsPol (!pol) ∪ B.relsPol pol | .all A | .ex A => A.relsPol pol

/-- Positive relation symbols in a formula. -/
@[expose] def posRels (A : SeqFormula L) : Set (Σ n, L.Relations n) := A.relsPol true

/-- Negative relation symbols in a formula. -/
@[expose] def negRels (A : SeqFormula L) : Set (Σ n, L.Relations n) := A.relsPol false

/-- All relation symbols in a formula. -/
@[expose] def rels (A : SeqFormula L) : Set (Σ n, L.Relations n) := A.posRels ∪ A.negRels

/-- Positive relation symbols in a multiset of formulas. -/
@[expose] def msPosRels (Γ : Multiset (SeqFormula L)) : Set (Σ n, L.Relations n) :=
  ⋃ A ∈ Γ, A.posRels

/-- Negative relation symbols in a multiset of formulas. -/
@[expose] def msNegRels (Γ : Multiset (SeqFormula L)) : Set (Σ n, L.Relations n) :=
  ⋃ A ∈ Γ, A.negRels

theorem relsPol_mapTerm (f : ℕ → L.Term (ℕ ⊕ ℕ) → L.Term (ℕ ⊕ ℕ)) (pol : Bool) (k : ℕ)
    (A : SeqFormula L) :
    (A.mapTerm f k).relsPol pol = A.relsPol pol := by
  induction A generalizing pol k <;> simp [mapTerm, relsPol, *]

theorem relsPol_closeFVar (x : ℕ) (pol : Bool) (A : SeqFormula L) :
    (A.closeFVar x).relsPol pol = A.relsPol pol :=
  relsPol_mapTerm _ pol 0 A

/-- Rename relation symbols throughout a sequent formula. -/
@[expose] def renameRel (f : ∀ {l : ℕ}, L.Relations l → L.Relations l) : SeqFormula L → SeqFormula L
  | .bot => .bot | .top => .top | .rel R ts => .rel (f R) ts
  | .and A B => (renameRel f A).and (renameRel f B) | .or A B => (renameRel f A).or (renameRel f B)
  | .imp A B => .imp (renameRel f A) (renameRel f B)
  | .all A => .all (renameRel f A) | .ex A => .ex (renameRel f A)

theorem renameRel_id (A : SeqFormula L) : A.renameRel (fun S => S) = A := by
  induction A <;> simp [renameRel, *]

/-- Replace a single relation symbol `R` of arity `l` by `R'`. -/
noncomputable def replaceRel {l : ℕ} (R R' : L.Relations l) :
    ∀ {m : ℕ}, L.Relations m → L.Relations m := by
  classical exact fun {m} S => if h : m = l then if h ▸ S = R then h.symm ▸ R' else S else S

theorem replaceRel_self {l : ℕ} (R R' : L.Relations l) : replaceRel R R' R = R' := by
  classical simp [replaceRel]

theorem replaceRel_ne {l m : ℕ} {R R' : L.Relations l} {S : L.Relations m}
    (h : (⟨m, S⟩ : Σ n, L.Relations n) ≠ ⟨l, R⟩) : replaceRel R R' S = S := by
  classical unfold replaceRel; split_ifs with h1 h2
  · subst h1; exact (h (congrArg (Sigma.mk m) h2)).elim
  · rfl
  · rfl

private theorem freeVars_renameRel (f : RMap L) (A : SF L) :
    (A.renameRel f).freeVars = A.freeVars := by induction A <;> simp [renameRel, freeVars, *]

theorem isLC_renameRel (f : ∀ {l : ℕ}, L.Relations l → L.Relations l) {k : ℕ}
    {A : SeqFormula L} (h : A.IsLC k) :
    (A.renameRel f).IsLC k := by induction A generalizing k with
  | bot | top => trivial | rel _ _ => exact h | all _ i | ex _ i => exact i h
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ => exact ⟨i₁ h.1, i₂ h.2⟩

private theorem openBVar_renameRel (f : RMap L) (t : TM L) (A : SF L) :
    (A.openBVar t).renameRel f = (A.renameRel f).openBVar t := by
  suffices ∀ k, (A.openBVarAt k t).renameRel f = (A.renameRel f).openBVarAt k t from this 0
  intro k; induction A generalizing k with
  | bot | top | rel _ _ => rfl | _ => simp only [openBVarAt, mapTerm, renameRel] at *; simp [*]

theorem renameRel_inv {f g : ∀ {l : ℕ}, L.Relations l → L.Relations l} {A : SeqFormula L}
    (h : ∀ {l} (R : L.Relations l), (⟨l, R⟩ : Σ n, L.Relations n) ∈ A.rels → g (f R) = R) :
    (A.renameRel f).renameRel g = A := by induction A with
  | bot | top => rfl | rel R _ => simp only [renameRel]; rw [h R (Or.inl rfl)]
  | all _ ih | ex _ ih => simp only [renameRel]; rw [ih h]
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ =>
    simp only [renameRel]; congr 1 <;> [apply i₁; apply i₂] <;>
      exact fun R hR => h R (by simp [rels, posRels, negRels, relsPol] at hR ⊢; tauto)

theorem relsPol_renameRel (f : ∀ {l : ℕ}, L.Relations l → L.Relations l) (pol : Bool)
    (A : SeqFormula L) :
    (A.renameRel f).relsPol pol = (fun p => ⟨p.1, f p.2⟩) '' A.relsPol pol := by
  induction A generalizing pol with
  | bot | top => simp [renameRel, relsPol] | rel _ _ => cases pol <;> simp [renameRel, relsPol]
  | all _ ih | ex _ ih => exact ih pol | _ => simp [renameRel, relsPol, Set.image_union, *]

/-- Term-instance subformula relation on locally nameless sequent formulas. -/
inductive IsSubformula : SeqFormula L → SeqFormula L → Prop
  | refl (A : SeqFormula L) : IsSubformula A A
  | andL {A B C : SeqFormula L} : IsSubformula A B → IsSubformula A (B.and C)
  | andR {A B C : SeqFormula L} : IsSubformula A C → IsSubformula A (B.and C)
  | orL {A B C : SeqFormula L} : IsSubformula A B → IsSubformula A (B.or C)
  | orR {A B C : SeqFormula L} : IsSubformula A C → IsSubformula A (B.or C)
  | impL {A B C : SeqFormula L} : IsSubformula A B → IsSubformula A (B.imp C)
  | impR {A B C : SeqFormula L} : IsSubformula A C → IsSubformula A (B.imp C)
  | all {A B : SeqFormula L} (t : L.Term ℕ) : IsSubformula A (B.openBVar t) → IsSubformula A B.all
  | ex {A B : SeqFormula L} (t : L.Term ℕ) : IsSubformula A (B.openBVar t) → IsSubformula A B.ex

private theorem IsSubformula.trans {A B C : SF L} (h₁ : IsSubformula A B) (h₂ : IsSubformula B C) :
    IsSubformula A C := by induction h₂ with
  | refl => exact h₁ | all t _ i => exact .all t i | ex t _ i => exact .ex t i
  | andL _ i => exact .andL i | andR _ i => exact .andR i | orL _ i => exact .orL i
  | orR _ i => exact .orR i | impL _ i => exact .impL i | impR _ i => exact .impR i

/-- Quantifier-free sequent formulas. -/
@[expose] def IsQF : SeqFormula L → Prop
  | .bot | .top | .rel _ _ => True
  | .and A B | .or A B | .imp A B => A.IsQF ∧ B.IsQF | .all _ | .ex _ => False

private theorem IsQF.openBVarAt {A : SF L} (h : A.IsQF) (k : ℕ) (t : TM L) :
    (A.openBVarAt k t).IsQF := by induction A with
  | bot | top | rel _ _ => trivial | all _ | ex _ => exact False.elim h
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ => exact ⟨i₁ h.1, i₂ h.2⟩


/-- Iterated `k`-fold existential closure `∃ ... ∃ φ`. -/
@[expose] def exMany : ℕ → SeqFormula L → SeqFormula L | 0, φ => φ | k + 1, φ => (exMany k φ).ex

/-- Simultaneously instantiate bound variables `0, ..., k - 1` by `τ : Fin k → L.Term ℕ`. -/
@[expose] def openBVarMany : ∀ {k : ℕ}, (Fin k → L.Term ℕ) → SeqFormula L → SeqFormula L
  | 0, _, φ => φ
  | k + 1, τ, φ => openBVarMany (fun i : Fin k => τ i.castSucc) (φ.openBVarAt k (τ (Fin.last k)))

/-- Finite disjunction of a list of sequent formulas (`⊥` on `[]`). -/
@[expose] def bigOr : List (SeqFormula L) → SeqFormula L
  | [] => .bot | [A] => A | A :: B :: rest => A.or (bigOr (B :: rest))
end SeqFormula

open SeqFormula

/-! ### Shared Private Sequent Helpers -/

private abbrev FV (M : MS L) := msFreeVars M

private abbrev FVO (Δ : OS L) := optFreeVars Δ

private theorem lmap2 {α β γ} (f : α → β → γ) (a : Nonempty α) (b : Nonempty β) : Nonempty γ :=
  a.elim fun x => b.map (f x)

private def HasH {α : Type*} (ht : α → ℕ) (n : ℕ) : Prop := ∃ d : α, ht d = n

private theorem hh1 {α β : Type*} {ht₁ : α → ℕ} {ht₂ : β → ℕ} {n} (f : α → β) (h : HasH ht₁ n)
    (hf : ∀ d, ht₂ (f d) = ht₁ d + 1 := by intro _; rfl) : HasH ht₂ (n + 1) :=
  let ⟨d, hd⟩ := h; ⟨f d, by rw [hf, hd]⟩

private theorem hh2 {α β γ : Type*} {ht₁ : α → ℕ} {ht₂ : β → ℕ} {ht₃ : γ → ℕ} {n₁ n₂}
    (f : α → β → γ) (h₁ : HasH ht₁ n₁) (h₂ : HasH ht₂ n₂)
    (hf : ∀ a c, ht₃ (f a c) = max (ht₁ a) (ht₂ c) + 1 := by intro _ _; rfl) :
    HasH ht₃ (max n₁ n₂ + 1) := let ⟨a, ha⟩ := h₁; let ⟨c, hc⟩ := h₂; ⟨f a c, by rw [hf, ha, hc]⟩

private theorem mhead {α} {P : α → Prop} {A : α} {M : Multiset α} (h : ∀ F ∈ A ::ₘ M, P F) :
    P A := h A (Multiset.mem_cons_self _ _)

private theorem map_substFVars_upd {M : MS L} {σ : ℕ → TM L} {x : ℕ} {t : TM L} (hx : x ∉ FV M) :
    M.map (substFVars (Function.update σ x t)) = M.map (substFVars σ) :=
  Multiset.map_congr rfl fun _ hB => substFVars_upd fun h => hx (freeVars_sub_ms hB h)

private theorem map_substFVar_self {M : MS L} {x : ℕ} {t : TM L} (hx : x ∉ FV M) :
    M.map (substFVars (Function.update Term.var x t)) = M :=
  (map_substFVars_upd hx).trans (by simp [substFVars_var])

private theorem opt_substFVars_upd {Δ : OS L} {σ : ℕ → TM L} {x : ℕ} {t : TM L} (hx : x ∉ FVO Δ) :
    Δ.map (substFVars (Function.update σ x t)) = Δ.map (substFVars σ) := by
  cases Δ with | none => rfl | some _ => exact congrArg some (substFVars_upd hx)

private theorem opt_substFVar_self {Δ : OS L} {x : ℕ} {t : TM L} (hx : x ∉ FVO Δ) :
    Δ.map (substFVars (Function.update Term.var x t)) = Δ := by
  rw [opt_substFVars_upd hx]; cases Δ <;> simp [substFVars_var]

private noncomputable def eraseAll (A : SF L) (M : MS L) : MS L := by
  classical exact M.filter (· ≠ A)

private theorem mem_eraseAll {A B : SF L} {M : MS L} : B ∈ eraseAll A M ↔ B ∈ M ∧ B ≠ A := by
  classical unfold eraseAll; exact Multiset.mem_filter

private theorem eraseAll_eq {A B : SF L} {M : MS L} (h : B = A) :
    eraseAll A (B ::ₘ M) = eraseAll A M := by classical unfold eraseAll; subst h; simp

private theorem eraseAll_ne {A B : SF L} {M : MS L} (h : B ≠ A) :
    eraseAll A (B ::ₘ M) = B ::ₘ eraseAll A M := by classical unfold eraseAll; simp [h]

private theorem ms_sub {α} {P : Multiset α → Prop} (hW : ∀ a M, P M → P (a ::ₘ M))
    (hC : ∀ a M, P (a ::ₘ a ::ₘ M) → P (a ::ₘ M)) {M₁ M₂ : Multiset α}
    (hsub : ∀ a ∈ M₁, a ∈ M₂) (h : P M₁) : P M₂ := by
  have hAdd : ∀ K M, P M → P (M + K) := fun K => Multiset.induction_on K (fun _ h => by simpa)
    fun a _ i M hM => by rw [Multiset.add_cons]; exact hW a _ (i M hM)
  suffices ∀ M N, (∀ a ∈ M, a ∈ M₂) → P (M + N) →
    P (M₂ + N) by simpa using this M₁ 0 hsub (by simpa)
  intro M; induction M using Multiset.induction_on with
  | empty => exact fun N _ h0 => by simpa [add_comm] using hAdd M₂ N (by simpa using h0)
  | cons a M ih => intro N hM h0; rcases Multiset.exists_cons_of_mem (hM a (by simp)) with ⟨G', hG⟩
                   have h1 := ih (a ::ₘ N) (fun b hb => hM b (by simp [hb]))
                     (by simpa [Multiset.cons_add, Multiset.add_cons] using h0)
                   rw [hG, Multiset.cons_add] at h1 ⊢
                   exact hC a _ (by simpa [Multiset.add_cons, Multiset.cons_swap] using h1)

private theorem ms_add_zero {α} {M₁ M₂ : Multiset α} (h : M₁ + M₂ = 0) : M₁ = 0 ∧ M₂ = 0 := by
  have hc := congrArg Multiset.card h; simp only [Multiset.card_add, Multiset.card_zero] at hc
  exact ⟨Multiset.card_eq_zero.mp (by omega), Multiset.card_eq_zero.mp (by omega)⟩

private theorem pC {α} {P : α → Prop} {A : α} {M : Multiset α} (hA : P A) (hM : ∀ F ∈ M, P F) :
    ∀ F ∈ A ::ₘ M, P F := fun _ h => (Multiset.mem_cons.mp h).elim (· ▸ hA) (hM _)

private theorem pT {α} {P : α → Prop} {A : α} {M : Multiset α} (h : ∀ F ∈ A ::ₘ M, P F) :
    ∀ F ∈ M, P F := fun F hF => h F (Multiset.mem_cons_of_mem hF)

/-! ### Section 2: Gentzen Classical Sequent Calculus `LK` and Cut-Elimination -/

/-- Gentzen's multi-succedent classical sequent calculus `LK` (`b = true` permits `cut`). -/
inductive LKDeriv {L : FirstOrder.Language.{u, v}} (b : Bool) :
    Multiset (SeqFormula L) → Multiset (SeqFormula L) → Type (max u v)
  | ax (A : SeqFormula L) : LKDeriv b {A} {A}
  | botL : LKDeriv b {.bot} 0 | topR : LKDeriv b 0 {.top}
  | andL {Γ Δ A B} : LKDeriv b (A ::ₘ B ::ₘ Γ) Δ → LKDeriv b (.and A B ::ₘ Γ) Δ
  | andR {Γ Δ A B} : LKDeriv b Γ (A ::ₘ Δ) → LKDeriv b Γ (B ::ₘ Δ) → LKDeriv b Γ (.and A B ::ₘ Δ)
  | orL {Γ Δ A B} : LKDeriv b (A ::ₘ Γ) Δ → LKDeriv b (B ::ₘ Γ) Δ → LKDeriv b (.or A B ::ₘ Γ) Δ
  | orR {Γ Δ A B} : LKDeriv b Γ (A ::ₘ B ::ₘ Δ) → LKDeriv b Γ (.or A B ::ₘ Δ)
  | impL {Γ Δ A B} : LKDeriv b Γ (A ::ₘ Δ) → LKDeriv b (B ::ₘ Γ) Δ → LKDeriv b (.imp A B ::ₘ Γ) Δ
  | impR {Γ Δ A B} : LKDeriv b (A ::ₘ Γ) (B ::ₘ Δ) → LKDeriv b Γ (.imp A B ::ₘ Δ)
  | allL {Γ Δ} {A : SeqFormula L} (t) : LKDeriv b (A.openBVar t ::ₘ Γ) Δ → LKDeriv b (A.all ::ₘ Γ) Δ
  | allR {Γ Δ} {A : SeqFormula L} (x : ℕ) (hx : x ∉ msFreeVars Γ ∪ msFreeVars Δ ∪ A.freeVars) :
      LKDeriv b Γ (A.openBVar (Term.var x) ::ₘ Δ) → LKDeriv b Γ (A.all ::ₘ Δ)
  | exL {Γ Δ} {A : SeqFormula L} (x : ℕ) (hx : x ∉ msFreeVars Γ ∪ msFreeVars Δ ∪ A.freeVars) :
      LKDeriv b (A.openBVar (Term.var x) ::ₘ Γ) Δ → LKDeriv b (A.ex ::ₘ Γ) Δ
  | exR {Γ Δ} {A : SeqFormula L} (t) : LKDeriv b Γ (A.openBVar t ::ₘ Δ) → LKDeriv b Γ (A.ex ::ₘ Δ)
  | weakL {Γ Δ} (A : SeqFormula L) : LKDeriv b Γ Δ → LKDeriv b (A ::ₘ Γ) Δ
  | weakR {Γ Δ} (A : SeqFormula L) : LKDeriv b Γ Δ → LKDeriv b Γ (A ::ₘ Δ)
  | contrL {Γ Δ} (A : SeqFormula L) : LKDeriv b (A ::ₘ A ::ₘ Γ) Δ → LKDeriv b (A ::ₘ Γ) Δ
  | contrR {Γ Δ} (A : SeqFormula L) : LKDeriv b Γ (A ::ₘ A ::ₘ Δ) → LKDeriv b Γ (A ::ₘ Δ)
  | cut {Γ₁ Δ₁ Γ₂ Δ₂} (A : SeqFormula L) (h : b = true) :
      LKDeriv b Γ₁ (A ::ₘ Δ₁) → LKDeriv b (A ::ₘ Γ₂) Δ₂ → LKDeriv b (Γ₁ + Γ₂) (Δ₁ + Δ₂)

/-- Derivability in `LK` (with or without `cut`). -/
@[expose] def LKDerivable {L : FirstOrder.Language.{u, v}} (hasCut : Bool)
    (Γ Δ : Multiset (SeqFormula L)) : Prop := Nonempty (LKDeriv hasCut Γ Δ)

private abbrev LKT (Γ Δ : MS L) := LKDeriv false Γ Δ

private abbrev LKD (Γ Δ : MS L) := LKDerivable false Γ Δ

namespace LKDeriv

/-- Derivation tree height. -/
def height {b : Bool} {Γ Δ : Multiset (SeqFormula L)} : LKDeriv b Γ Δ → ℕ
  | .ax _ | .botL | .topR => 0
  | .andL d | .orR d | .impR d | .allL _ d | .allR _ _ d | .exL _ _ d | .exR _ d
  | .weakL _ d | .weakR _ d | .contrL _ d | .contrR _ d => d.height + 1
  | .andR a b | .orL a b | .impL a b | .cut _ _ a b => max a.height b.height + 1

/-- Set of all formulas occurring in any sequent of a derivation tree. -/
def formulas {b : Bool} {Γ Δ : Multiset (SeqFormula L)} : LKDeriv b Γ Δ → Set (SeqFormula L)
  | .ax A => {A} | .botL => {.bot} | .topR => {.top}
  | .andL d | .orR d | .impR d | .allL _ d | .allR _ _ d | .exL _ _ d | .exR _ d
  | .weakL _ d | .weakR _ d | .contrL _ d | .contrR _ d => {F | F ∈ Γ + Δ} ∪ d.formulas
  | .andR a b | .orL a b | .impL a b | .cut _ _ a b => {F | F ∈ Γ + Δ} ∪ a.formulas ∪ b.formulas

private abbrev LKH (b : Bool) (n : ℕ) (Γ Δ : MS L) := HasH (height (b := b) (Γ := Γ) (Δ := Δ)) n

private theorem exists_substFVars {b : Bool} {Γ Δ : MS L} (d : LKDeriv b Γ Δ) (σ : ℕ → TM L) :
    LKH b d.height (Γ.map (substFVars σ)) (Δ.map (substFVars σ)) := by
  induction d generalizing σ
  all_goals simp only [height, substFVars, mapTerm, mapTerm_const, Multiset.map_cons,
    Multiset.map_singleton, Multiset.map_zero, Multiset.map_add] at *; try first
    | exact ⟨.ax _, rfl⟩ | exact ⟨.botL, rfl⟩ | exact ⟨.topR, rfl⟩
    | (rename_i i; first
        | exact hh1 .andL (i σ) | exact hh1 .orR (i σ) | exact hh1 .impR (i σ)
        | exact hh1 (.weakL _) (i σ) | exact hh1 (.weakR _) (i σ)
        | exact hh1 (.contrL _) (i σ) | exact hh1 (.contrR _) (i σ))
    | (rename_i i₁ i₂; first
        | exact hh2 .andR (i₁ σ) (i₂ σ) | exact hh2 .orL (i₁ σ) (i₂ σ)
        | exact hh2 .impL (i₁ σ) (i₂ σ))
    | (rename_i h _ _ i₁ i₂; exact hh2 (.cut _ h) (i₁ σ) (i₂ σ))
    | (rename_i t _ i; first
        | exact hh1 (.allL _) (by simpa [← substFVars_def, substFVars_openBVar] using i σ)
        | exact hh1 (.exR _) (by simpa [← substFVars_def, substFVars_openBVar] using i σ))
  all_goals
    rename_i Γ Δ A x hx _ ih
    let z := freshVar (FV (Γ.map (substFVars σ)) ∪ FV (Δ.map (substFVars σ)) ∪
      (A.substFVars σ).freeVars)
    have h0 := ih (Function.update σ x (.var z))
    simp only [← substFVars_def, substFVars_openBVar, Term.subst, Function.update_self] at h0 ⊢
    rw [map_substFVars_upd (fun h => hx (by simp [h])), map_substFVars_upd
      (fun h => hx (by simp [h])), substFVars_upd (fun h => hx (by simp [h]))] at h0
    first | exact hh1 (.allR z (freshVar_not_mem _)) h0 | exact hh1 (.exL z (freshVar_not_mem _)) h0

private theorem exists_instR {b : Bool} {Γ Δ : MS L} {B : SF L} {x : ℕ}
    (hx : x ∉ FV Γ ∪ FV Δ ∪ B.freeVars) (t : TM L)
    (d : LKDeriv b Γ (B.openBVar (.var x) ::ₘ Δ)) : LKH b d.height Γ (B.openBVar t ::ₘ Δ) := by
  have h0 := d.exists_substFVars (Function.update Term.var x t)
  rwa [map_substFVar_self (fun h => hx (by simp [h])), Multiset.map_cons, map_substFVar_self
    (fun h => hx (by simp [h])), substFVar_openBVar_self (fun h => hx (by simp [h]))] at h0

private theorem exists_instL {b : Bool} {Γ Δ : MS L} {B : SF L} {x : ℕ}
    (hx : x ∉ FV Γ ∪ FV Δ ∪ B.freeVars) (t : TM L)
    (d : LKDeriv b (B.openBVar (.var x) ::ₘ Γ) Δ) : LKH b d.height (B.openBVar t ::ₘ Γ) Δ := by
  have h0 := d.exists_substFVars (Function.update Term.var x t)
  rwa [Multiset.map_cons, map_substFVar_self (fun h => hx (by simp [h])), map_substFVar_self
    (fun h => hx (by simp [h])), substFVar_openBVar_self (fun h => hx (by simp [h]))] at h0

private theorem msFreeVars_map_renameRel (f : RMap L) (M : MS L) :
    FV (M.map (SeqFormula.renameRel f)) = FV M :=
  Multiset.induction_on M (by simp) fun _ _ i => by simp [i, freeVars_renameRel]

/-- Uniform relation-symbol renaming preserves `LK` derivability. -/
theorem renameRel {b : Bool} (f : ∀ {l : ℕ}, L.Relations l → L.Relations l)
    {Γ Δ : Multiset (SeqFormula L)} (d : LKDeriv b Γ Δ) :
    LKDerivable b (Γ.map (SeqFormula.renameRel f)) (Δ.map (SeqFormula.renameRel f)) := by
  induction d
  all_goals simp only [SeqFormula.renameRel, Multiset.map_cons, Multiset.map_singleton,
    Multiset.map_zero, Multiset.map_add, openBVar_renameRel] at *; first
    | exact ⟨.ax _⟩ | exact ⟨.botL⟩ | exact ⟨.topR⟩
    | (rename_i i; first
        | exact i.map .andL | exact i.map .orR | exact i.map .impR | exact i.map (.allL _)
        | exact i.map (.exR _) | exact i.map (.weakL _) | exact i.map (.weakR _)
        | exact i.map (.contrL _) | exact i.map (.contrR _))
    | (rename_i x hx _ i; first
        | exact i.map (.allR x (by simpa [msFreeVars_map_renameRel, freeVars_renameRel] using hx))
        | exact i.map (.exL x (by simpa [msFreeVars_map_renameRel, freeVars_renameRel] using hx)))
    | (rename_i i₁ i₂; first
        | exact lmap2 .andR i₁ i₂ | exact lmap2 .orL i₁ i₂ | exact lmap2 .impL i₁ i₂)
    | (rename_i h _ _ i₁ i₂; exact lmap2 (.cut _ h) i₁ i₂)

/-- Embed a cut-free `LK` derivation into `LK` with cuts. -/
def weakenCut {Γ Δ : Multiset (SeqFormula L)} : LKDeriv false Γ Δ → LKDeriv true Γ Δ
  | .ax A => .ax A | .botL => .botL | .topR => .topR | .andL d => .andL d.weakenCut
  | .andR a b => .andR a.weakenCut b.weakenCut | .orL a b => .orL a.weakenCut b.weakenCut
  | .orR d => .orR d.weakenCut | .impL a b => .impL a.weakenCut b.weakenCut
  | .impR d => .impR d.weakenCut | .allL t d => .allL t d.weakenCut
  | .allR x hx d => .allR x hx d.weakenCut | .exL x hx d => .exL x hx d.weakenCut
  | .exR t d => .exR t d.weakenCut | .weakL A d => .weakL A d.weakenCut
  | .weakR A d => .weakR A d.weakenCut | .contrL A d => .contrL A d.weakenCut
  | .contrR A d => .contrR A d.weakenCut

private theorem sf1 (P : SF L) {X Y F : SF L} {M₁ M₂ : MS L} {S : Set (SF L)} (hF : F ∈ M₂ ∨ F ∈ S)
    (i : F ∈ S → ∃ G ∈ M₁, F.IsSubformula G) (hX : X.IsSubformula P) (hY : Y.IsSubformula P)
    (hP : P ∈ M₂ := by simp) (hM : ∀ Z ∈ M₁, Z = X ∨ Z = Y ∨ Z ∈ M₂ := by
      intro _ hZ; simp only [Multiset.mem_add, Multiset.mem_cons] at hZ ⊢; tauto) :
    ∃ G ∈ M₂, F.IsSubformula G := hF.elim (⟨F, ·, .refl _⟩) fun h =>
  let ⟨Z, hZ, hFZ⟩ := i h; (hM Z hZ).elim (fun e => ⟨P, hP, e ▸ hFZ |>.trans hX⟩) fun h' =>
    h'.elim (fun e => ⟨P, hP, e ▸ hFZ |>.trans hY⟩) (⟨Z, ·, hFZ⟩)

private theorem sf2 (P : SF L) {X Y F : SF L} {M₁ M₂ M₃ : MS L} {S₁ S₂ : Set (SF L)}
    (hF : (F ∈ M₃ ∨ F ∈ S₁) ∨ F ∈ S₂) (i₁ : F ∈ S₁ → ∃ G ∈ M₁, F.IsSubformula G)
    (i₂ : F ∈ S₂ → ∃ G ∈ M₂, F.IsSubformula G) (hX : X.IsSubformula P) (hY : Y.IsSubformula P)
    (hP : P ∈ M₃ := by simp) (h₁ : ∀ Z ∈ M₁, Z = X ∨ Z = X ∨ Z ∈ M₃ := by
      intro _ hZ; simp only [Multiset.mem_add, Multiset.mem_cons] at hZ ⊢
      rcases hZ with h | h <;> (try rcases h with h | h) <;> simp [h])
    (h₂ : ∀ Z ∈ M₂, Z = Y ∨ Z = Y ∨ Z ∈ M₃ := by
      intro _ hZ; simp only [Multiset.mem_add, Multiset.mem_cons] at hZ ⊢
      rcases hZ with h | h <;> (try rcases h with h | h) <;> simp [h]) :
    ∃ G ∈ M₃, F.IsSubformula G :=
  hF.elim (fun h => sf1 P h i₁ hX hX hP h₁) (fun h => sf1 P (Or.inr h) i₂ hY hY hP h₂)

/-- Subformula property for all cut-free `LK` derivations. -/
theorem subformula_property {Γ Δ : Multiset (SeqFormula L)} (d : LKDeriv false Γ Δ)
    {F : SeqFormula L} (hF : F ∈ d.formulas) : ∃ G ∈ Γ + Δ, F.IsSubformula G := by induction d with
  | cut _ h _ _ => cases h
  | ax _ | botL | topR =>
    simp only [formulas, Set.mem_singleton_iff] at hF; exact ⟨_, by simp [hF], .refl _⟩
  | @andL _ _ A B _ i => exact sf1 (A.and B) hF i (.andL (.refl _)) (.andR (.refl _))
  | @orR _ _ A B _ i => exact sf1 (A.or B) hF i (.orL (.refl _)) (.orR (.refl _))
  | @impR _ _ A B _ i => exact sf1 (A.imp B) hF i (.impL (.refl _)) (.impR (.refl _))
  | @allL _ _ A t _ i => exact sf1 A.all hF i (.all t (.refl _)) (.all t (.refl _))
  | @allR _ _ A x _ _ i => exact sf1 A.all hF i (.all (.var x) (.refl _)) (.all (.var x) (.refl _))
  | @exL _ _ A x _ _ i => exact sf1 A.ex hF i (.ex (.var x) (.refl _)) (.ex (.var x) (.refl _))
  | @exR _ _ A t _ i => exact sf1 A.ex hF i (.ex t (.refl _)) (.ex t (.refl _))
  | @andR _ _ A B _ _ i₁ i₂ => exact sf2 (A.and B) hF i₁ i₂ (.andL (.refl _)) (.andR (.refl _))
  | @orL _ _ A B _ _ i₁ i₂ => exact sf2 (A.or B) hF i₁ i₂ (.orL (.refl _)) (.orR (.refl _))
  | @impL _ _ A B _ _ i₁ i₂ => exact sf2 (A.imp B) hF i₁ i₂ (.impL (.refl _)) (.impR (.refl _))
  | weakL _ _ i | weakR _ _ i | contrL _ _ i | contrR _ _ i =>
    exact hF.elim (⟨F, ·, .refl _⟩) fun h => let ⟨Z, hZ, hFZ⟩ := i h
      ⟨Z, by simp only [Multiset.mem_add, Multiset.mem_cons] at hZ ⊢; tauto, hFZ⟩

private theorem lk_subR {b : Bool} {Γ Δ₁ Δ₂ : MS L} (s : ∀ A ∈ Δ₁, A ∈ Δ₂)
    (h : LKDerivable b Γ Δ₁) : LKDerivable b Γ Δ₂ :=
  ms_sub (P := LKDerivable b Γ) (fun A _ h => h.map (.weakR A)) (fun A _ h => h.map (.contrR A)) s h

private theorem lk_sub {b : Bool} {Γ₁ Γ₂ Δ₁ Δ₂ : MS L} (hL : ∀ A ∈ Γ₁, A ∈ Γ₂)
    (hR : ∀ A ∈ Δ₁, A ∈ Δ₂) (h : LKDerivable b Γ₁ Δ₁) : LKDerivable b Γ₂ Δ₂ :=
  ms_sub (P := fun M => LKDerivable b M Δ₂) (fun A _ h => h.map (.weakL A))
    (fun A _ h => h.map (.contrL A)) hL (lk_subR hR h)

private theorem mem_erL {A X : SF L} {G₁ G₂ : MS L} : ∀ Z ∈ G₁ + eraseAll A (X ::ₘ G₂),
    Z ∈ X ::ₘ (G₁ + eraseAll A G₂) := fun _ h => by
  simp only [Multiset.mem_add, Multiset.mem_cons, mem_eraseAll] at h ⊢; tauto

private theorem mem_erR {A X : SF L} {D₁ D₂ : MS L} : ∀ Z ∈ eraseAll A (X ::ₘ D₁) + D₂,
    Z ∈ X ::ₘ (eraseAll A D₁ + D₂) := fun _ h => by
  simp only [Multiset.mem_add, Multiset.mem_cons, mem_eraseAll] at h ⊢; tauto

private theorem lk_a {b : Bool} {Γ₁ Γ₂ Δ₁ Δ₂ : MS L} (h : LKDerivable b Γ₁ Δ₁)
    (hL : ∀ A ∈ Γ₁, A ∈ Γ₂ := by first
      | exact fun _ h => h | exact mem_erL | exact mem_erR
      | (intro _ hZ; simp only [Multiset.mem_add, Multiset.mem_cons, mem_eraseAll] at hZ ⊢; tauto))
    (hR : ∀ A ∈ Δ₁, A ∈ Δ₂ := by first
      | exact fun _ h => h | exact mem_erL | exact mem_erR
      | (intro _ h; simp only [Multiset.mem_add, Multiset.mem_cons, mem_eraseAll] at h ⊢; tauto)) :
    LKDerivable b Γ₂ Δ₂ := lk_sub hL hR h

private abbrev MixK (A : SF L) (G₁ D₁ G₂ D₂ : MS L) := LKD (G₁ + eraseAll A G₂) (eraseAll A D₁ + D₂)

private theorem mixPL {P A : SF L} {G₁ D₁ G₂ D₂ : MS L} (h₁ : P = A → MixK P G₁ D₁ G₂ D₂)
    (h₂ : LKD (P ::ₘ (G₁ + eraseAll A G₂)) (eraseAll A D₁ + D₂)) : MixK A G₁ D₁ (P ::ₘ G₂) D₂ := by
  by_cases h : P = A; · subst h; simp only [MixK, eraseAll_eq rfl]; exact h₁ rfl
  · simp only [MixK, eraseAll_ne h, Multiset.add_cons]; exact h₂

private theorem mixPR {P A : SF L} {G₁ D₁ G₂ D₂ : MS L}
    (h₁ : P = A → MixK P G₁ (P ::ₘ D₁) G₂ D₂)
    (h₂ : LKD (G₁ + eraseAll A G₂) (P ::ₘ (eraseAll A D₁ + D₂))) : MixK A G₁ (P ::ₘ D₁) G₂ D₂ := by
  by_cases h : P = A; · subst h; exact h₁ rfl
  · simp only [MixK, eraseAll_ne h, Multiset.cons_add]; exact h₂

private inductive LKLeftPrinc {L : FirstOrder.Language.{u, v}} : SF L → MS L → MS L → Type (max u v)
  | botL : LKLeftPrinc .bot 0 0
  | andL {Γ Δ B C} : LKT (B ::ₘ C ::ₘ Γ) Δ → LKLeftPrinc (.and B C) Γ Δ
  | orL {Γ Δ B C} : LKT (B ::ₘ Γ) Δ → LKT (C ::ₘ Γ) Δ → LKLeftPrinc (.or B C) Γ Δ
  | impL {Γ Δ B C} : LKT Γ (B ::ₘ Δ) → LKT (C ::ₘ Γ) Δ → LKLeftPrinc (.imp B C) Γ Δ
  | allL {Γ Δ} {B : SF L} (t) : LKT (B.openBVar t ::ₘ Γ) Δ → LKLeftPrinc B.all Γ Δ
  | exL {Γ Δ} {B : SF L} (x : ℕ) (hx : x ∉ FV Γ ∪ FV Δ ∪ B.freeVars) :
      LKT (B.openBVar (.var x) ::ₘ Γ) Δ → LKLeftPrinc B.ex Γ Δ

private def LKLeftPrinc.toDeriv {A : SF L} {Γ Δ : MS L} : LKLeftPrinc A Γ Δ → LKT (A ::ₘ Γ) Δ
  | .botL => .botL | .andL d => .andL d | .orL a b => .orL a b
  | .impL a b => .impL a b | .allL t d => .allL t d | .exL x hx d => .exL x hx d

private inductive LKRightPrinc {L : FirstOrder.Language.{u, v}} :
    SF L → MS L → MS L → Type (max u v)
  | andR {Γ Δ B C} : LKT Γ (B ::ₘ Δ) → LKT Γ (C ::ₘ Δ) → LKRightPrinc (.and B C) Γ Δ
  | orR {Γ Δ B C} : LKT Γ (B ::ₘ C ::ₘ Δ) → LKRightPrinc (.or B C) Γ Δ
  | impR {Γ Δ B C} : LKT (B ::ₘ Γ) (C ::ₘ Δ) → LKRightPrinc (.imp B C) Γ Δ
  | allR {Γ Δ} {B : SF L} (x : ℕ) (hx : x ∉ FV Γ ∪ FV Δ ∪ B.freeVars) :
      LKT Γ (B.openBVar (.var x) ::ₘ Δ) → LKRightPrinc B.all Γ Δ
  | exR {Γ Δ} {B : SF L} (t) : LKT Γ (B.openBVar t ::ₘ Δ) → LKRightPrinc B.ex Γ Δ

private def LKRightPrinc.toDeriv {A : SF L} {Γ Δ : MS L} : LKRightPrinc A Γ Δ → LKT Γ (A ::ₘ Δ)
  | .andR a b => .andR a b | .orR d => .orR d | .impR d => .impR d
  | .allR x hx d => .allR x hx d | .exR t d => .exR t d

private abbrev CutK (A : SF L) := ∀ (B : SF L) {G D}, LKD G (B ::ₘ D) → LKD (B ::ₘ G) D →
  (_ : B.rank < A.rank := by simp only [rank, rank_openBVar]; omega) → LKD G D

private abbrev IHMK (A : SF L) (n : ℕ) := ∀ {G₁ D₁ G₂ D₂} (e₁ : LKT G₁ D₁) (e₂ : LKT G₂ D₂)
  (_ : e₁.height + e₂.height < n := by
    simp only [LKRightPrinc.toDeriv, LKLeftPrinc.toDeriv, height]; omega), MixK A G₁ D₁ G₂ D₂

private theorem lk_mix_right {A : SF L} {Γ₁ Δ₁ Γ₂ Δ₂ : MS L} (d₁ : LKT Γ₁ Δ₁) (d₂ : LKT Γ₂ Δ₂)
    (hA₂ : A ∈ Γ₂) (ihH : IHMK A (d₁.height + d₂.height))
    (hPrinc : ∀ {Γ₂' Δ₂'} (p : LKLeftPrinc A Γ₂' Δ₂'),
      IHMK A (d₁.height + p.toDeriv.height) → MixK A Γ₁ Δ₁ Γ₂' Δ₂') : MixK A Γ₁ Δ₁ Γ₂ Δ₂ := by
  let mL {P G₂'} (p : LKLeftPrinc P G₂' Δ₂)
      (h₂ : LKD (P ::ₘ (Γ₁ + eraseAll A G₂')) (eraseAll A Δ₁ + Δ₂))
      (hp : d₂.height = p.toDeriv.height := by rfl) :=
    mixPL (P := P) (A := A) (G₁ := Γ₁) (D₁ := Δ₁) (G₂ := G₂') (D₂ := Δ₂)
      (fun e => by subst e; exact hPrinc p fun e₁ e₂ hh => ihH e₁ e₂ (hp.symm ▸ hh)) h₂
  cases d₂ with
  | cut _ h _ _ => cases h | topR => simp at hA₂
  | ax _ => rcases Multiset.mem_singleton.mp hA₂ with rfl
            exact lk_sub (fun _ hZ => by simp [hZ])
              (fun Z hZ => by by_cases hZA : Z = A <;> simp [hZA, hZ, mem_eraseAll]) ⟨d₁⟩
  | botL => rcases Multiset.mem_singleton.mp hA₂ with rfl; simp only [MixK]
            rw [← Multiset.cons_zero, eraseAll_eq rfl]; exact hPrinc .botL fun a b c => ihH a b c
  | weakL _ d | contrL _ d | weakR _ d | contrR _ d => exact lk_a (ihH d₁ d)
  | andR a b =>
    simp only [MixK, Multiset.add_cons]; exact lmap2 .andR (lk_a (ihH d₁ a)) (lk_a (ihH d₁ b))
  | orR d => simp only [MixK, Multiset.add_cons]; exact (lk_a (ihH d₁ d)).map .orR
  | impR d => simp only [MixK, Multiset.add_cons]; exact (lk_a (ihH d₁ d)).map .impR
  | exR t d => simp only [MixK, Multiset.add_cons]; exact (lk_a (ihH d₁ d)).map (.exR t)
  | @allR _ Δ₂' B x hx d =>
    let z := freshVar (FV (Γ₁ + eraseAll A Γ₂) ∪ FV (eraseAll A Δ₁ + Δ₂') ∪ B.freeVars)
    rcases exists_instR hx (.var z) d with ⟨e, he⟩; simp only [MixK, Multiset.add_cons]
    exact Nonempty.map (.allR z (freshVar_not_mem _)) (lk_a (ihH d₁ e (by simp [he, height])))
  | andL d => exact mL (.andL d) ((lk_a (ihH d₁ d)).map .andL)
  | orL a b => exact mL (.orL a b) (lmap2 .orL (lk_a (ihH d₁ a)) (lk_a (ihH d₁ b)))
  | impL a b => exact mL (.impL a b) (lmap2 .impL (lk_a (ihH d₁ a)) (lk_a (ihH d₁ b)))
  | allL t d => exact mL (.allL t d) (Nonempty.map (.allL t) (lk_a (ihH d₁ d)))
  | @exL Γ₂' _ B x hx d =>
    refine mL (.exL x hx d) ?_
    let z := freshVar (FV (Γ₁ + eraseAll A Γ₂') ∪ FV (eraseAll A Δ₁ + Δ₂) ∪ B.freeVars)
    rcases exists_instL hx (.var z) d with ⟨e, he⟩
    exact Nonempty.map (.exL z (freshVar_not_mem _)) (lk_a (ihH d₁ e (by simp [he, height])))

private theorem lk_mix_princ {A : SF L} {Γ₁ Δ₁' Γ₂' Δ₂' : MS L} (r : LKRightPrinc A Γ₁ Δ₁')
    (p : LKLeftPrinc A Γ₂' Δ₂') (ic : CutK A) (hH : IHMK A (r.toDeriv.height + p.toDeriv.height)) :
    MixK A Γ₁ (A ::ₘ Δ₁') Γ₂' Δ₂' := by simp only [MixK, eraseAll_eq rfl]; cases r with
  | @andR _ _ B C a b =>
    let .andL d := p
    exact ic C (lk_a (hH b (.andL d))) (ic B (lk_a (hH a (.andL d))) (lk_a (hH (.andR a b) d)))
  | @orR _ _ B C d =>
    let .orL a b := p
    exact ic C (ic B (lk_a (hH d (.orL a b))) (lk_a (hH (.orR d) a))) (lk_a (hH (.orR d) b))
  | @impR _ _ B C d =>
    let .impL a b := p
    exact ic C (ic B (lk_a (hH (.impR d) a)) (lk_a (hH d (.impL a b)))) (lk_a (hH (.impR d) b))
  | @allR _ _ B x hx d =>
    let .allL t d₂ := p; rcases exists_instR hx t d with ⟨e, he⟩
    exact ic (B.openBVar t) (lk_a (hH e (.allL t d₂)
      (by simp [he, LKRightPrinc.toDeriv, LKLeftPrinc.toDeriv, height])))
      (lk_a (hH (.allR x hx d) d₂))
  | @exR _ _ B t d =>
    let .exL x hx d₂ := p; rcases exists_instL hx t d₂ with ⟨e, he⟩
    exact ic (B.openBVar t) (lk_a (hH d (.exL x hx d₂))) (lk_a (hH (.exR t d) e
      (by simp [he, LKRightPrinc.toDeriv, LKLeftPrinc.toDeriv, height])))

private theorem lk_mix :
    ∀ (p : ℕ × ℕ) (A : SF L) {Γ₁ Δ₁ Γ₂ Δ₂ : MS L} (d₁ : LKT Γ₁ Δ₁) (d₂ : LKT Γ₂ Δ₂),
      p = (A.rank, d₁.height + d₂.height) → MixK A Γ₁ Δ₁ Γ₂ Δ₂ := by
  intro p; induction p using (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction with
  | h p ih =>
   intro A Γ₁ Δ₁ Γ₂ Δ₂ d₁ d₂ hp
   have ihCut : CutK A := fun B _ _ ⟨e₁⟩ ⟨e₂⟩ hBr =>
     lk_a (ih (B.rank, e₁.height + e₂.height) (hp ▸ Prod.Lex.left _ _ hBr) B e₁ e₂ rfl)
   have ihH : IHMK A (d₁.height + d₂.height) := fun e₁ e₂ hh =>
     ih (A.rank, e₁.height + e₂.height) (hp ▸ Prod.Lex.right _ hh) A e₁ e₂ rfl
   by_cases hA₁ : A ∉ Δ₁
   · exact lk_sub (fun _ hZ => by simp [hZ])
       (fun Z hZ => by simp [mem_eraseAll, hZ, show Z ≠ A from fun e => hA₁ (e ▸ hZ)]) ⟨d₁⟩
   by_cases hA₂ : A ∉ Γ₂
   · exact lk_sub (fun Z hZ => by simp [mem_eraseAll, hZ, show Z ≠ A from fun e => hA₂ (e ▸ hZ)])
       (fun _ hZ => by simp [hZ]) ⟨d₂⟩
   push Not at hA₁ hA₂
   let mR {P D₁'} (r : LKRightPrinc P Γ₁ D₁')
       (h₂ : LKD (Γ₁ + eraseAll A Γ₂) (P ::ₘ (eraseAll A D₁' + Δ₂)))
       (hr : d₁.height = r.toDeriv.height := by rfl) :=
     mixPR (P := P) (A := A) (G₁ := Γ₁) (D₁ := D₁') (G₂ := Γ₂) (D₂ := Δ₂) (fun e => by
       subst e; exact lk_mix_right r.toDeriv d₂ hA₂ (fun a b h => ihH a b (hr.symm ▸ h)) fun p hH =>
         lk_mix_princ r p (fun B {_ _} a b h => ihCut B a b h) fun a b c => hH a b c) h₂
   cases d₁ with
   | cut _ h _ _ => cases h | botL => simp at hA₁
   | ax _ => rcases Multiset.mem_singleton.mp hA₁ with rfl
             exact lk_sub (fun Z hZ => by by_cases hZA : Z = A <;> simp [hZA, hZ, mem_eraseAll])
               (fun _ hZ => by simp [hZ]) ⟨d₂⟩
   | topR => rcases Multiset.mem_singleton.mp hA₁ with rfl
             exact lk_mix_right .topR d₂ hA₂ (fun a b c => ihH a b c) fun p _ => nomatch p
   | weakL _ d | contrL _ d | weakR _ d | contrR _ d => exact lk_a (ihH d d₂)
   | andL d => simp only [MixK, Multiset.cons_add]; exact (lk_a (ihH d d₂)).map .andL
   | allL t d => simp only [MixK, Multiset.cons_add]; exact Nonempty.map (.allL t) (lk_a (ihH d d₂))
   | orL a b =>
     simp only [MixK, Multiset.cons_add]; exact lmap2 .orL (lk_a (ihH a d₂)) (lk_a (ihH b d₂))
   | impL a b =>
     simp only [MixK, Multiset.cons_add]; exact lmap2 .impL (lk_a (ihH a d₂)) (lk_a (ihH b d₂))
   | @exL Γ₁' Δ₁ B x hx d =>
     let z := freshVar (FV (Γ₁' + eraseAll A Γ₂) ∪ FV (eraseAll A Δ₁ + Δ₂) ∪ B.freeVars)
     rcases exists_instL hx (.var z) d with ⟨e, he⟩; simp only [MixK, Multiset.cons_add]
     exact Nonempty.map (.exL z (freshVar_not_mem _)) (lk_a (ihH e d₂ (by simp [he, height])))
   | andR a b => exact mR (.andR a b) (lmap2 .andR (lk_a (ihH a d₂)) (lk_a (ihH b d₂)))
   | orR d => exact mR (.orR d) ((lk_a (ihH d d₂)).map .orR)
   | impR d => exact mR (.impR d) ((lk_a (ihH d d₂)).map .impR)
   | exR t d => exact mR (.exR t d) (Nonempty.map (.exR t) (lk_a (ihH d d₂)))
   | @allR Γ₁ Δ₁' B x hx d =>
     refine mR (.allR x hx d) ?_
     let z := freshVar (FV (Γ₁ + eraseAll A Γ₂) ∪ FV (eraseAll A Δ₁' + Δ₂) ∪ B.freeVars)
     rcases exists_instR hx (.var z) d with ⟨e, he⟩
     exact Nonempty.map (.allR z (freshVar_not_mem _)) (lk_a (ihH e d₂ (by simp [he, height])))

/-- Admissibility of the `cut` rule in cut-free `LK`. -/
theorem cut_admissible {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (SeqFormula L)} (A : SeqFormula L)
    (h₁ : LKDerivable false Γ₁ (A ::ₘ Δ₁)) (h₂ : LKDerivable false (A ::ₘ Γ₂) Δ₂) :
    LKDerivable false (Γ₁ + Γ₂) (Δ₁ + Δ₂) :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; lk_a (lk_mix (A.rank, d₁.height + d₂.height) A d₁ d₂ rfl)

/-- Gentzen's Hauptsatz for `LK`: cut-elimination. -/
theorem cutElim {Γ Δ : Multiset (SeqFormula L)} (d : LKDeriv true Γ Δ) :
    LKDerivable false Γ Δ := by
  induction d; all_goals first
    | exact ⟨.ax _⟩ | exact ⟨.botL⟩ | exact ⟨.topR⟩
    | (rename_i i; first
        | exact i.map .andL | exact i.map .orR | exact i.map .impR | exact i.map (.allL _)
        | exact i.map (.exR _) | exact i.map (.weakL _) | exact i.map (.weakR _)
        | exact i.map (.contrL _) | exact i.map (.contrR _))
    | (rename_i x hx _ i; first | exact i.map (.allR x hx) | exact i.map (.exL x hx))
    | (rename_i i₁ i₂; first
        | exact lmap2 .andR i₁ i₂ | exact lmap2 .orL i₁ i₂
        | exact lmap2 .impL i₁ i₂ | exact cut_admissible _ i₁ i₂)

/-- No cut-free `LK` derivation can prove a sequent with empty antecedent and all-`⊥` succedent. -/
theorem not_cutFree_bot_multiset {Γ Δ : Multiset (SeqFormula L)} (d : LKDeriv false Γ Δ)
    (hΓ : Γ = 0) (hΔ : ∀ F ∈ Δ, F = .bot) : False := by induction d with
  | cut _ h _ _ => cases h | weakR _ _ ih => exact ih hΓ (pT hΔ)
  | contrR A _ ih => exact ih hΓ (pC (hΔ A (by simp)) hΔ) | _ => simp at hΓ hΔ

end LKDeriv

/-- Gentzen's Hauptsatz for `LK`: cut-elimination, subformula property, and consistency. -/
theorem gentzenLK_cutElimination_subformula (L : FirstOrder.Language.{u, v}) :
    (∀ Γ Δ : Multiset (SeqFormula L), LKDerivable true Γ Δ ↔ LKDerivable false Γ Δ) ∧
    (∀ {Γ Δ : Multiset (SeqFormula L)} (d : LKDeriv false Γ Δ) {F : SeqFormula L},
      F ∈ d.formulas → ∃ G ∈ Γ + Δ, F.IsSubformula G) ∧
    (¬ LKDerivable true (0 : Multiset (SeqFormula L)) 0) ∧
    (¬ LKDerivable true (0 : Multiset (SeqFormula L)) {.bot}) :=
  ⟨fun _ _ => ⟨fun ⟨d⟩ => d.cutElim, fun ⟨d⟩ => ⟨d.weakenCut⟩⟩,
    fun d _ hF => d.subformula_property hF,
    fun ⟨d⟩ => let ⟨d'⟩ := d.cutElim; d'.not_cutFree_bot_multiset rfl (by simp),
    fun ⟨d⟩ => let ⟨d'⟩ := d.cutElim; d'.not_cutFree_bot_multiset rfl (by simp)⟩

/-! ### Section 3: Intuitionistic Sequent Calculus `LJ` and Cut-Elimination -/

/-- Gentzen's single-succedent intuitionistic sequent calculus `LJ` (`b = true` permits `cut`). -/
inductive LJDeriv {L : FirstOrder.Language.{u, v}} (b : Bool) :
    Multiset (SeqFormula L) → Option (SeqFormula L) → Type (max u v)
  | ax (A : SeqFormula L) : LJDeriv b {A} (some A)
  | botL : LJDeriv b {.bot} none | topR : LJDeriv b 0 (some .top)
  | andL {Γ Δ A B} : LJDeriv b (A ::ₘ B ::ₘ Γ) Δ → LJDeriv b (.and A B ::ₘ Γ) Δ
  | andR {Γ A B} : LJDeriv b Γ (some A) → LJDeriv b Γ (some B) → LJDeriv b Γ (some (.and A B))
  | orL {Γ Δ A B} : LJDeriv b (A ::ₘ Γ) Δ → LJDeriv b (B ::ₘ Γ) Δ → LJDeriv b (.or A B ::ₘ Γ) Δ
  | orR₁ {Γ A B} : LJDeriv b Γ (some A) → LJDeriv b Γ (some (.or A B))
  | orR₂ {Γ A B} : LJDeriv b Γ (some B) → LJDeriv b Γ (some (.or A B))
  | impL {Γ Δ A B} : LJDeriv b Γ (some A) → LJDeriv b (B ::ₘ Γ) Δ → LJDeriv b (.imp A B ::ₘ Γ) Δ
  | impR {Γ A B} : LJDeriv b (A ::ₘ Γ) (some B) → LJDeriv b Γ (some (.imp A B))
  | allL {Γ Δ} {A : SeqFormula L} (t) : LJDeriv b (A.openBVar t ::ₘ Γ) Δ → LJDeriv b (A.all ::ₘ Γ) Δ
  | allR {Γ} {A : SeqFormula L} (x : ℕ) (hx : x ∉ msFreeVars Γ ∪ A.freeVars) :
      LJDeriv b Γ (some (A.openBVar (.var x))) → LJDeriv b Γ (some A.all)
  | exL {Γ Δ} {A : SeqFormula L} (x : ℕ) (hx : x ∉ msFreeVars Γ ∪ optFreeVars Δ ∪ A.freeVars) :
      LJDeriv b (A.openBVar (.var x) ::ₘ Γ) Δ → LJDeriv b (A.ex ::ₘ Γ) Δ
  | exR {Γ} {A : SeqFormula L} (t) : LJDeriv b Γ (some (A.openBVar t)) → LJDeriv b Γ (some A.ex)
  | weakL {Γ Δ} (A : SeqFormula L) : LJDeriv b Γ Δ → LJDeriv b (A ::ₘ Γ) Δ
  | weakR {Γ} (A : SeqFormula L) : LJDeriv b Γ none → LJDeriv b Γ (some A)
  | contrL {Γ Δ} (A : SeqFormula L) : LJDeriv b (A ::ₘ A ::ₘ Γ) Δ → LJDeriv b (A ::ₘ Γ) Δ
  | cut {Γ₁ Γ₂ Δ} (A : SeqFormula L) (h : b = true) :
      LJDeriv b Γ₁ (some A) → LJDeriv b (A ::ₘ Γ₂) Δ → LJDeriv b (Γ₁ + Γ₂) Δ

/-- Derivability in `LJ` (with or without `cut`). -/
@[expose] def LJDerivable {L : FirstOrder.Language.{u, v}} (b : Bool)
    (Γ : Multiset (SeqFormula L)) (Δ : Option (SeqFormula L)) : Prop := Nonempty (LJDeriv b Γ Δ)

private abbrev LJT (Γ : MS L) (Δ : OS L) := LJDeriv false Γ Δ

private abbrev LJD (Γ : MS L) (Δ : OS L) := LJDerivable false Γ Δ

namespace LJDeriv

/-- Derivation tree height for `LJ`. -/
def height {b : Bool} {Γ : Multiset (SeqFormula L)} {Δ : Option (SeqFormula L)} : LJDeriv b Γ Δ → ℕ
  | .ax _ | .botL | .topR => 0
  | .andL d | .orR₁ d | .orR₂ d | .impR d | .allL _ d | .allR _ _ d | .exL _ _ d | .exR _ d
  | .weakL _ d | .weakR _ d | .contrL _ d => d.height + 1
  | .andR a b | .orL a b | .impL a b | .cut _ _ a b => max a.height b.height + 1

private abbrev LJH (b : Bool) (n : ℕ) (Γ : MS L) (Δ : OS L) :=
  HasH (height (b := b) (Γ := Γ) (Δ := Δ)) n

private theorem exists_substFVars {b : Bool} {Γ : MS L} {Δ : OS L} (d : LJDeriv b Γ Δ)
    (σ : ℕ → TM L) : LJH b d.height (Γ.map (substFVars σ)) (Δ.map (substFVars σ)) := by
  induction d generalizing σ
  all_goals simp only [height, substFVars, mapTerm, mapTerm_const, Multiset.map_cons,
    Multiset.map_singleton, Multiset.map_zero, Multiset.map_add, Option.map_some,
    Option.map_none] at *; try first
    | exact ⟨.ax _, rfl⟩ | exact ⟨.botL, rfl⟩ | exact ⟨.topR, rfl⟩
    | (rename_i i; first
        | exact hh1 .andL (i σ) | exact hh1 .orR₁ (i σ) | exact hh1 .orR₂ (i σ)
        | exact hh1 .impR (i σ) | exact hh1 (.weakL _) (i σ) | exact hh1 (.weakR _) (i σ)
        | exact hh1 (.contrL _) (i σ))
    | (rename_i i₁ i₂; first
        | exact hh2 .andR (i₁ σ) (i₂ σ) | exact hh2 .orL (i₁ σ) (i₂ σ)
        | exact hh2 .impL (i₁ σ) (i₂ σ))
    | (rename_i h _ _ i₁ i₂; exact hh2 (.cut _ h) (i₁ σ) (i₂ σ))
    | (rename_i t _ i; first
        | exact hh1 (.allL _) (by simpa [← substFVars_def, substFVars_openBVar] using i σ)
        | exact hh1 (.exR _) (by simpa [← substFVars_def, substFVars_openBVar] using i σ))
  · rename_i Γ A x hx _ ih
    let z := freshVar (FV (Γ.map (substFVars σ)) ∪ (A.substFVars σ).freeVars)
    have h0 := ih (Function.update σ x (.var z))
    simp only [← substFVars_def, substFVars_openBVar, Term.subst, Function.update_self] at h0 ⊢
    rw [map_substFVars_upd (fun h => hx (by simp [h])),
      substFVars_upd (fun h => hx (by simp [h]))] at h0
    exact hh1 (.allR z (freshVar_not_mem _)) h0
  · rename_i Γ Δ A x hx _ ih
    let z := freshVar (FV (Γ.map (substFVars σ)) ∪ FVO (Δ.map (substFVars σ)) ∪
      (A.substFVars σ).freeVars)
    have h0 := ih (Function.update σ x (.var z))
    simp only [← substFVars_def, substFVars_openBVar, Term.subst, Function.update_self] at h0 ⊢
    rw [map_substFVars_upd (fun h => hx (by simp [h])), opt_substFVars_upd
      (fun h => hx (by simp [h])), substFVars_upd (fun h => hx (by simp [h]))] at h0
    exact hh1 (.exL z (freshVar_not_mem _)) h0

private theorem exists_instR {b : Bool} {Γ : MS L} {B : SF L} {x : ℕ} (hx : x ∉ FV Γ ∪ B.freeVars)
    (t : TM L) (d : LJDeriv b Γ (some (B.openBVar (.var x)))) :
    LJH b d.height Γ (some (B.openBVar t)) := by
  have h0 := d.exists_substFVars (Function.update Term.var x t)
  rwa [map_substFVar_self (fun h => hx (by simp [h])), Option.map_some,
    substFVar_openBVar_self (fun h => hx (by simp [h]))] at h0

private theorem exists_instL {b : Bool} {Γ : MS L} {Δ : OS L} {B : SF L} {x : ℕ}
    (hx : x ∉ FV Γ ∪ FVO Δ ∪ B.freeVars) (t : TM L)
    (d : LJDeriv b (B.openBVar (.var x) ::ₘ Γ) Δ) : LJH b d.height (B.openBVar t ::ₘ Γ) Δ := by
  have h0 := d.exists_substFVars (Function.update Term.var x t)
  rwa [Multiset.map_cons, map_substFVar_self (fun h => hx (by simp [h])), opt_substFVar_self
    (fun h => hx (by simp [h])), substFVar_openBVar_self (fun h => hx (by simp [h]))] at h0

/-- Embed a cut-free `LJ` derivation into `LJ` with cuts. -/
def weakenCut {Γ : Multiset (SeqFormula L)} {Δ : Option (SeqFormula L)} :
    LJDeriv false Γ Δ → LJDeriv true Γ Δ
  | .ax A => .ax A | .botL => .botL | .topR => .topR | .andL d => .andL d.weakenCut
  | .andR a b => .andR a.weakenCut b.weakenCut | .orL a b => .orL a.weakenCut b.weakenCut
  | .orR₁ d => .orR₁ d.weakenCut | .orR₂ d => .orR₂ d.weakenCut
  | .impL a b => .impL a.weakenCut b.weakenCut | .impR d => .impR d.weakenCut
  | .allL t d => .allL t d.weakenCut | .allR x hx d => .allR x hx d.weakenCut
  | .exL x hx d => .exL x hx d.weakenCut | .exR t d => .exR t d.weakenCut
  | .weakL A d => .weakL A d.weakenCut | .weakR A d => .weakR A d.weakenCut
  | .contrL A d => .contrL A d.weakenCut

private theorem lj_subL {b : Bool} {Γ₁ Γ₂ : MS L} {Δ : OS L} (hsub : ∀ A ∈ Γ₁, A ∈ Γ₂)
    (h : LJDerivable b Γ₁ Δ) : LJDerivable b Γ₂ Δ :=
  ms_sub (P := fun M => LJDerivable b M Δ) (fun A _ h => h.map (.weakL A))
    (fun A _ h => h.map (.contrL A)) hsub h

private theorem lj_aL {b : Bool} {Γ₁ Γ₂ : MS L} {Δ : OS L} (h : LJDerivable b Γ₁ Δ)
    (hsub : ∀ A ∈ Γ₁, A ∈ Γ₂ := by
      intro _ hZ; simp only [Multiset.mem_add, Multiset.mem_cons, mem_eraseAll] at hZ ⊢; tauto) :
    LJDerivable b Γ₂ Δ := lj_subL hsub h

private abbrev MixJ (A : SF L) (G₁ G₂ : MS L) (D₂ : OS L) := LJD (G₁ + eraseAll A G₂) D₂

private theorem lj_mixP {P A : SF L} {G₁ G₂ : MS L} {D₂ : OS L} (h₁ : P = A → MixJ P G₁ G₂ D₂)
    (h₂ : LJD (P ::ₘ (G₁ + eraseAll A G₂)) D₂) : MixJ A G₁ (P ::ₘ G₂) D₂ := by
  by_cases h : P = A; · subst h; simp only [MixJ, eraseAll_eq rfl]; exact h₁ rfl
  · simp only [MixJ, eraseAll_ne h, Multiset.add_cons]; exact h₂

private inductive LJLeftPrinc {L : FirstOrder.Language.{u, v}} : SF L → MS L → OS L → Type (max u v)
  | botL : LJLeftPrinc .bot 0 none
  | andL {Γ Δ B C} : LJT (B ::ₘ C ::ₘ Γ) Δ → LJLeftPrinc (.and B C) Γ Δ
  | orL {Γ Δ B C} : LJT (B ::ₘ Γ) Δ → LJT (C ::ₘ Γ) Δ → LJLeftPrinc (.or B C) Γ Δ
  | impL {Γ Δ B C} : LJT Γ (some B) → LJT (C ::ₘ Γ) Δ → LJLeftPrinc (.imp B C) Γ Δ
  | allL {Γ Δ} {B : SF L} (t) : LJT (B.openBVar t ::ₘ Γ) Δ → LJLeftPrinc B.all Γ Δ
  | exL {Γ Δ} {B : SF L} (x : ℕ) (hx : x ∉ FV Γ ∪ FVO Δ ∪ B.freeVars) :
      LJT (B.openBVar (.var x) ::ₘ Γ) Δ → LJLeftPrinc B.ex Γ Δ

private def LJLeftPrinc.toDeriv {A : SF L} {Γ : MS L} {Δ : OS L} :
    LJLeftPrinc A Γ Δ → LJT (A ::ₘ Γ) Δ
  | .botL => .botL | .andL d => .andL d | .orL a b => .orL a b
  | .impL a b => .impL a b | .allL t d => .allL t d | .exL x hx d => .exL x hx d

private inductive LJRightPrinc {L : FirstOrder.Language.{u, v}} : SF L → MS L → Type (max u v)
  | andR {Γ B C} : LJT Γ (some B) → LJT Γ (some C) → LJRightPrinc (.and B C) Γ
  | orR₁ {Γ B C} : LJT Γ (some B) → LJRightPrinc (.or B C) Γ
  | orR₂ {Γ B C} : LJT Γ (some C) → LJRightPrinc (.or B C) Γ
  | impR {Γ B C} : LJT (B ::ₘ Γ) (some C) → LJRightPrinc (.imp B C) Γ
  | allR {Γ} {B : SF L} (x : ℕ) (hx : x ∉ FV Γ ∪ B.freeVars) :
      LJT Γ (some (B.openBVar (.var x))) → LJRightPrinc B.all Γ
  | exR {Γ} {B : SF L} (t) : LJT Γ (some (B.openBVar t)) → LJRightPrinc B.ex Γ

private def LJRightPrinc.toDeriv {A : SF L} {Γ : MS L} : LJRightPrinc A Γ → LJT Γ (some A)
  | .andR a b => .andR a b | .orR₁ d => .orR₁ d | .orR₂ d => .orR₂ d
  | .impR d => .impR d | .allR x hx d => .allR x hx d | .exR t d => .exR t d

private abbrev CutJ (A : SF L) := ∀ (B : SF L) {G D}, LJD G (some B) → LJD (B ::ₘ G) D →
  (_ : B.rank < A.rank := by simp only [rank, rank_openBVar]; omega) → LJD G D

private abbrev IHMJ (A : SF L) (n : ℕ) := ∀ {G₁ G₂ D₂} (e₁ : LJT G₁ (some A)) (e₂ : LJT G₂ D₂)
  (_ : e₁.height + e₂.height < n := by
    simp only [LJRightPrinc.toDeriv, LJLeftPrinc.toDeriv, height]; omega), MixJ A G₁ G₂ D₂

private theorem lj_mix_right {A : SF L} {Γ₁ Γ₂ : MS L} {Δ₂ : OS L} (d₁ : LJT Γ₁ (some A))
    (d₂ : LJT Γ₂ Δ₂) (hA₂ : A ∈ Γ₂) (ihH : IHMJ A (d₁.height + d₂.height))
    (hPrinc : ∀ {Γ₂' Δ₂'} (p : LJLeftPrinc A Γ₂' Δ₂'),
      IHMJ A (d₁.height + p.toDeriv.height) → MixJ A Γ₁ Γ₂' Δ₂') : MixJ A Γ₁ Γ₂ Δ₂ := by
  let mL {P G₂'} (p : LJLeftPrinc P G₂' Δ₂) (h₂ : LJD (P ::ₘ (Γ₁ + eraseAll A G₂')) Δ₂)
      (hp : d₂.height = p.toDeriv.height := by rfl) :=
    lj_mixP (P := P) (A := A) (G₁ := Γ₁) (G₂ := G₂') (D₂ := Δ₂) (fun e => by
      subst e; exact hPrinc p fun e₁ e₂ hh => ihH e₁ e₂ (hp.symm ▸ hh)) h₂
  cases d₂ with
  | cut _ h _ _ => cases h | topR => simp at hA₂
  | ax _ => rcases Multiset.mem_singleton.mp hA₂ with rfl; exact lj_aL ⟨d₁⟩
  | botL => rcases Multiset.mem_singleton.mp hA₂ with rfl; simp only [MixJ]
            rw [← Multiset.cons_zero, eraseAll_eq rfl]; exact hPrinc .botL fun a b c => ihH a b c
  | weakL _ d | contrL _ d => exact lj_aL (ihH d₁ d)
  | weakR C d => exact (ihH d₁ d).map (.weakR C) | orR₁ d => exact (ihH d₁ d).map .orR₁
  | orR₂ d => exact (ihH d₁ d).map .orR₂ | exR t d => exact (ihH d₁ d).map (.exR t)
  | impR d => exact (lj_aL (ihH d₁ d)).map .impR
  | andR a b => exact lmap2 .andR (ihH d₁ a) (ihH d₁ b)
  | @allR _ B x hx d =>
    let z := freshVar (FV (Γ₁ + eraseAll A Γ₂) ∪ B.freeVars)
    rcases exists_instR hx (.var z) d with ⟨e, he⟩
    exact (ihH d₁ e (by rw [he]; simp [height])).map (.allR z (freshVar_not_mem _))
  | andL d => exact mL (.andL d) ((lj_aL (ihH d₁ d)).map .andL)
  | orL a b => exact mL (.orL a b) (lmap2 .orL (lj_aL (ihH d₁ a)) (lj_aL (ihH d₁ b)))
  | impL a b => exact mL (.impL a b) (lmap2 .impL (ihH d₁ a) (lj_aL (ihH d₁ b)))
  | allL t d => exact mL (.allL t d) ((lj_aL (ihH d₁ d)).map (.allL t))
  | @exL Γ₂' _ B x hx d =>
    refine mL (.exL x hx d) ?_
    let z := freshVar (FV (Γ₁ + eraseAll A Γ₂') ∪ FVO Δ₂ ∪ B.freeVars)
    rcases exists_instL hx (.var z) d with ⟨e, he⟩
    exact (lj_aL (ihH d₁ e (by rw [he]; simp [height]))).map (.exL z (freshVar_not_mem _))

private theorem lj_mix_princ {A : SF L} {Γ₁ Γ₂' : MS L} {Δ₂' : OS L} (r : LJRightPrinc A Γ₁)
    (p : LJLeftPrinc A Γ₂' Δ₂') (ic : CutJ A) (hH : IHMJ A (r.toDeriv.height + p.toDeriv.height)) :
    MixJ A Γ₁ Γ₂' Δ₂' := by cases r with
  | @andR _ B C a b =>
    let .andL d := p; exact ic C (lj_aL ⟨b⟩) (ic B (lj_aL ⟨a⟩) (lj_aL (hH (.andR a b) d)))
  | @orR₁ _ B _ d => let .orL a _ := p; exact ic B (lj_aL ⟨d⟩) (lj_aL (hH (.orR₁ d) a))
  | @orR₂ _ _ C d => let .orL _ b := p; exact ic C (lj_aL ⟨d⟩) (lj_aL (hH (.orR₂ d) b))
  | @impR _ B C d =>
    let .impL a b := p
    exact ic C (ic B (lj_aL (hH (.impR d) a)) (lj_aL ⟨d⟩)) (lj_aL (hH (.impR d) b))
  | @allR _ B x hx d =>
    let .allL t d₂ := p; rcases exists_instR hx t d with ⟨e₁, _⟩
    exact ic (B.openBVar t) (lj_aL ⟨e₁⟩) (lj_aL (hH (.allR x hx d) d₂))
  | @exR _ B t d =>
    let .exL x hx d₂ := p; rcases exists_instL hx t d₂ with ⟨e, he⟩
    exact ic (B.openBVar t) (lj_aL ⟨d⟩) (lj_aL (hH (.exR t d) e
      (by simp [he, LJRightPrinc.toDeriv, LJLeftPrinc.toDeriv, height])))

private theorem lj_mix :
    ∀ (p : ℕ × ℕ) (A : SF L) {Γ₁ Γ₂ : MS L} {Δ₂ : OS L} (d₁ : LJT Γ₁ (some A)) (d₂ : LJT Γ₂ Δ₂),
      p = (A.rank, d₁.height + d₂.height) → MixJ A Γ₁ Γ₂ Δ₂ := by
  intro p; induction p using (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction with
  | h p ih =>
   intro A Γ₁ Γ₂ Δ₂ d₁ d₂ hp
   have ihCut : CutJ A := fun B _ _ ⟨e₁⟩ ⟨e₂⟩ hBr =>
     lj_aL (ih (B.rank, e₁.height + e₂.height) (hp ▸ Prod.Lex.left _ _ hBr) B e₁ e₂ rfl)
   have ihH : IHMJ A (d₁.height + d₂.height) := fun e₁ e₂ hh =>
     ih (A.rank, e₁.height + e₂.height) (hp ▸ Prod.Lex.right _ hh) A e₁ e₂ rfl
   by_cases hA₂ : A ∉ Γ₂
   · exact lj_subL
       (fun Z hZ => by simp [mem_eraseAll, hZ, show Z ≠ A from fun e => hA₂ (e ▸ hZ)]) ⟨d₂⟩
   push Not at hA₂
   let rp (r : LJRightPrinc A Γ₁) (hr : d₁.height = r.toDeriv.height := by rfl) :=
     lj_mix_right r.toDeriv d₂ hA₂ (fun a b h => ihH a b (hr.symm ▸ h)) fun p hH =>
       lj_mix_princ r p (fun B {_ _} a b h => ihCut B a b h) fun a b c => hH a b c
   cases d₁ with
   | cut _ h _ _ => cases h
   | topR => exact lj_mix_right .topR d₂ hA₂ (fun a b c => ihH a b c) fun p _ => nomatch p
   | ax _ =>
     exact lj_subL (fun Z hZ => by by_cases hZA : Z = A <;> simp [hZA, hZ, mem_eraseAll]) ⟨d₂⟩
   | weakR _ d => have h0 : LJD (Γ₁ + eraseAll A Γ₂) none := lj_aL ⟨d⟩
                  cases Δ₂ with | none => exact h0 | some C => exact h0.map (.weakR C)
   | weakL _ d | contrL _ d => exact lj_aL (ihH d d₂)
   | andL d => simp only [MixJ, Multiset.cons_add]; exact (lj_aL (ihH d d₂)).map .andL
   | allL t d => simp only [MixJ, Multiset.cons_add]; exact (lj_aL (ihH d d₂)).map (.allL t)
   | orL a b =>
     simp only [MixJ, Multiset.cons_add]; exact lmap2 .orL (lj_aL (ihH a d₂)) (lj_aL (ihH b d₂))
   | impL a b =>
     simp only [MixJ, Multiset.cons_add]; exact lmap2 .impL (lj_aL ⟨a⟩) (lj_aL (ihH b d₂))
   | @exL Γ₁' _ B x hx d =>
     let z := freshVar (FV (Γ₁' + eraseAll A Γ₂) ∪ FVO Δ₂ ∪ B.freeVars)
     rcases exists_instL hx (.var z) d with ⟨e, he⟩; simp only [MixJ, Multiset.cons_add]
     exact (lj_aL (ihH e d₂ (by rw [he]; simp [height]))).map (.exL z (freshVar_not_mem _))
   | andR a b => exact rp (.andR a b) | orR₁ d => exact rp (.orR₁ d)
   | orR₂ d => exact rp (.orR₂ d) | impR d => exact rp (.impR d)
   | allR x hx d => exact rp (.allR x hx d) | exR t d => exact rp (.exR t d)

/-- Admissibility of the `cut` rule in cut-free `LJ`. -/
theorem cut_admissible {Γ₁ Γ₂ : Multiset (SeqFormula L)} {Δ : Option (SeqFormula L)}
    (A : SeqFormula L) (h₁ : LJDerivable false Γ₁ (some A))
    (h₂ : LJDerivable false (A ::ₘ Γ₂) Δ) : LJDerivable false (Γ₁ + Γ₂) Δ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; lj_aL (lj_mix (A.rank, d₁.height + d₂.height) A d₁ d₂ rfl)

/-- Gentzen's Hauptsatz for `LJ`: cut-elimination. -/
theorem cutElim {Γ : Multiset (SeqFormula L)} {Δ : Option (SeqFormula L)} (d : LJDeriv true Γ Δ) :
    LJDerivable false Γ Δ := by
  induction d; all_goals first
    | exact ⟨.ax _⟩ | exact ⟨.botL⟩ | exact ⟨.topR⟩
    | (rename_i i; first
        | exact i.map .andL | exact i.map .orR₁ | exact i.map .orR₂ | exact i.map .impR
        | exact i.map (.allL _) | exact i.map (.exR _) | exact i.map (.weakL _)
        | exact i.map (.weakR _) | exact i.map (.contrL _))
    | (rename_i x hx _ i; first | exact i.map (.allR x hx) | exact i.map (.exL x hx))
    | (rename_i i₁ i₂; first
        | exact lmap2 .andR i₁ i₂ | exact lmap2 .orL i₁ i₂
        | exact lmap2 .impL i₁ i₂ | exact cut_admissible _ i₁ i₂)

/-- No cut-free `LJ` derivation can prove `∅ ⊢ ∅` or `∅ ⊢ {⊥}`. -/
theorem not_cutFree_none_bot {Γ : Multiset (SeqFormula L)} {Δ : Option (SeqFormula L)}
    (d : LJDeriv false Γ Δ) (hΓ : Γ = 0) (hΔ : Δ = none ∨ Δ = some .bot) : False := by
  induction d with
  | cut _ h _ _ => cases h | weakR _ _ ih => exact ih hΓ (Or.inl rfl) | _ => simp at hΓ hΔ

end LJDeriv

/-- Gentzen's Hauptsatz for `LJ`: cut-elimination, consistency, disjunction, and existence. -/
theorem gentzenLJ_cutElimination_disjunctionWitness (L : FirstOrder.Language.{u, v}) :
    (∀ Γ : Multiset (SeqFormula L), ∀ Δ : Option (SeqFormula L),
      LJDerivable true Γ Δ ↔ LJDerivable false Γ Δ) ∧
    (¬ LJDerivable true (0 : Multiset (SeqFormula L)) none) ∧
    (¬ LJDerivable true (0 : Multiset (SeqFormula L)) (some .bot)) ∧
    (∀ A B : SeqFormula L, LJDerivable true 0 (some (A.or B)) →
      LJDerivable false 0 (some A) ∨ LJDerivable false 0 (some B)) ∧
    (∀ A : SeqFormula L, LJDerivable true 0 (some A.ex) →
      ∃ t : L.Term ℕ, LJDerivable false 0 (some (A.openBVar t))) := by
  refine ⟨fun _ _ => ⟨fun ⟨d⟩ => d.cutElim, fun ⟨d⟩ => ⟨d.weakenCut⟩⟩,
    fun ⟨d⟩ => let ⟨d'⟩ := d.cutElim; d'.not_cutFree_none_bot rfl (Or.inl rfl),
    fun ⟨d⟩ => let ⟨d'⟩ := d.cutElim; d'.not_cutFree_none_bot rfl (Or.inr rfl),
    fun A B ⟨d⟩ => let ⟨d'⟩ := d.cutElim; ?_, fun A ⟨d⟩ => let ⟨d'⟩ := d.cutElim; ?_⟩
  · exact (show ∀ {Γ Δ}, LJT Γ Δ → Γ = 0 → Δ = some (A.or B) →
      LJD 0 (some A) ∨ LJD 0 (some B) from fun e hΓ hΔ => by cases e with
      | orR₁ d₁ => subst hΓ; cases hΔ; exact Or.inl ⟨d₁⟩
      | orR₂ d₂ => subst hΓ; cases hΔ; exact Or.inr ⟨d₂⟩ | cut _ h _ _ => cases h
      | weakR _ d₀ => exact (d₀.not_cutFree_none_bot hΓ (Or.inl rfl)).elim
      | _ => simp at hΓ hΔ) d' rfl rfl
  · exact (show ∀ {Γ Δ}, LJT Γ Δ → Γ = 0 → Δ = some A.ex → ∃ t, LJD 0 (some (A.openBVar t)) from
      fun e hΓ hΔ => by cases e with
      | exR t d₁ => subst hΓ; cases hΔ; exact ⟨t, ⟨d₁⟩⟩ | cut _ h _ _ => cases h
      | weakR _ d₀ => exact (d₀.not_cutFree_none_bot hΓ (Or.inl rfl)).elim
      | _ => simp at hΓ hΔ) d' rfl rfl

end PaperLib.Logic.KripkeJoyalGentzenBuchi
