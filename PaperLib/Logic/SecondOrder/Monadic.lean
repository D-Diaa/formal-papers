module

public import PaperLib.Logic.SecondOrder.Syntax

import Mathlib.Tactic.FinCases

/-!
# Monadic Second-Order Logic and MSO Interpretations

This module develops monadic second-order logic (`RelModelTheory.MSO`) over relational signatures
and instances with constants, proves faithful embeddings between first-order logic, monadic
disjunctive datalog (`RelModelTheory.MDDLQuery`), monadic second-order logic, and full
second-order logic (`RelModelTheory.SO`), and defines first-order-definable MSO interpretations
(`RelModelTheory.MSOInterpretation`) together with formula translation and the preservation
theorem.
-/

@[expose] public section

universe u u₁ u₂ v v₁ v₂ w w₁ w₂ w₃

namespace RelModelTheory

open FirstOrder FirstOrder.Language PaperLib.RelModelTheory

/-! ### 1. Monadic Second-Order Logic Syntax and Semantics -/

namespace MSO

/-- Monadic second-order bounded formulas over relational signature `sig`, constants `C`,
free individual variables `α`, free set variables `β`, `n` bound individual variables, and `m`
bound set variables. -/
inductive BoundedFormula (sig : RelSignature.{u}) (C : Type v) (α : Type w₁) (β : Type w₂) :
    ℕ → ℕ → Type (max u v w₁ w₂)
  /-- Logical falsehood `⊥`. -/
  | falsum {n m : ℕ} : BoundedFormula sig C α β n m
  /-- Equality of terms `t₁ = t₂`. -/
  | equal {n m : ℕ} (t₁ t₂ : C ⊕ (α ⊕ Fin n)) : BoundedFormula sig C α β n m
  /-- Relational predicate atom `P(t₁, ..., tₖ)` over `sig`. -/
  | rel {n m : ℕ} (P : sig.Pred) (ts : Fin (sig.arity P) → C ⊕ (α ⊕ Fin n)) :
      BoundedFormula sig C α β n m
  /-- Domain membership atom `⊤(t)`. -/
  | top {n m : ℕ} (t : C ⊕ (α ⊕ Fin n)) : BoundedFormula sig C α β n m
  /-- Set membership atom `t ∈ X`. -/
  | memSet {n m : ℕ} (X : β ⊕ Fin m) (t : C ⊕ (α ⊕ Fin n)) : BoundedFormula sig C α β n m
  /-- Implication `φ → ψ`. -/
  | imp {n m : ℕ} (φ ψ : BoundedFormula sig C α β n m) : BoundedFormula sig C α β n m
  /-- First-order universal quantification `∀ x, φ(x)` over `I.domain`. -/
  | all {n m : ℕ} (φ : BoundedFormula sig C α β (n + 1) m) : BoundedFormula sig C α β n m
  /-- Monadic second-order universal quantification `∀ X, φ(X)` over `Set I.domain`. -/
  | allSet {n m : ℕ} (φ : BoundedFormula sig C α β n (m + 1)) : BoundedFormula sig C α β n m

/-- Open MSO formulas with free individual variables `α` and free set variables `β`. -/
abbrev Formula (sig : RelSignature.{u}) (C : Type v) (α : Type w₁) (β : Type w₂) :
    Type (max u v w₁ w₂) := BoundedFormula sig C α β 0 0

/-- Closed MSO sentences over `(sig, C)`. -/
abbrev Sentence (sig : RelSignature.{u}) (C : Type v) : Type (max u v) :=
  BoundedFormula sig C Empty Empty 0 0

namespace BoundedFormula
variable {sig : RelSignature.{u}} {C : Type v} {α : Type w₁} {β : Type w₂} {n m : ℕ}

/-- Negation `¬ φ`. -/
def not (φ : BoundedFormula sig C α β n m) : BoundedFormula sig C α β n m := φ.imp .falsum

/-- Definitional unfolding of `MSO.BoundedFormula.not`. -/
theorem not_def (φ : BoundedFormula sig C α β n m) : φ.not = φ.imp .falsum := rfl

/-- Logical truth `⊤`. -/
def topForm : BoundedFormula sig C α β n m := BoundedFormula.falsum.imp .falsum

/-- Definitional unfolding of `MSO.BoundedFormula.topForm`. -/
theorem topForm_def :
    (topForm : BoundedFormula sig C α β n m) = BoundedFormula.falsum.imp .falsum := rfl

/-- Conjunction `φ ∧ ψ`. -/
def and (φ ψ : BoundedFormula sig C α β n m) : BoundedFormula sig C α β n m := (φ.imp ψ.not).not

/-- Definitional unfolding of `MSO.BoundedFormula.and`. -/
theorem and_def (φ ψ : BoundedFormula sig C α β n m) : φ.and ψ = (φ.imp ψ.not).not := rfl

/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : BoundedFormula sig C α β n m) : BoundedFormula sig C α β n m := φ.not.imp ψ

/-- Definitional unfolding of `MSO.BoundedFormula.or`. -/
theorem or_def (φ ψ : BoundedFormula sig C α β n m) : φ.or ψ = φ.not.imp ψ := rfl

/-- First-order existential quantification `∃ x, φ(x)`. -/
def ex (φ : BoundedFormula sig C α β (n + 1) m) : BoundedFormula sig C α β n m := φ.not.all.not

/-- Definitional unfolding of `MSO.BoundedFormula.ex`. -/
theorem ex_def (φ : BoundedFormula sig C α β (n + 1) m) : φ.ex = φ.not.all.not := rfl

/-- Monadic second-order existential quantification `∃ X, φ(X)`. -/
def exSet (φ : BoundedFormula sig C α β n (m + 1)) : BoundedFormula sig C α β n m :=
  φ.not.allSet.not

/-- Definitional unfolding of `MSO.BoundedFormula.exSet`. -/
theorem exSet_def (φ : BoundedFormula sig C α β n (m + 1)) : φ.exSet = φ.not.allSet.not := rfl
end BoundedFormula

/-- Evaluate a set variable in `β ⊕ Fin m` to a subset of `D`. -/
def evalSet {D : Type*} {β : Type w₂} {m : ℕ} (V : β → Set D) (Xs : Fin m → Set D) :
    β ⊕ Fin m → Set D
  | .inl b => V b | .inr j => Xs j

/-- Definitional unfolding of `MSO.evalSet`. -/
theorem evalSet_def {D : Type*} {β : Type w₂} {m : ℕ} (V : β → Set D) (Xs : Fin m → Set D)
    (X : β ⊕ Fin m) : evalSet V Xs X = match X with | .inl b => V b | .inr j => Xs j := by
  cases X <;> rfl

/-- Evaluation of `MSO.evalSet` on free set variables. -/
@[simp] theorem evalSet_inl {D : Type*} {β : Type w₂} {m : ℕ} (V : β → Set D)
    (Xs : Fin m → Set D) (b : β) : evalSet V Xs (.inl b) = V b := rfl

/-- Evaluation of `MSO.evalSet` on bound set variables. -/
@[simp] theorem evalSet_inr {D : Type*} {β : Type w₂} {m : ℕ} (V : β → Set D)
    (Xs : Fin m → Set D) (j : Fin m) : evalSet V Xs (.inr j) = Xs j := rfl

namespace BoundedFormula
variable {sig : RelSignature.{u}} {C : Type v} {α : Type w₁} {β : Type w₂} {N : Type w}

/-- Semantics of an MSO bounded formula on a relational instance `I`. -/
def Realize : ∀ {n m : ℕ}, BoundedFormula sig C α β n m → (I : RelInstance sig C N) →
    (α → I.domain) → (Fin n → I.domain) → (β → Set I.domain) → (Fin m → Set I.domain) → Prop
  | _, _, .falsum, _, _, _, _, _ => False
  | _, _, .equal t₁ t₂, I, v, xs, _, _ =>
    SO.evalTermCarrier I v xs t₁ = SO.evalTermCarrier I v xs t₂
  | _, _, .rel P ts, I, v, xs, _, _ => ⟨P, fun i ↦ SO.evalTermSum I v xs (ts i)⟩ ∈ I.facts
  | _, _, .top t, I, v, xs, _, _ => SO.evalTermSum I v xs t ∈ I.domain
  | _, _, .memSet X t, I, v, xs, V, Xs =>
    ∃ d : I.domain, d.1 = SO.evalTermSum I v xs t ∧ d ∈ evalSet V Xs X
  | _, _, .imp φ ψ, I, v, xs, V, Xs => φ.Realize I v xs V Xs → ψ.Realize I v xs V Xs
  | _, _, .all φ, I, v, xs, V, Xs => ∀ x : I.domain, φ.Realize I v (Fin.snoc xs x) V Xs
  | _, _, .allSet φ, I, v, xs, V, Xs => ∀ S : Set I.domain, φ.Realize I v xs V (Fin.snoc Xs S)

section RealizeLemmas
variable {n m : ℕ} (I : RelInstance sig C N) (v : α → I.domain) (xs : Fin n → I.domain)
  (V : β → Set I.domain) (Xs : Fin m → Set I.domain)

/-- Characterization of `MSO.BoundedFormula.Realize` on `falsum`. -/
@[simp] theorem realize_falsum :
    (BoundedFormula.falsum : BoundedFormula sig C α β n m).Realize I v xs V Xs ↔ False := Iff.rfl

/-- Characterization of `MSO.BoundedFormula.Realize` on `equal`. -/
@[simp] theorem realize_equal (t₁ t₂ : C ⊕ (α ⊕ Fin n)) :
    (BoundedFormula.equal t₁ t₂ : BoundedFormula sig C α β n m).Realize I v xs V Xs ↔
      SO.evalTermCarrier I v xs t₁ = SO.evalTermCarrier I v xs t₂ := Iff.rfl

/-- Characterization of `MSO.BoundedFormula.Realize` on `rel`. -/
@[simp] theorem realize_rel (P : sig.Pred) (ts : Fin (sig.arity P) → C ⊕ (α ⊕ Fin n)) :
    (BoundedFormula.rel P ts : BoundedFormula sig C α β n m).Realize I v xs V Xs ↔
      ⟨P, fun i ↦ SO.evalTermSum I v xs (ts i)⟩ ∈ I.facts := Iff.rfl

/-- Characterization of `MSO.BoundedFormula.Realize` on `top`. -/
@[simp] theorem realize_top (t : C ⊕ (α ⊕ Fin n)) :
    (BoundedFormula.top t : BoundedFormula sig C α β n m).Realize I v xs V Xs ↔
      SO.evalTermSum I v xs t ∈ I.domain := Iff.rfl

/-- Characterization of `MSO.BoundedFormula.Realize` on `memSet`. -/
@[simp] theorem realize_memSet (X : β ⊕ Fin m) (t : C ⊕ (α ⊕ Fin n)) :
    (BoundedFormula.memSet X t : BoundedFormula sig C α β n m).Realize I v xs V Xs ↔
      ∃ d : I.domain, d.1 = SO.evalTermSum I v xs t ∧ d ∈ evalSet V Xs X := Iff.rfl

/-- Characterization of `MSO.BoundedFormula.Realize` on `imp`. -/
@[simp] theorem realize_imp (φ ψ : BoundedFormula sig C α β n m) :
    (φ.imp ψ).Realize I v xs V Xs ↔ (φ.Realize I v xs V Xs → ψ.Realize I v xs V Xs) := Iff.rfl

/-- Characterization of `MSO.BoundedFormula.Realize` on `all`. -/
@[simp] theorem realize_all (φ : BoundedFormula sig C α β (n + 1) m) :
    φ.all.Realize I v xs V Xs ↔ ∀ x : I.domain, φ.Realize I v (Fin.snoc xs x) V Xs := Iff.rfl

/-- Characterization of `MSO.BoundedFormula.Realize` on `allSet`. -/
@[simp] theorem realize_allSet (φ : BoundedFormula sig C α β n (m + 1)) :
    φ.allSet.Realize I v xs V Xs ↔
      ∀ S : Set I.domain, φ.Realize I v xs V (Fin.snoc Xs S) := Iff.rfl

/-- Characterization of `MSO.BoundedFormula.Realize` on `not`. -/
@[simp] theorem realize_not (φ : BoundedFormula sig C α β n m) :
    φ.not.Realize I v xs V Xs ↔ ¬ φ.Realize I v xs V Xs := Iff.rfl

/-- Characterization of `MSO.BoundedFormula.Realize` on `topForm`. -/
@[simp] theorem realize_topForm : (topForm : BoundedFormula sig C α β n m).Realize I v xs V Xs ↔
    True := by rw [topForm_def, realize_imp, realize_falsum]; simp

/-- Characterization of `MSO.BoundedFormula.Realize` on `and`. -/
@[simp] theorem realize_and (φ ψ : BoundedFormula sig C α β n m) : (φ.and ψ).Realize I v xs V Xs ↔
    φ.Realize I v xs V Xs ∧ ψ.Realize I v xs V Xs := by
  rw [and_def, realize_not, realize_imp, realize_not]; tauto

/-- Characterization of `MSO.BoundedFormula.Realize` on `or`. -/
@[simp] theorem realize_or (φ ψ : BoundedFormula sig C α β n m) : (φ.or ψ).Realize I v xs V Xs ↔
    φ.Realize I v xs V Xs ∨ ψ.Realize I v xs V Xs := by
  rw [or_def, realize_imp, realize_not]; tauto

/-- Characterization of `MSO.BoundedFormula.Realize` on `ex`. -/
@[simp] theorem realize_ex (φ : BoundedFormula sig C α β (n + 1) m) : φ.ex.Realize I v xs V Xs ↔
    ∃ x : I.domain, φ.Realize I v (Fin.snoc xs x) V Xs := by
  rw [ex_def, realize_not, realize_all]; exact not_forall_not

/-- Characterization of `MSO.BoundedFormula.Realize` on `exSet`. -/
@[simp] theorem realize_exSet (φ : BoundedFormula sig C α β n (m + 1)) :
    φ.exSet.Realize I v xs V Xs ↔ ∃ S : Set I.domain, φ.Realize I v xs V (Fin.snoc Xs S) := by
  rw [exSet_def, realize_not, realize_allSet]; exact not_forall_not
end RealizeLemmas

/-- Simplification of `memSet` realization on a free individual variable. -/
theorem realize_memSet_inr_inl {n m : ℕ} (I : RelInstance sig C N) (v : α → I.domain)
    (xs : Fin n → I.domain) (V : β → Set I.domain) (Xs : Fin m → Set I.domain)
    (X : β ⊕ Fin m) (a : α) :
    (BoundedFormula.memSet X (.inr (.inl a)) :
      BoundedFormula sig C α β n m).Realize I v xs V Xs ↔ v a ∈ evalSet V Xs X := by
  simp only [realize_memSet, SO.evalTermSum_inr_inl]
  exact ⟨fun ⟨d, hd, hm⟩ ↦ (Subtype.ext hd : d = v a) ▸ hm, fun h ↦ ⟨v a, rfl, h⟩⟩

/-- Simplification of `memSet` realization on a bound individual variable. -/
theorem realize_memSet_inr_inr {n m : ℕ} (I : RelInstance sig C N) (v : α → I.domain)
    (xs : Fin n → I.domain) (V : β → Set I.domain) (Xs : Fin m → Set I.domain)
    (X : β ⊕ Fin m) (i : Fin n) :
    (BoundedFormula.memSet X (.inr (.inr i)) :
      BoundedFormula sig C α β n m).Realize I v xs V Xs ↔ xs i ∈ evalSet V Xs X := by
  simp only [realize_memSet, SO.evalTermSum_inr_inr]
  exact ⟨fun ⟨d, hd, hm⟩ ↦ (Subtype.ext hd : d = xs i) ▸ hm, fun h ↦ ⟨xs i, rfl, h⟩⟩
end BoundedFormula

namespace Sentence
/-- Satisfaction of an MSO sentence `Φ` on a relational instance `I`. -/
def Models {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (Φ : Sentence sig C) (I : RelInstance sig C N) : Prop :=
  Φ.Realize I Empty.elim Fin.elim0 (fun b ↦ Empty.elim b) Fin.elim0

/-- Definitional unfolding of `MSO.Sentence.Models`. -/
theorem models_def {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (Φ : Sentence sig C) (I : RelInstance sig C N) :
    Φ.Models I = Φ.Realize I Empty.elim Fin.elim0 (fun b ↦ Empty.elim b) Fin.elim0 := rfl

/-- Characterization of `MSO.Sentence.Models`. -/
@[simp, grind =] theorem models_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (Φ : Sentence sig C) (I : RelInstance sig C N) :
    Φ.Models I ↔ Φ.Realize I Empty.elim Fin.elim0 (fun b ↦ Empty.elim b) Fin.elim0 := Iff.rfl
end Sentence

section IsoInvariance
variable {sig : RelSignature.{u}} {C : Type v} {N₁ : Type w₁} {N₂ : Type w₂}
  {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}

private theorem relAtom_eq_of_args {sig : RelSignature.{u}} {A : Type*} {P : sig.Pred}
    {ts₁ ts₂ : Fin (sig.arity P) → A} (h : ∀ i, ts₁ i = ts₂ i) :
    (⟨P, ts₁⟩ : RelAtom sig A) = ⟨P, ts₂⟩ :=
  RelAtom.ext_iff.mpr ⟨rfl, heq_of_eq (funext h)⟩

private theorem rel_atom_of_hom {sig : RelSignature.{u}} {C : Type v} {N₁ N₂ : Type*}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (h : I.Hom J) {P : sig.Pred}
    {xs : Fin (sig.arity P) → C ⊕ N₁} {ys : Fin (sig.arity P) → C ⊕ N₂}
    (hm : ⟨P, xs⟩ ∈ I.facts) (hxy : ∀ i, (h ⟨xs i, I.mem_domain_of_mem_facts hm i⟩).1 = ys i) :
    ⟨P, ys⟩ ∈ J.facts :=
  (relAtom_eq_of_args hxy) ▸ h.map_fact hm

private theorem comp_snoc {α β : Type*} {n : ℕ} (g : α → β) (xs : Fin n → α) (x : α) :
    g ∘ Fin.snoc xs x = Fin.snoc (g ∘ xs) (g x) :=
  funext fun i ↦ by induction i using Fin.lastCases <;> simp

private theorem evalTermSum_iso (e : I.Iso J) {α : Type*} {n : ℕ} (v : α → I.domain)
    (xs : Fin n → I.domain) (t : C ⊕ (α ⊕ Fin n)) (ht : SO.evalTermSum I v xs t ∈ I.domain) :
    SO.evalTermSum J (e.toEquiv ∘ v) (e.toEquiv ∘ xs) t =
      (e.toEquiv ⟨SO.evalTermSum I v xs t, ht⟩).1 := by
  rcases t with c | (a | i) <;> [exact (e.map_const c ht).symm; rfl; rfl]

private theorem evalTermSum_iso_symm (e : I.Iso J) {α : Type*} {n : ℕ} (v : α → I.domain)
    (xs : Fin n → I.domain) (t : C ⊕ (α ⊕ Fin n))
    (ht : SO.evalTermSum J (e.toEquiv ∘ v) (e.toEquiv ∘ xs) t ∈ J.domain) :
    SO.evalTermSum I v xs t =
      (e.toEquiv.symm ⟨SO.evalTermSum J (e.toEquiv ∘ v) (e.toEquiv ∘ xs) t, ht⟩).1 := by
  rcases t with c | (a | i) <;> [exact (e.symm.map_const c ht).symm;
    exact (congrArg Subtype.val (e.toEquiv.symm_apply_apply (v a))).symm;
    exact (congrArg Subtype.val (e.toEquiv.symm_apply_apply (xs i))).symm]

private theorem iso_const_eq_val_iff (e : I.Iso J) (c : C) (x : I.domain) :
    Sum.inl c = x.1 ↔ Sum.inl c = (e.toEquiv x).1 :=
  ⟨fun h ↦ (e.map_const c (h ▸ x.2)).symm.trans
      (congrArg (fun d ↦ (e.toEquiv d).1) (Subtype.ext h)),
   fun h ↦ (e.symm.map_const c (h ▸ (e.toEquiv x).2)).symm.trans
      ((congrArg (fun d ↦ (e.toEquiv.symm d).1) (Subtype.ext h)).trans
        (congrArg Subtype.val (e.toEquiv.symm_apply_apply x)))⟩

private theorem iso_equal_iff (e : I.Iso J) {α : Type*} {n : ℕ} (v : α → I.domain)
    (xs : Fin n → I.domain) (t₁ t₂ : C ⊕ (α ⊕ Fin n)) :
    SO.evalTermSum I v xs t₁ = SO.evalTermSum I v xs t₂ ↔
      SO.evalTermSum J (e.toEquiv ∘ v) (e.toEquiv ∘ xs) t₁ =
        SO.evalTermSum J (e.toEquiv ∘ v) (e.toEquiv ∘ xs) t₂ := by
  have hv (x y : I.domain) : x.1 = y.1 ↔ (e.toEquiv x).1 = (e.toEquiv y).1 :=
    ⟨fun h ↦ congrArg (fun d ↦ (e.toEquiv d).1) (Subtype.ext h),
      fun h ↦ congrArg Subtype.val (e.toEquiv.injective (Subtype.ext h))⟩
  rcases t₁ with c₁ | (a₁ | i₁) <;> rcases t₂ with c₂ | (a₂ | i₂) <;>
    simp only [SO.evalTermSum_inl, SO.evalTermSum_inr_inl, SO.evalTermSum_inr_inr,
      Function.comp_apply, Sum.inl.injEq] <;>
    first | exact iso_const_eq_val_iff e _ _ | exact hv _ _ |
      exact eq_comm.trans ((iso_const_eq_val_iff e _ _).trans eq_comm)

/-- Realization of MSO formulas is invariant under relational instance isomorphisms. -/
theorem BoundedFormula.iso_realize_iff {α β : Type*} (e : I.Iso J) :
    ∀ {n m : ℕ} (φ : BoundedFormula sig C α β n m) (v : α → I.domain) (xs : Fin n → I.domain)
      (V : β → Set I.domain) (Xs : Fin m → Set I.domain),
      φ.Realize I v xs V Xs ↔
        φ.Realize J (e.toEquiv ∘ v) (e.toEquiv ∘ xs)
          (fun b ↦ e.toEquiv '' V b) (fun j ↦ e.toEquiv '' Xs j)
  | _, _, .falsum, _, _, _, _ => Iff.rfl
  | _, _, .equal t₁ t₂, v, xs, _, _ => by
    simp only [realize_equal, SO.evalTermCarrier_eq_iff]; exact iso_equal_iff e v xs t₁ t₂
  | _, _, .rel P ts, v, xs, _, _ => by
    simp only [realize_rel]
    exact ⟨fun hm ↦ rel_atom_of_hom e.toHom hm fun i ↦ (evalTermSum_iso e v xs (ts i) _).symm,
      fun hm ↦ rel_atom_of_hom e.invHom hm fun i ↦ by
        rw [RelInstance.Iso.invHom_apply]; exact (evalTermSum_iso_symm e v xs (ts i) _).symm⟩
  | _, _, .top t, v, xs, _, _ => by
    simp only [realize_top]; rcases t with c | (a | i) <;> [exact e.mem_domain_inl_iff c;
      exact iff_of_true (v a).2 (e.toEquiv (v a)).2;
      exact iff_of_true (xs i).2 (e.toEquiv (xs i)).2]
  | _, _, .memSet X t, v, xs, V, Xs => by
    simp only [realize_memSet]
    have hset (d : I.domain) : d ∈ evalSet V Xs X ↔
        e.toEquiv d ∈ evalSet (fun b ↦ e.toEquiv '' V b) (fun j ↦ e.toEquiv '' Xs j) X := by
      cases X <;> simp
    refine ⟨fun ⟨d, hd, hm⟩ ↦ ⟨e.toEquiv d, ((evalTermSum_iso e v xs t (hd ▸ d.2)).trans
      (congrArg (fun x : I.domain ↦ (e.toEquiv x).1) (Subtype.ext hd.symm))).symm,
      (hset d).mp hm⟩, fun ⟨dJ, hdJ, hm⟩ ↦ ⟨e.toEquiv.symm dJ, ((evalTermSum_iso_symm e v xs t
      (hdJ ▸ dJ.2)).trans (congrArg (fun x : J.domain ↦ (e.toEquiv.symm x).1)
      (Subtype.ext (a1 := ⟨_, hdJ ▸ dJ.2⟩) (a2 := dJ) hdJ.symm))).symm,
      (hset _).mpr (by simpa using hm)⟩⟩
  | _, _, .imp φ ψ, v, xs, V, Xs =>
    imp_congr (iso_realize_iff e φ v xs V Xs) (iso_realize_iff e ψ v xs V Xs)
  | _, _, .all φ, v, xs, V, Xs => by
    simp only [realize_all]; refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have h1 := (iso_realize_iff e φ v (Fin.snoc xs (e.toEquiv.symm y)) V Xs).mp
        (h (e.toEquiv.symm y))
      rwa [comp_snoc e.toEquiv, e.toEquiv.apply_symm_apply] at h1
    · have h1 := h (e.toEquiv x); rw [← comp_snoc e.toEquiv] at h1
      exact (iso_realize_iff e φ v (Fin.snoc xs x) V Xs).mpr h1
  | _, _, .allSet φ, v, xs, V, Xs => by
    simp only [realize_allSet]
    have hfn (S : Set I.domain) :
        (fun j ↦ e.toEquiv '' Fin.snoc (α := fun _ ↦ Set I.domain) Xs S j) =
        Fin.snoc (fun j ↦ e.toEquiv '' Xs j) (e.toEquiv '' S) :=
      comp_snoc (Set.image e.toEquiv) Xs S
    refine ⟨fun h SJ ↦ ?_, fun h SI ↦ (iso_realize_iff e φ v xs V (Fin.snoc Xs SI)).mpr
      (by simpa [hfn] using h (e.toEquiv '' SI))⟩
    simpa [hfn, Set.image_image] using (iso_realize_iff e φ v xs V
      (Fin.snoc (α := fun _ ↦ Set I.domain) Xs (e.toEquiv.symm '' SJ))).mp
      (h (e.toEquiv.symm '' SJ))

private theorem iso_realize_closed_iff (e : I.Iso J) {k : ℕ}
    (φ : BoundedFormula sig C Empty Empty k 0) (xs : Fin k → I.domain) :
    φ.Realize I Empty.elim xs (fun b ↦ Empty.elim b) Fin.elim0 ↔
      φ.Realize J Empty.elim (e.toEquiv ∘ xs) (fun b ↦ Empty.elim b) Fin.elim0 := by
  have hev := BoundedFormula.iso_realize_iff e φ Empty.elim xs (fun b ↦ Empty.elim b) Fin.elim0
  rwa [(funext fun x ↦ x.elim : (e.toEquiv ∘ Empty.elim : Empty → J.domain) = Empty.elim),
    (funext fun x ↦ x.elim :
      (fun b : Empty ↦ e.toEquiv '' Empty.elim b) = (fun b ↦ Empty.elim b)),
    (funext fun i ↦ i.elim0 : (fun j : Fin 0 ↦ e.toEquiv '' Fin.elim0 j) = Fin.elim0)] at hev

/-- MSO sentence satisfaction is invariant under relational instance isomorphisms. -/
theorem Sentence.Iso.models_iff (e : I.Iso J) (Φ : Sentence sig C) : Φ.Models I ↔ Φ.Models J := by
  simpa [Sentence.models_iff,
    (funext fun i ↦ i.elim0 : (e.toEquiv ∘ Fin.elim0 : Fin 0 → J.domain) = Fin.elim0)] using
    iso_realize_closed_iff e Φ Fin.elim0

/-- MSO sentence satisfaction is invariant under `RelInstance.Isomorphic`. -/
theorem Sentence.Isomorphic.models_iff (h : I.Isomorphic J) (Φ : Sentence sig C) :
    Φ.Models I ↔ Φ.Models J :=
  let ⟨e⟩ := h; Sentence.Iso.models_iff e Φ
end IsoInvariance

/-! ### 2. Faithful Embeddings (`MSO → SO`, `FO → MSO`, `MDDL → MSO`) -/

/-- Embed an MSO bounded formula into `SO.BoundedFormula` along an arity-preserving predicate
map `f` and a unary-predicate assignment `ρ` for set variables. -/
def BoundedFormula.toSOWithMap {sig₁ sig₂ : RelSignature.{u}} {C : Type v} {α : Type w₁}
    {β : Type w₂} (f : sig₁.Pred → sig₂.Pred) (hf : ∀ P, sig₂.arity (f P) = sig₁.arity P) :
    ∀ {n m : ℕ}, BoundedFormula sig₁ C α β n m →
      (ρ : β ⊕ Fin m → sig₂.Pred) → (∀ X, sig₂.arity (ρ X) = 1) →
      SO.BoundedFormula C α sig₂ n
  | _, _, .falsum, _, _ => .falsum
  | _, _, .equal t₁ t₂, _, _ => .equal t₁ t₂
  | _, _, .rel P ts, _, _ => .rel (f P) (fun i ↦ ts (Fin.cast (hf P) i))
  | _, _, .top t, _, _ => .top t
  | _, _, .memSet X t, ρ, _ => .rel (ρ X) (fun _ ↦ t)
  | _, _, .imp φ ψ, ρ, hρ => (φ.toSOWithMap f hf ρ hρ).imp (ψ.toSOWithMap f hf ρ hρ)
  | _, _, .all φ, ρ, hρ => (φ.toSOWithMap f hf ρ hρ).all
  | _, _, .allSet φ, ρ, hρ =>
    .allRel 1 (φ.toSOWithMap (fun P ↦ Sum.inl (f P)) hf
      (Sum.elim (fun b ↦ Sum.inl (ρ (.inl b)))
        (Fin.snoc (fun j ↦ Sum.inl (ρ (.inr j))) (Sum.inr PUnit.unit)))
      (fun X ↦ match X with
        | .inl b => hρ (.inl b)
        | .inr j => by induction j using Fin.lastCases <;> simp [hρ]))

/-- Embed an MSO formula (with no free or bound set variables) into `SO.BoundedFormula`. -/
def BoundedFormula.toSO {sig : RelSignature.{u}} {C : Type v} {α : Type w₁} {n : ℕ}
    (φ : BoundedFormula sig C α Empty n 0) : SO.BoundedFormula C α sig n :=
  φ.toSOWithMap id (fun _ ↦ rfl) (Sum.elim Empty.elim Fin.elim0)
    (fun X ↦ match X with | .inl b => Empty.elim b | .inr j => Fin.elim0 j)

/-- Embed an MSO sentence into `SO.Sentence`. -/
def Sentence.toSO {sig : RelSignature.{u}} {C : Type v} (Φ : Sentence sig C) :
    SO.Sentence sig C :=
  BoundedFormula.toSO Φ

/-- Definitional unfolding of `MSO.Sentence.toSO`. -/
theorem Sentence.toSO_def {sig : RelSignature.{u}} {C : Type v} (Φ : Sentence sig C) :
    Φ.toSO = BoundedFormula.toSO Φ := rfl

private theorem evalTermSum_val_eq {sig₁ sig₂ : RelSignature.{u}} {C : Type v} {α : Type w₁}
    {N : Type w} {I₁ : RelInstance sig₁ C N} {I₂ : RelInstance sig₂ C N}
    {v₁ : α → I₁.domain} {v₂ : α → I₂.domain} (hv : ∀ a, (v₁ a).1 = (v₂ a).1)
    {n : ℕ} {xs₁ : Fin n → I₁.domain} {xs₂ : Fin n → I₂.domain}
    (hxs : ∀ i, (xs₁ i).1 = (xs₂ i).1) (s : C ⊕ (α ⊕ Fin n)) :
    SO.evalTermSum I₂ v₂ xs₂ s = SO.evalTermSum I₁ v₁ xs₁ s := by
  rcases s with c | (a | i) <;> [rfl; exact (hv a).symm; exact (hxs i).symm]

private theorem realize_toSOWithMap_allSet_hset {sig₂ : RelSignature.{u}} {C : Type v}
    {β : Type w₂} {N : Type w} {m : ℕ} {D₁ : Set (C ⊕ N)} {I₂ : RelInstance sig₂ C N}
    (hdom : D₁ = I₂.domain) (V : β → Set D₁) (Xs : Fin m → Set D₁) (ρ : β ⊕ Fin m → sig₂.Pred)
    (hset : ∀ X (t : C ⊕ N),
      (⟨ρ X, fun _ ↦ t⟩ : RelAtom sig₂ (C ⊕ N)) ∈ I₂.facts ↔
        ∃ d : D₁, d.1 = t ∧ d ∈ evalSet V Xs X)
    (R : Set (Fin 1 → I₂.domain)) (S : Set D₁)
    (hRS : ∀ d : D₁, ![⟨d.1, hdom ▸ d.2⟩] ∈ R ↔ d ∈ S) :
    ∀ X (t : C ⊕ N),
      (⟨Sum.elim (fun b ↦ Sum.inl (ρ (.inl b)))
          (Fin.snoc (fun j ↦ Sum.inl (ρ (.inr j))) (Sum.inr PUnit.unit)) X,
        fun _ ↦ t⟩ : RelAtom (sig₂.adjoin 1) (C ⊕ N)) ∈ (I₂.adjoinRel R).facts ↔
        ∃ d : D₁, d.1 = t ∧ d ∈ evalSet V (Fin.snoc Xs S) X := by
  intro X t; rcases X with b | j
  · rw [Sum.elim_inl, RelInstance.mem_adjoinRel_facts_inl_iff]; simpa using hset (.inl b) t
  · induction j using Fin.lastCases with
    | last =>
      rw [Sum.elim_inr, Fin.snoc_last, RelInstance.mem_adjoinRel_facts_inr_iff]
      simp only [evalSet_inr, Fin.snoc_last]
      refine ⟨fun ⟨t', ht', hts⟩ ↦ ?_, fun ⟨d, hd, hS⟩ ↦ ?_⟩
      · have ht0 : (t' 0).1 ∈ D₁ := hdom ▸ (t' 0).2
        have hteq : t' = ![⟨(t' 0).1, hdom ▸ ht0⟩] := funext fun i ↦ by fin_cases i; rfl
        exact ⟨⟨(t' 0).1, ht0⟩, (congrFun hts 0).symm, (hRS ⟨(t' 0).1, ht0⟩).mp (hteq ▸ ht')⟩
      · exact ⟨![⟨d.1, hdom ▸ d.2⟩], (hRS d).mpr hS, funext fun i ↦ by fin_cases i; exact hd.symm⟩
    | cast j =>
      rw [Sum.elim_inr, Fin.snoc_castSucc, RelInstance.mem_adjoinRel_facts_inl_iff]
      simpa [evalSet_inr, Fin.snoc_castSucc] using hset (.inr j) t

/-- Realization of `φ.toSOWithMap` on `I₂` agrees with MSO realization of `φ` on `I₁` when
`I₁` and `I₂` share the same domain and agree on transported predicates and set predicates. -/
theorem BoundedFormula.realize_toSOWithMap_iff {sig₁ sig₂ : RelSignature.{u}} {C : Type v}
    {α : Type w₁} {β : Type w₂} {N : Type w}
    (f : sig₁.Pred → sig₂.Pred) (hf : ∀ P, sig₂.arity (f P) = sig₁.arity P) :
    ∀ {n m : ℕ} (φ : BoundedFormula sig₁ C α β n m)
      (I₁ : RelInstance sig₁ C N) (I₂ : RelInstance sig₂ C N) (_ : I₁.domain = I₂.domain)
      (_ : ∀ P (ts : Fin (sig₁.arity P) → C ⊕ N),
        (⟨f P, fun i ↦ ts (Fin.cast (hf P) i)⟩ : RelAtom sig₂ (C ⊕ N)) ∈ I₂.facts ↔
          ⟨P, ts⟩ ∈ I₁.facts)
      (v₁ : α → I₁.domain) (v₂ : α → I₂.domain) (_ : ∀ a, (v₁ a).1 = (v₂ a).1)
      (xs₁ : Fin n → I₁.domain) (xs₂ : Fin n → I₂.domain) (_ : ∀ i, (xs₁ i).1 = (xs₂ i).1)
      (V : β → Set I₁.domain) (Xs : Fin m → Set I₁.domain)
      (ρ : β ⊕ Fin m → sig₂.Pred) (hρ : ∀ X, sig₂.arity (ρ X) = 1)
      (_ : ∀ X (t : C ⊕ N),
        (⟨ρ X, fun _ ↦ t⟩ : RelAtom sig₂ (C ⊕ N)) ∈ I₂.facts ↔
          ∃ d : I₁.domain, d.1 = t ∧ d ∈ evalSet V Xs X),
      (φ.toSOWithMap f hf ρ hρ).Realize I₂ v₂ xs₂ ↔ φ.Realize I₁ v₁ xs₁ V Xs
  | _, _, .falsum, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [toSOWithMap]
  | _, _, .equal _ _, _, _, _, _, _, _, hv, _, _, hxs, _, _, _, _, _ => by
    simp only [toSOWithMap, SO.BoundedFormula.realize_equal, realize_equal,
      SO.evalTermCarrier_eq_iff, evalTermSum_val_eq hv hxs]
  | _, _, .rel P ts, I₁, _, _, hfact, v₁, _, hv, xs₁, _, hxs, _, _, _, _, _ => by
    simp only [toSOWithMap, SO.BoundedFormula.realize_rel, realize_rel, evalTermSum_val_eq hv hxs]
    exact hfact P (fun i ↦ SO.evalTermSum I₁ v₁ xs₁ (ts i))
  | _, _, .top _, _, _, hdom, _, _, _, hv, _, _, hxs, _, _, _, _, _ => by
    simp only [toSOWithMap, SO.BoundedFormula.realize_top, realize_top,
      evalTermSum_val_eq hv hxs, hdom]
  | _, _, .memSet X t, I₁, _, _, _, v₁, _, hv, xs₁, _, hxs, _, _, _, _, hset => by
    simp only [toSOWithMap, SO.BoundedFormula.realize_rel, realize_memSet,
      evalTermSum_val_eq hv hxs]; exact hset X (SO.evalTermSum I₁ v₁ xs₁ t)
  | _, _, .imp φ ψ, I₁, I₂, hdom, hfact, v₁, v₂, hv, xs₁, xs₂, hxs, V, Xs, ρ, hρ, hset =>
    imp_congr
      (realize_toSOWithMap_iff f hf φ I₁ I₂ hdom hfact v₁ v₂ hv xs₁ xs₂ hxs V Xs ρ hρ hset)
      (realize_toSOWithMap_iff f hf ψ I₁ I₂ hdom hfact v₁ v₂ hv xs₁ xs₂ hxs V Xs ρ hρ hset)
  | _, _, .all φ, I₁, I₂, hdom, hfact, v₁, v₂, hv, xs₁, xs₂, hxs, V, Xs, ρ, hρ, hset => by
    simp only [toSOWithMap, SO.BoundedFormula.realize_all, realize_all]
    have hs (x₁ : I₁.domain) (x₂ : I₂.domain) (hx : x₁.1 = x₂.1) : ∀ i,
        (Fin.snoc (α := fun _ ↦ I₁.domain) xs₁ x₁ i).1 =
          (Fin.snoc (α := fun _ ↦ I₂.domain) xs₂ x₂ i).1 := fun i ↦ by
      induction i using Fin.lastCases <;> simp [hxs, hx]
    exact ⟨fun h x₁ ↦ (realize_toSOWithMap_iff f hf φ I₁ I₂ hdom hfact v₁ v₂ hv _ _
        (hs x₁ ⟨x₁.1, hdom ▸ x₁.2⟩ rfl) V Xs ρ hρ hset).mp (h ⟨x₁.1, hdom ▸ x₁.2⟩),
      fun h x₂ ↦ (realize_toSOWithMap_iff f hf φ I₁ I₂ hdom hfact v₁ v₂ hv _ _
        (hs ⟨x₂.1, hdom.symm ▸ x₂.2⟩ x₂ rfl) V Xs ρ hρ hset).mpr (h ⟨x₂.1, hdom.symm ▸ x₂.2⟩)⟩
  | _, _, .allSet φ, I₁, I₂, hdom, hfact, v₁, v₂, hv, xs₁, xs₂, hxs, V, Xs, ρ, hρ, hset => by
    simp only [toSOWithMap, SO.BoundedFormula.realize_allRel, realize_allSet]
    have hfact' (R : Set (Fin 1 → I₂.domain)) (P : sig₁.Pred) (ts : Fin (sig₁.arity P) → C ⊕ N) :
        (⟨Sum.inl (f P), fun i ↦ ts (Fin.cast (hf P) i)⟩ :
          RelAtom (sig₂.adjoin 1) (C ⊕ N)) ∈ (I₂.adjoinRel R).facts ↔ ⟨P, ts⟩ ∈ I₁.facts := by
      rw [RelInstance.mem_adjoinRel_facts_inl_iff]; exact hfact P ts
    have hρ' (X) : (sig₂.adjoin 1).arity (Sum.elim (fun b ↦ Sum.inl (ρ (.inl b)))
        (Fin.snoc (fun j ↦ Sum.inl (ρ (.inr j))) (Sum.inr PUnit.unit)) X) = 1 := match X with
      | .inl b => hρ (.inl b)
      | .inr j => by induction j using Fin.lastCases <;> simp [hρ]
    have hih (R : Set (Fin 1 → I₂.domain)) (S : Set I₁.domain)
        (hRS : ∀ d : I₁.domain, ![⟨d.1, hdom ▸ d.2⟩] ∈ R ↔ d ∈ S) :=
      realize_toSOWithMap_iff (fun P ↦ Sum.inl (f P)) hf φ I₁ (I₂.adjoinRel R) hdom
        (hfact' R) v₁ v₂ hv xs₁ xs₂ hxs V (Fin.snoc Xs S) _ hρ'
        (realize_toSOWithMap_allSet_hset hdom V Xs ρ hset R S hRS)
    exact ⟨fun h S ↦ (hih {t | (⟨(t 0).1, hdom.symm ▸ (t 0).2⟩ : I₁.domain) ∈ S} S
        (fun _ ↦ Iff.rfl)).mp (h _),
      fun h R ↦ (hih R {d | ![⟨d.1, hdom ▸ d.2⟩] ∈ R} (fun _ ↦ Iff.rfl)).mpr (h _)⟩

/-- Realization of `φ.toSO` agrees with MSO realization of `φ`. -/
theorem BoundedFormula.realize_toSO_iff {sig : RelSignature.{u}} {C : Type v} {α : Type w₁}
    {N : Type w} (I : RelInstance sig C N) {n : ℕ} (φ : BoundedFormula sig C α Empty n 0)
    (v : α → I.domain) (xs : Fin n → I.domain) :
    φ.toSO.Realize I v xs ↔ φ.Realize I v xs (fun b ↦ Empty.elim b) Fin.elim0 :=
  BoundedFormula.realize_toSOWithMap_iff id (fun _ ↦ rfl) φ I I rfl (fun _ _ ↦ Iff.rfl)
    v v (fun _ ↦ rfl) xs xs (fun _ ↦ rfl) (fun b ↦ Empty.elim b) Fin.elim0 _ _
    (fun X ↦ match X with | .inl b => Empty.elim b | .inr j => Fin.elim0 j)

/-- MSO embeds faithfully into second-order logic at the sentence level. -/
theorem Sentence.models_toSO_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (Φ : Sentence sig C) (I : RelInstance sig C N) : Φ.toSO.Models I ↔ Φ.Models I := by
  rw [SO.Sentence.models_iff, Sentence.models_iff, Sentence.toSO_def]
  exact BoundedFormula.realize_toSO_iff I Φ Empty.elim Fin.elim0

end MSO

end RelModelTheory

namespace FirstOrder.Language

open PaperLib.RelModelTheory RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

/-- Embed a bounded first-order formula over `relLanguageWithConst sig C` into MSO. -/
def BoundedFormula.toMSO {sig : RelSignature.{u}} {C : Type v} {α : Type w₁} :
    ∀ {n : ℕ}, (relLanguageWithConst sig C).BoundedFormula α n →
      RelModelTheory.MSO.BoundedFormula sig C α Empty n 0
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    .equal (RelModelTheory.SO.termOfFOLTerm t₁) (RelModelTheory.SO.termOfFOLTerm t₂)
  | _, .rel (.inl (.pred P)) ts => .rel P (fun i ↦ RelModelTheory.SO.termOfFOLTerm (ts i))
  | _, .rel (.inl .top) ts => .top (RelModelTheory.SO.termOfFOLTerm (ts 0))
  | _, .rel (.inr r) _ => Empty.elim r
  | _, .imp φ ψ => φ.toMSO.imp ψ.toMSO
  | _, .all φ => φ.toMSO.all

/-- Embed a first-order sentence over `relLanguageWithConst sig C` into `MSO.Sentence`. -/
def Sentence.toMSO {sig : RelSignature.{u}} {C : Type v}
    (Φ : (relLanguageWithConst sig C).Sentence) : RelModelTheory.MSO.Sentence sig C :=
  BoundedFormula.toMSO Φ

/-- Definitional unfolding of `FirstOrder.Language.Sentence.toMSO`. -/
theorem Sentence.toMSO_def {sig : RelSignature.{u}} {C : Type v}
    (Φ : (relLanguageWithConst sig C).Sentence) : Φ.toMSO = BoundedFormula.toMSO Φ := rfl

private theorem toMSO_toSO_eq {sig : RelSignature.{u}} {C : Type v} {α : Type w₁} :
    ∀ {n : ℕ} (φ : (relLanguageWithConst sig C).BoundedFormula α n), φ.toMSO.toSO = φ.toSO
  | _, .falsum => rfl | _, .equal _ _ => rfl | _, .rel (.inl (.pred _)) _ => rfl
  | _, .rel (.inl .top) _ => rfl | _, .rel (.inr r) _ => Empty.elim r
  | _, .imp φ ψ => by
    change φ.toMSO.toSO.imp ψ.toMSO.toSO = φ.toSO.imp ψ.toSO; rw [toMSO_toSO_eq φ, toMSO_toSO_eq ψ]
  | _, .all φ => by change φ.toMSO.toSO.all = φ.toSO.all; rw [toMSO_toSO_eq φ]

/-- Realization of `φ.toMSO` agrees with `⊤`-relativized first-order realization of `φ`. -/
theorem BoundedFormula.realize_toMSO_iff {sig : RelSignature.{u}} {C : Type v} {α : Type w₁}
    {N : Type w} (I : RelInstance sig C N) {n : ℕ}
    (φ : (relLanguageWithConst sig C).BoundedFormula α n)
    (v : α → I.domain) (xs : Fin n → I.domain) :
    φ.toMSO.Realize I v xs (fun b ↦ Empty.elim b) Fin.elim0 ↔
      (PaperLib.RelLanguage.BoundedFormula.relativizeTop φ).Realize
        (fun a ↦ I.ofTerm (v a).1 (v a).2)
        (fun i ↦ I.ofTerm (xs i).1 (xs i).2) := by
  rw [← RelModelTheory.MSO.BoundedFormula.realize_toSO_iff I φ.toMSO v xs, toMSO_toSO_eq]
  exact BoundedFormula.realize_toSO_iff I φ v xs

/-- First-order logic embeds faithfully into MSO at the sentence level. -/
theorem Sentence.models_toMSO_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (Φ : (relLanguageWithConst sig C).Sentence) (I : RelInstance sig C N) :
    Φ.toMSO.Models I ↔ I.ModelsSentence Φ := by
  rw [← RelModelTheory.MSO.Sentence.models_toSO_iff, RelModelTheory.MSO.Sentence.toSO_def,
    Sentence.toMSO_def, toMSO_toSO_eq, ← Sentence.toSO_def]
  exact Sentence.models_toSO_iff Φ I

end FirstOrder.Language

namespace RelModelTheory

open PaperLib.RelModelTheory

namespace MSO.BoundedFormula

/-- Wrap an MSO bounded formula in `k` universal first-order quantifiers. -/
def alls {sig : RelSignature.{u}} {C : Type v} {α : Type w₁} {β : Type w₂} {m : ℕ} :
    ∀ {k : ℕ}, BoundedFormula sig C α β k m → BoundedFormula sig C α β 0 m
  | 0, φ => φ | _ + 1, φ => BoundedFormula.alls φ.all

/-- Wrap an MSO bounded formula in `k` universal set quantifiers. -/
def allSets {sig : RelSignature.{u}} {C : Type v} {α : Type w₁} {β : Type w₂} {n : ℕ} :
    ∀ {k : ℕ}, BoundedFormula sig C α β n k → BoundedFormula sig C α β n 0
  | 0, φ => φ | _ + 1, φ => BoundedFormula.allSets φ.allSet

section PrefixLemmas
variable {sig : RelSignature.{u}} {C : Type v} {α : Type w₁} {β : Type w₂} {N : Type w}
  (I : RelInstance sig C N) (v : α → I.domain) (V : β → Set I.domain)

private theorem realize_alls_iff {m : ℕ} (Xs : Fin m → Set I.domain) :
    ∀ {k : ℕ} (φ : BoundedFormula sig C α β k m),
      φ.alls.Realize I v Fin.elim0 V Xs ↔ ∀ xs : Fin k → I.domain, φ.Realize I v xs V Xs
  | 0, _ => ⟨fun h xs ↦ (Subsingleton.elim xs Fin.elim0) ▸ h, fun h ↦ h Fin.elim0⟩
  | k + 1, φ => by
    rw [show φ.alls = φ.all.alls from rfl, realize_alls_iff Xs φ.all]
    exact ⟨fun h ys ↦ (Fin.snoc_init_self ys) ▸ h (Fin.init ys) (ys (Fin.last k)),
      fun h xs x ↦ h (Fin.snoc xs x)⟩

private theorem realize_allSets_iff {n : ℕ} (xs : Fin n → I.domain) :
    ∀ {k : ℕ} (φ : BoundedFormula sig C α β n k),
      φ.allSets.Realize I v xs V Fin.elim0 ↔ ∀ Xs : Fin k → Set I.domain, φ.Realize I v xs V Xs
  | 0, _ => ⟨fun h Xs ↦ (Subsingleton.elim Xs Fin.elim0) ▸ h, fun h ↦ h Fin.elim0⟩
  | k + 1, φ => by
    rw [show φ.allSets = φ.allSet.allSets from rfl, realize_allSets_iff xs φ.allSet]
    exact ⟨fun h Ys ↦ (Fin.snoc_init_self Ys) ▸ h (Fin.init Ys) (Ys (Fin.last k)),
      fun h Xs S ↦ h (Fin.snoc Xs S)⟩

private theorem realize_foldr_and_iff {n m : ℕ} (xs : Fin n → I.domain)
    (Xs : Fin m → Set I.domain) :
    ∀ l : List (BoundedFormula sig C α β n m),
      (l.foldr BoundedFormula.and BoundedFormula.topForm).Realize I v xs V Xs ↔
        ∀ φ ∈ l, φ.Realize I v xs V Xs
  | [] => by simp | φ :: r => by simp [realize_foldr_and_iff xs Xs r]

private theorem realize_foldr_or_iff {n m : ℕ} (xs : Fin n → I.domain)
    (Xs : Fin m → Set I.domain) :
    ∀ l : List (BoundedFormula sig C α β n m),
      (l.foldr BoundedFormula.or BoundedFormula.falsum).Realize I v xs V Xs ↔
        ∃ φ ∈ l, φ.Realize I v xs V Xs
  | [] => by simp | φ :: r => by simp [realize_foldr_or_iff xs Xs r]
end PrefixLemmas
end MSO.BoundedFormula

namespace MDDLRule

/-- Translate a rule term in `C ⊕ Fin vars` into an MSO term in `C ⊕ (Empty ⊕ Fin vars)`. -/
def termToMSOTerm {C : Type v} {vars : ℕ} : C ⊕ Fin vars → C ⊕ (Empty ⊕ Fin vars)
  | .inl c => .inl c | .inr j => .inr (.inr j)

/-- Translate a rule body atom into an MSO formula with `r.vars` individual variables and
`numFresh` set variables. -/
def bodyAtomToMSO {sig : RelSignature.{u}} {C : Type v} {numFresh : ℕ}
    (r : MDDLRule sig C numFresh)
    (a : RelAtom (sig.extend (fun _ : Fin numFresh ↦ 1)) (C ⊕ Fin r.vars)) :
    MSO.BoundedFormula sig C Empty Empty r.vars numFresh :=
  match a with
  | ⟨.inl P, ts⟩ => .rel P (fun i ↦ termToMSOTerm (ts i))
  | ⟨.inr ⟨p⟩, ts⟩ => .memSet (.inr p) (termToMSOTerm (ts 0))

/-- Translate a rule head atom `(p, t)` into an MSO set-membership atom. -/
def headAtomToMSO {sig : RelSignature.{u}} {C : Type v} {numFresh : ℕ}
    (r : MDDLRule sig C numFresh) (h : Fin numFresh × (C ⊕ Fin r.vars)) :
    MSO.BoundedFormula sig C Empty Empty r.vars numFresh :=
  .memSet (.inr h.1) (termToMSOTerm h.2)

/-- Translate an MDDL rule into an MSO formula over `numFresh` free set variables. -/
def toMSOFormula {sig : RelSignature.{u}} {C : Type v} {numFresh : ℕ}
    (r : MDDLRule sig C numFresh) : MSO.BoundedFormula sig C Empty Empty 0 numFresh :=
  MSO.BoundedFormula.alls
    (((r.body.map (bodyAtomToMSO r)).foldr MSO.BoundedFormula.and MSO.BoundedFormula.topForm).imp
      ((r.head.map (headAtomToMSO r)).foldr MSO.BoundedFormula.or MSO.BoundedFormula.falsum))

end MDDLRule

namespace MDDLQuery

/-- Embed an MDDL query directly into `MSO.Sentence`. -/
def toMSO {sig : RelSignature.{u}} {C : Type v} (q : MDDLQuery sig C) : MSO.Sentence sig C :=
  MSO.BoundedFormula.allSets
    ((q.rules.map MDDLRule.toMSOFormula).foldr MSO.BoundedFormula.and
      MSO.BoundedFormula.topForm).not

/-- Definitional unfolding of `MDDLQuery.toMSO`. -/
theorem toMSO_def {sig : RelSignature.{u}} {C : Type v} (q : MDDLQuery sig C) :
    q.toMSO = MSO.BoundedFormula.allSets
      ((q.rules.map MDDLRule.toMSOFormula).foldr MSO.BoundedFormula.and
        MSO.BoundedFormula.topForm).not := rfl

private theorem evalTermSum_termToMSOTerm {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (I : RelInstance sig C N) {vars : ℕ} (α : Fin vars → I.domain) (t : C ⊕ Fin vars) :
    SO.evalTermSum I Empty.elim α (MDDLRule.termToMSOTerm t) = MDDLRule.termEval α t := by
  cases t <;> rfl

private theorem rule_toMSOFormula_realize_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (I : RelInstance sig C N) {numFresh : ℕ} (Xs : Fin numFresh → Set I.domain)
    (Rs : Fin numFresh → Set (Fin 1 → I.domain))
    (hXR : ∀ p (d : I.domain), d ∈ Xs p ↔ ![d] ∈ Rs p) (r : MDDLRule sig C numFresh) :
    r.toMSOFormula.Realize I Empty.elim Fin.elim0 (fun b ↦ Empty.elim b) Xs ↔
      (∀ α : Fin r.vars → I.domain,
        (∀ a ∈ r.body, a.map (MDDLRule.termEval α) ∈ (I.extendRels Rs).facts) →
        ∃ h ∈ r.head, ∃ d : I.domain, d.1 = MDDLRule.termEval α h.2 ∧ ![d] ∈ Rs h.1) := by
  rw [MDDLRule.toMSOFormula, MSO.BoundedFormula.realize_alls_iff]
  refine forall_congr' fun α ↦ ?_
  simp only [MSO.BoundedFormula.realize_imp, MSO.BoundedFormula.realize_foldr_and_iff,
    MSO.BoundedFormula.realize_foldr_or_iff, List.mem_map]
  have hev := evalTermSum_termToMSOTerm I α
  refine imp_congr ⟨fun h a ha ↦ ?_, fun h φ ⟨a, ha, hφ⟩ ↦ ?_⟩ ⟨?_, ?_⟩
  · have h1 := h (r.bodyAtomToMSO a) ⟨a, ha, rfl⟩
    rcases a with ⟨P | p, ts⟩
    · simp only [MDDLRule.bodyAtomToMSO, MSO.BoundedFormula.realize_rel] at h1
      rw [RelAtom.map_def, RelInstance.mem_extendRels_facts_inl_iff]
      exact (MSO.relAtom_eq_of_args (sig := sig) fun i ↦ hev (ts i)) ▸ h1
    · simp only [MDDLRule.bodyAtomToMSO, MSO.BoundedFormula.realize_memSet, MSO.evalSet_inr,
        hev] at h1
      rcases h1 with ⟨d, hd, hdXs⟩; rw [RelAtom.map_def, RelInstance.mem_extendRels_facts_inr_iff]
      exact ⟨![d], (hXR p.down d).mp hdXs, funext fun i ↦ by fin_cases i; exact hd.symm⟩
  · subst hφ; have hmem := h a ha; rw [RelAtom.map_def] at hmem
    rcases a with ⟨P | p, ts⟩
    · rw [RelInstance.mem_extendRels_facts_inl_iff] at hmem
      simp only [MDDLRule.bodyAtomToMSO, MSO.BoundedFormula.realize_rel]
      exact (MSO.relAtom_eq_of_args (sig := sig) fun i ↦ (hev (ts i)).symm) ▸ hmem
    · rw [RelInstance.mem_extendRels_facts_inr_iff] at hmem; rcases hmem with ⟨t, ht, hts⟩
      simp only [MDDLRule.bodyAtomToMSO, MSO.BoundedFormula.realize_memSet, MSO.evalSet_inr, hev]
      exact ⟨t 0, (congrFun hts 0).symm, (hXR p.down (t 0)).mpr
        ((funext fun i ↦ by fin_cases i; rfl : ![t 0] = t) ▸ ht)⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, hsat⟩
    simp only [MDDLRule.headAtomToMSO, MSO.BoundedFormula.realize_memSet, MSO.evalSet_inr,
      hev] at hsat
    rcases hsat with ⟨d, hd, hdXs⟩; exact ⟨h, hh, d, hd, (hXR h.1 d).mp hdXs⟩
  · rintro ⟨h, hh, d, hd, hdRs⟩; refine ⟨r.headAtomToMSO h, ⟨h, hh, rfl⟩, ?_⟩
    simp only [MDDLRule.headAtomToMSO, MSO.BoundedFormula.realize_memSet, MSO.evalSet_inr, hev]
    exact ⟨d, hd, (hXR h.1 d).mpr hdRs⟩

/-- Monadic disjunctive datalog embeds faithfully into monadic second-order logic. -/
theorem models_toMSO_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (q : MDDLQuery sig C) (I : RelInstance sig C N) : q.toMSO.Models I ↔ q.Models I := by
  rw [MSO.Sentence.models_iff, toMSO_def, MSO.BoundedFormula.realize_allSets_iff,
    models_iff_rules]
  simp only [MSO.BoundedFormula.realize_not, MSO.BoundedFormula.realize_foldr_and_iff,
    List.mem_map]
  have hcongr (Xs : Fin q.numFresh → Set I.domain) (Rs : Fin q.numFresh → Set (Fin 1 → I.domain))
      (hXR : ∀ p (d : I.domain), d ∈ Xs p ↔ ![d] ∈ Rs p) :
      ((∀ φ, (∃ r ∈ q.rules, r.toMSOFormula = φ) →
        φ.Realize I Empty.elim Fin.elim0 (fun b ↦ Empty.elim b) Xs) ↔
      (∀ r ∈ q.rules, ∀ α : Fin r.vars → I.domain,
        (∀ a ∈ r.body, a.map (MDDLRule.termEval α) ∈ (I.extendRels Rs).facts) →
        ∃ h ∈ r.head, ∃ d : I.domain, d.1 = MDDLRule.termEval α h.2 ∧ ![d] ∈ Rs h.1)) :=
    ⟨fun hall r hr ↦ (rule_toMSOFormula_realize_iff I Xs Rs hXR r).mp (hall _ ⟨r, hr, rfl⟩),
      fun hall _ ⟨r, hr, hφ⟩ ↦ hφ ▸ (rule_toMSOFormula_realize_iff I Xs Rs hXR r).mpr (hall r hr)⟩
  exact ⟨fun h Rs ↦ (not_congr (hcongr (fun p ↦ {d | ![d] ∈ Rs p}) Rs (fun _ _ ↦ Iff.rfl))).mp
      (h _),
    fun h Xs ↦ (not_congr (hcongr Xs (fun p ↦ {t | t 0 ∈ Xs p}) (fun _ _ ↦ Iff.rfl)).symm).mp
      (h _)⟩

end MDDLQuery

/-! ### 3. MSO Interpretations and Preservation Theorem -/

/-- A first-order-definable MSO interpretation of `(sig₂, C₂)`-instances inside
`(sig₁, C₁)`-instances via definable domain `phiTop`, equality `phiEq`, constants `phiConst`, and
relations `phiRel`. -/
structure MSOInterpretation (sig₁ : RelSignature.{u₁}) (C₁ : Type v₁)
    (sig₂ : RelSignature.{u₂}) (C₂ : Type v₂) : Type (max u₁ v₁ u₂ v₂) where
  /-- Unary formula defining the interpreted domain inside the host domain. -/
  phiTop : MSO.BoundedFormula sig₁ C₁ Empty Empty 1 0
  /-- Binary formula defining the interpreted equality congruence on the `phiTop`-domain. -/
  phiEq : MSO.BoundedFormula sig₁ C₁ Empty Empty 2 0
  /-- Unary formula defining the element interpreting each constant `c : C₂`. -/
  phiConst : C₂ → MSO.BoundedFormula sig₁ C₁ Empty Empty 1 0
  /-- `k`-ary formula defining each relation `P : sig₂.Pred` on the `phiTop`-domain. -/
  phiRel : ∀ P : sig₂.Pred, MSO.BoundedFormula sig₁ C₁ Empty Empty (sig₂.arity P) 0

namespace MSOInterpretation

/-- The `phiTop`-definable domain subset of `B.domain` under interpretation `ℐ`. -/
abbrev Dom {sig₁ : RelSignature.{u₁}} {C₁ : Type v₁} {sig₂ : RelSignature.{u₂}} {C₂ : Type v₂}
    {N₁ : Type w₁} (ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂) (B : RelInstance sig₁ C₁ N₁) :
    Type (max v₁ w₁) :=
  {b : B.domain // ℐ.phiTop.Realize B Empty.elim ![b] Empty.elim Fin.elim0}

section InterpretationMaps
variable {sig₁ : RelSignature.{u₁}} {C₁ : Type v₁} {sig₂ : RelSignature.{u₂}} {C₂ : Type v₂}
  {N₁ : Type w₁} {N₂ : Type w₂}

/-- Semantic realization of `ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂` interpreting `A` inside `B`
via a surjective quotient map from `ℐ.Dom B` onto `A.domain`. -/
def RealizesMap (ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂) (B : RelInstance sig₁ C₁ N₁)
    (A : RelInstance sig₂ C₂ N₂) : Prop :=
  ∃ f : ℐ.Dom B → A.domain, Function.Surjective f ∧
    (∀ b₁ b₂, ℐ.phiEq.Realize B Empty.elim ![b₁.1, b₂.1] Empty.elim Fin.elim0 ↔ f b₁ = f b₂) ∧
    (∀ (c : C₂) (b),
      (ℐ.phiConst c).Realize B Empty.elim ![b.1] Empty.elim Fin.elim0 ↔ (f b).1 = Sum.inl c) ∧
    (∀ (P : sig₂.Pred) (bs : Fin (sig₂.arity P) → ℐ.Dom B),
      (ℐ.phiRel P).Realize B Empty.elim (fun i ↦ (bs i).1) Empty.elim Fin.elim0 ↔
        ⟨P, fun i ↦ (f (bs i)).1⟩ ∈ A.facts)

/-- Definitional unfolding of `MSOInterpretation.RealizesMap`. -/
theorem realizesMap_def (ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂) (B : RelInstance sig₁ C₁ N₁)
    (A : RelInstance sig₂ C₂ N₂) :
    ℐ.RealizesMap B A =
      (∃ f : ℐ.Dom B → A.domain, Function.Surjective f ∧
        (∀ b₁ b₂, ℐ.phiEq.Realize B Empty.elim ![b₁.1, b₂.1] Empty.elim Fin.elim0 ↔ f b₁ = f b₂) ∧
        (∀ (c : C₂) (b),
          (ℐ.phiConst c).Realize B Empty.elim ![b.1] Empty.elim Fin.elim0 ↔ (f b).1 = Sum.inl c) ∧
        (∀ (P : sig₂.Pred) (bs : Fin (sig₂.arity P) → ℐ.Dom B),
          (ℐ.phiRel P).Realize B Empty.elim (fun i ↦ (bs i).1) Empty.elim Fin.elim0 ↔
            ⟨P, fun i ↦ (f (bs i)).1⟩ ∈ A.facts)) := rfl

/-- Characterization of `MSOInterpretation.RealizesMap`. -/
@[simp, grind =] theorem realizesMap_iff {ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂}
    {B : RelInstance sig₁ C₁ N₁} {A : RelInstance sig₂ C₂ N₂} :
    ℐ.RealizesMap B A ↔
      ∃ f : ℐ.Dom B → A.domain, Function.Surjective f ∧
        (∀ b₁ b₂, ℐ.phiEq.Realize B Empty.elim ![b₁.1, b₂.1] Empty.elim Fin.elim0 ↔ f b₁ = f b₂) ∧
        (∀ (c : C₂) (b),
          (ℐ.phiConst c).Realize B Empty.elim ![b.1] Empty.elim Fin.elim0 ↔ (f b).1 = Sum.inl c) ∧
        (∀ (P : sig₂.Pred) (bs : Fin (sig₂.arity P) → ℐ.Dom B),
          (ℐ.phiRel P).Realize B Empty.elim (fun i ↦ (bs i).1) Empty.elim Fin.elim0 ↔
            ⟨P, fun i ↦ (f (bs i)).1⟩ ∈ A.facts) := Iff.rfl
end InterpretationMaps

/-- The identity MSO interpretation from `(sig, C)` to `(sig, C)`. -/
def id (sig : RelSignature.{u}) (C : Type v) : MSOInterpretation sig C sig C where
  phiTop := .top (.inr (.inr 0))
  phiEq := .equal (.inr (.inr 0)) (.inr (.inr 1))
  phiConst c := .equal (.inl c) (.inr (.inr 0))
  phiRel P := .rel P (fun i ↦ .inr (.inr i))

/-- Every instance realizes itself under `MSOInterpretation.id`. -/
theorem id_realizesMap {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (I : RelInstance sig C N) : (MSOInterpretation.id sig C).RealizesMap I I := by
  refine ⟨fun b ↦ b.1, fun a ↦ ⟨⟨a, a.2⟩, rfl⟩, ?_, ?_, fun P bs ↦ by simp [id]⟩
  · rintro ⟨b₁, _⟩ ⟨b₂, _⟩
    simp only [id, MSO.BoundedFormula.realize_equal, SO.evalTermCarrier_eq_iff,
      SO.evalTermSum_inr_inr]; exact ⟨Subtype.ext, congrArg Subtype.val⟩
  · intro c ⟨b, _⟩
    simp only [id, MSO.BoundedFormula.realize_equal, SO.evalTermCarrier_eq_iff,
      SO.evalTermSum_inl, SO.evalTermSum_inr_inr]; exact eq_comm

end MSOInterpretation

section Interpretability
variable {sig₁ : RelSignature.{u₁}} {C₁ : Type v₁} {sig₂ : RelSignature.{u₂}} {C₂ : Type v₂}
  {N₁ : Type w₁} {N₂ : Type w₂} {N₃ : Type w₃}

/-- `A` is MSO-interpretable in `B` if some MSO interpretation realizes `A` inside `B`. -/
def IsMSOInterpretableIn (A : RelInstance sig₂ C₂ N₂) (B : RelInstance sig₁ C₁ N₁) : Prop :=
  ∃ ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂, ℐ.RealizesMap B A

/-- Definitional unfolding of `IsMSOInterpretableIn`. -/
theorem isMSOInterpretableIn_def (A : RelInstance sig₂ C₂ N₂) (B : RelInstance sig₁ C₁ N₁) :
    IsMSOInterpretableIn A B = ∃ ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂, ℐ.RealizesMap B A := rfl

/-- Characterization of `IsMSOInterpretableIn`. -/
@[simp, grind =] theorem isMSOInterpretableIn_iff {A : RelInstance sig₂ C₂ N₂}
    {B : RelInstance sig₁ C₁ N₁} :
    IsMSOInterpretableIn A B ↔ ∃ ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂, ℐ.RealizesMap B A :=
  Iff.rfl

/-- Every relational instance is MSO-interpretable in itself. -/
theorem IsMSOInterpretableIn.refl {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (I : RelInstance sig C N) : IsMSOInterpretableIn I I :=
  ⟨MSOInterpretation.id sig C, MSOInterpretation.id_realizesMap I⟩

/-- MSO-interpretability is preserved under isomorphism of the target instance `A`. -/
theorem IsMSOInterpretableIn.of_iso_left {A : RelInstance sig₂ C₂ N₂}
    {A' : RelInstance sig₂ C₂ N₃} {B : RelInstance sig₁ C₁ N₁} (e : A.Iso A')
    (h : IsMSOInterpretableIn A B) : IsMSOInterpretableIn A' B := by
  rcases h with ⟨ℐ, f, hsurj, heq, hconst, hrel⟩
  refine ⟨ℐ, fun b ↦ e.toEquiv (f b), e.toEquiv.surjective.comp hsurj,
    fun b₁ b₂ ↦ (heq b₁ b₂).trans e.toEquiv.apply_eq_iff_eq.symm, fun c b ↦ (hconst c b).trans
      ⟨fun hc ↦ by dsimp only; rw [(Subtype.ext hc : f b = ⟨Sum.inl c, hc ▸ (f b).2⟩)]
                   exact e.map_const c (hc ▸ (f b).2),
       fun hc ↦ (congrArg Subtype.val (e.toEquiv.symm_apply_apply (f b)).symm).trans
         ((congrArg (fun x : A'.domain ↦ (e.toEquiv.symm x).1) (Subtype.ext hc)).trans
           (e.symm.map_const c (hc ▸ (e.toEquiv (f b)).2)))⟩,
    fun P bs ↦ (hrel P bs).trans ⟨fun hm ↦ MSO.rel_atom_of_hom e.toHom hm fun _ ↦ rfl,
      fun hm ↦ MSO.rel_atom_of_hom e.invHom hm fun i ↦ by
        dsimp only; rw [RelInstance.Iso.invHom_apply]
        exact congrArg Subtype.val (e.toEquiv.symm_apply_apply _)⟩⟩

private theorem closed_iso_iff {sig : RelSignature.{u}} {C : Type v} {N₁ : Type w₁} {N₂ : Type w₂}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : I.Iso J) {k : ℕ}
    (φ : MSO.BoundedFormula sig C Empty Empty k 0) (ys : Fin k → J.domain) :
    φ.Realize J Empty.elim ys Empty.elim Fin.elim0 ↔
      φ.Realize I Empty.elim (e.toEquiv.symm ∘ ys) Empty.elim Fin.elim0 := by
  have hev := (MSO.iso_realize_closed_iff e φ (e.toEquiv.symm ∘ ys)).symm
  rwa [(funext fun i ↦ e.toEquiv.apply_symm_apply (ys i) : e.toEquiv ∘ (e.toEquiv.symm ∘ ys) = ys)]
    at hev

/-- MSO-interpretability is preserved under isomorphism of the host instance `B`. -/
theorem IsMSOInterpretableIn.of_iso_right {A : RelInstance sig₂ C₂ N₂}
    {B : RelInstance sig₁ C₁ N₁} {B' : RelInstance sig₁ C₁ N₃} (e : B.Iso B')
    (h : IsMSOInterpretableIn A B) : IsMSOInterpretableIn A B' := by
  rcases h with ⟨ℐ, f, hsurj, heq, hconst, hrel⟩
  have htop_iff (b' : B'.domain) : ℐ.phiTop.Realize B' Empty.elim ![b'] Empty.elim Fin.elim0 ↔
      ℐ.phiTop.Realize B Empty.elim ![e.toEquiv.symm b'] Empty.elim Fin.elim0 := by
    rw [closed_iso_iff e ℐ.phiTop ![b'],
      (funext fun i ↦ by fin_cases i; rfl : e.toEquiv.symm ∘ ![b'] = ![e.toEquiv.symm b'])]
  let liftB : ℐ.Dom B' → ℐ.Dom B := fun b' ↦ ⟨e.toEquiv.symm b'.1, (htop_iff b'.1).mp b'.2⟩
  refine ⟨ℐ, fun b' ↦ f (liftB b'), fun a ↦ ?_, fun b₁' b₂' ↦ ?_, fun c b' ↦ ?_, fun P bs' ↦
      (closed_iso_iff e (ℐ.phiRel P) (fun i ↦ (bs' i).1)).trans (hrel P fun i ↦ liftB (bs' i))⟩
  · obtain ⟨⟨b, hb⟩, hfb⟩ := hsurj a; have hb' := (htop_iff (e.toEquiv b)).mpr (by simpa using hb)
    refine ⟨⟨e.toEquiv b, hb'⟩, ?_⟩; dsimp only
    rwa [(Subtype.ext (e.toEquiv.symm_apply_apply b) : liftB ⟨e.toEquiv b, hb'⟩ = ⟨b, hb⟩)]
  · rw [closed_iso_iff e ℐ.phiEq ![b₁'.1, b₂'.1], (funext fun i ↦ by fin_cases i <;> rfl :
      e.toEquiv.symm ∘ ![b₁'.1, b₂'.1] = ![(liftB b₁').1, (liftB b₂').1])]; exact heq _ _
  · rw [closed_iso_iff e (ℐ.phiConst c) ![b'.1], (funext fun i ↦ by fin_cases i; rfl :
      e.toEquiv.symm ∘ ![b'.1] = ![(liftB b').1])]; exact hconst c _
end Interpretability

/-! #### Formula Translation and Preservation Theorem -/

namespace MSO.BoundedFormula

/-- Reindex closed bound individual variables along `ρv : Fin n → α ⊕ Fin n'`. -/
def liftTermVars {C : Type v} {α : Type w₁} {n n' : ℕ} (ρv : Fin n → α ⊕ Fin n') :
    C ⊕ (Empty ⊕ Fin n) → C ⊕ (α ⊕ Fin n')
  | .inl c => .inl c | .inr (.inl e) => Empty.elim e | .inr (.inr i) => .inr (ρv i)

/-- Reindex closed bound set variables along `ρs : Fin m → β ⊕ Fin m'`. -/
def liftSetVars {β : Type w₂} {m m' : ℕ} (ρs : Fin m → β ⊕ Fin m') : Empty ⊕ Fin m → β ⊕ Fin m'
  | .inl e => Empty.elim e | .inr j => ρs j

/-- Lift a closed-free-variable MSO formula into a larger context `(α, β, n', m')`. -/
def lift {sig : RelSignature.{u}} {C : Type v} (α : Type w₁) (β : Type w₂) :
    ∀ {n m n' m' : ℕ}, BoundedFormula sig C Empty Empty n m →
      (Fin n → α ⊕ Fin n') → (Fin m → β ⊕ Fin m') → BoundedFormula sig C α β n' m'
  | _, _, _, _, .falsum, _, _ => .falsum
  | _, _, _, _, .equal t₁ t₂, ρv, _ => .equal (liftTermVars ρv t₁) (liftTermVars ρv t₂)
  | _, _, _, _, .rel P ts, ρv, _ => .rel P (fun i ↦ liftTermVars ρv (ts i))
  | _, _, _, _, .top t, ρv, _ => .top (liftTermVars ρv t)
  | _, _, _, _, .memSet X t, ρv, ρs => .memSet (liftSetVars ρs X) (liftTermVars ρv t)
  | _, _, _, _, .imp φ ψ, ρv, ρs => (lift α β φ ρv ρs).imp (lift α β ψ ρv ρs)
  | _, _, n', _, .all φ, ρv, ρs =>
    (lift α β φ
      (Fin.snoc (fun i ↦ Sum.map id Fin.castSucc (ρv i)) (.inr (Fin.last n'))) ρs).all
  | _, _, _, m', .allSet φ, ρv, ρs =>
    (lift α β φ ρv
      (Fin.snoc (fun j ↦ Sum.map id Fin.castSucc (ρs j)) (.inr (Fin.last m')))).allSet

private theorem evalTermSum_liftTermVars {sig : RelSignature.{u}} {C : Type v} {α : Type w₁}
    {N : Type w} (B : RelInstance sig C N) {n n' : ℕ} (ρv : Fin n → α ⊕ Fin n')
    (v' : α → B.domain) (xs' : Fin n' → B.domain) (t : C ⊕ (Empty ⊕ Fin n)) :
    SO.evalTermSum B v' xs' (liftTermVars ρv t) =
      SO.evalTermSum B Empty.elim (fun i ↦ Sum.elim v' xs' (ρv i)) t := by
  rcases t with c | (e | i) <;>
    [rfl; exact Empty.elim e; (rcases hρ : ρv i with a | k <;> simp [liftTermVars, hρ])]

/-- Realization of `MSO.BoundedFormula.lift` agrees with realization under substituted tuples. -/
theorem realize_lift_iff {sig : RelSignature.{u}} {C : Type v} {α : Type w₁} {β : Type w₂}
    {N : Type w} (B : RelInstance sig C N) :
    ∀ {n m n' m' : ℕ} (φ : BoundedFormula sig C Empty Empty n m)
      (ρv : Fin n → α ⊕ Fin n') (ρs : Fin m → β ⊕ Fin m')
      (v' : α → B.domain) (xs' : Fin n' → B.domain)
      (V' : β → Set B.domain) (Xs' : Fin m' → Set B.domain),
      (lift α β φ ρv ρs).Realize B v' xs' V' Xs' ↔
        φ.Realize B Empty.elim (fun i ↦ Sum.elim v' xs' (ρv i)) (fun e ↦ Empty.elim e)
          (fun j ↦ evalSet V' Xs' (ρs j))
  | _, _, _, _, .falsum, _, _, _, _, _, _ => Iff.rfl
  | _, _, _, _, .equal _ _, _, _, _, _, _, _ => by
    simp only [lift, realize_equal, evalTermSum_liftTermVars, SO.evalTermCarrier_eq_iff]
  | _, _, _, _, .rel _ _, _, _, _, _, _, _ => by
    simp only [lift, realize_rel, evalTermSum_liftTermVars]
  | _, _, _, _, .top _, _, _, _, _, _, _ => by
    simp only [lift, realize_top, evalTermSum_liftTermVars]
  | _, _, _, _, .memSet X t, ρv, ρs, v', xs', V', Xs' => by
    simp only [lift, realize_memSet, evalTermSum_liftTermVars]
    have hset : evalSet V' Xs' (liftSetVars ρs X) =
        evalSet (fun e ↦ Empty.elim e) (fun j ↦ evalSet V' Xs' (ρs j)) X := by
      rcases X with e | j <;>
        [exact Empty.elim e; (rcases hρ : ρs j with b | k <;> simp [liftSetVars, hρ])]
    rw [hset]
  | _, _, _, _, .imp φ ψ, ρv, ρs, v', xs', V', Xs' => imp_congr
      (realize_lift_iff B φ ρv ρs v' xs' V' Xs') (realize_lift_iff B ψ ρv ρs v' xs' V' Xs')
  | _, _, n', _, .all φ, ρv, ρs, v', xs', V', Xs' => by
    simp only [lift, realize_all]; refine forall_congr' fun x ↦ ?_
    have hfn : (fun i ↦ Sum.elim v' (Fin.snoc xs' x) (Fin.snoc (α := fun _ ↦ α ⊕ Fin (n' + 1))
        (fun j ↦ Sum.map id Fin.castSucc (ρv j)) (.inr (Fin.last n')) i)) =
        Fin.snoc (fun j ↦ Sum.elim v' xs' (ρv j)) x := funext fun i ↦ by
      induction i using Fin.lastCases with
      | last => simp | cast j => rcases h : ρv j with a | k <;> simp [h]
    rw [realize_lift_iff B φ _ ρs v' (Fin.snoc xs' x) V' Xs', hfn]
  | _, _, _, m', .allSet φ, ρv, ρs, v', xs', V', Xs' => by
    simp only [lift, realize_allSet]; refine forall_congr' fun S ↦ ?_
    have hfn : (fun j ↦ evalSet V' (Fin.snoc Xs' S) (Fin.snoc (α := fun _ ↦ β ⊕ Fin (m' + 1))
        (fun l ↦ Sum.map id Fin.castSucc (ρs l)) (.inr (Fin.last m')) j)) =
        Fin.snoc (fun l ↦ evalSet V' Xs' (ρs l)) S := funext fun j ↦ by
      induction j using Fin.lastCases with
      | last => simp | cast l => rcases h : ρs l with b | k <;> simp [h]
    rw [realize_lift_iff B φ ρv _ v' xs' V' (Fin.snoc Xs' S), hfn]

end MSO.BoundedFormula

namespace MSOInterpretation

section LiftHelpers
variable {sig : RelSignature.{u}} {C : Type v} {α : Type w₁} {β : Type w₂} {N : Type w}
  (B : RelInstance sig C N)

private theorem realize_lift_empty {n n' m' : ℕ} (φ : MSO.BoundedFormula sig C Empty Empty n 0)
    (ρv : Fin n → α ⊕ Fin n') (v' : α → B.domain) (xs' : Fin n' → B.domain)
    (V' : β → Set B.domain) (Xs' : Fin m' → Set B.domain) :
    (MSO.BoundedFormula.lift α β φ ρv Fin.elim0).Realize B v' xs' V' Xs' ↔
      φ.Realize B Empty.elim (fun i ↦ Sum.elim v' xs' (ρv i)) Empty.elim Fin.elim0 := by
  rw [MSO.BoundedFormula.realize_lift_iff,
    (funext fun e ↦ e.elim : (fun e : Empty ↦ Empty.elim (C := Set B.domain) e) = Empty.elim),
    (funext fun j ↦ j.elim0 : (fun j : Fin 0 ↦ MSO.evalSet V' Xs' (Fin.elim0 j)) = Fin.elim0)]

private theorem realize_lift1 {n' m' : ℕ} (φ : MSO.BoundedFormula sig C Empty Empty 1 0)
    (u : α ⊕ Fin n') (v' : α → B.domain) (xs' : Fin n' → B.domain) (V' : β → Set B.domain)
    (Xs' : Fin m' → Set B.domain) :
    (MSO.BoundedFormula.lift α β φ ![u] Fin.elim0).Realize B v' xs' V' Xs' ↔
      φ.Realize B Empty.elim ![Sum.elim v' xs' u] Empty.elim Fin.elim0 := by
  rw [realize_lift_empty, (funext fun j ↦ by fin_cases j; rfl :
    (fun j : Fin 1 ↦ Sum.elim v' xs' (![u] j)) = ![Sum.elim v' xs' u])]

private theorem realize_lift1_snoc_last {n' m' : ℕ} (φ : MSO.BoundedFormula sig C Empty Empty 1 0)
    (v' : α → B.domain) (xs' : Fin n' → B.domain) (y : B.domain) (V' : β → Set B.domain)
    (Xs' : Fin m' → Set B.domain) :
    (MSO.BoundedFormula.lift α β φ ![.inr (Fin.last n')] Fin.elim0).Realize B v'
        (Fin.snoc xs' y) V' Xs' ↔ φ.Realize B Empty.elim ![y] Empty.elim Fin.elim0 := by
  rw [realize_lift1]; simp

private theorem realize_lift2 {n' m' : ℕ} (φ : MSO.BoundedFormula sig C Empty Empty 2 0)
    (u₁ u₂ : α ⊕ Fin n') (v' : α → B.domain) (xs' : Fin n' → B.domain) (V' : β → Set B.domain)
    (Xs' : Fin m' → Set B.domain) :
    (MSO.BoundedFormula.lift α β φ ![u₁, u₂] Fin.elim0).Realize B v' xs' V' Xs' ↔
      φ.Realize B Empty.elim ![Sum.elim v' xs' u₁, Sum.elim v' xs' u₂] Empty.elim Fin.elim0 := by
  rw [realize_lift_empty, (funext fun j ↦ by fin_cases j <;> rfl :
    (fun j : Fin 2 ↦ Sum.elim v' xs' (![u₁, u₂] j)) = ![Sum.elim v' xs' u₁, Sum.elim v' xs' u₂])]
end LiftHelpers

/-- Shift bound individual indices in a term along `h : n₁ ≤ n₂`. -/
def shiftTermLE {C₂ : Type v₂} {α : Type w₁} {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    C₂ ⊕ (α ⊕ Fin n₁) → C₂ ⊕ (α ⊕ Fin n₂)
  | .inl c => .inl c
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr i) => .inr (.inr (Fin.castLE h i))

private theorem evalTermSum_shiftTermLE {sig₂ : RelSignature.{u₂}} {C₂ : Type v₂} {α : Type w₁}
    {N₂ : Type w₂} (A : RelInstance sig₂ C₂ N₂) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (v : α → A.domain) (xs₁ : Fin n₁ → A.domain) (xs₂ : Fin n₂ → A.domain)
    (hxs : ∀ i, xs₂ (Fin.castLE h i) = xs₁ i) (t : C₂ ⊕ (α ⊕ Fin n₁)) :
    SO.evalTermSum A v xs₂ (shiftTermLE h t) = SO.evalTermSum A v xs₁ t := by
  rcases t with c | (a | i) <;> [rfl; rfl; simp [shiftTermLE, hxs i]]

/-- Formula asserting that the witness `target` represents the interpreted value of term `t`. -/
def representsTerm {sig₁ : RelSignature.{u₁}} {C₁ : Type v₁} {sig₂ : RelSignature.{u₂}}
    {C₂ : Type v₂} (ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂) {α : Type w₁} {β : Type w₂}
    {n m : ℕ} (t : C₂ ⊕ (α ⊕ Fin n)) (target : α ⊕ Fin n) :
    MSO.BoundedFormula sig₁ C₁ α β n m :=
  match t with
  | .inl c => MSO.BoundedFormula.lift α β (ℐ.phiConst c) ![target] Fin.elim0
  | .inr (.inl a) => MSO.BoundedFormula.lift α β ℐ.phiEq ![target, .inl a] Fin.elim0
  | .inr (.inr i) => MSO.BoundedFormula.lift α β ℐ.phiEq ![target, .inr i] Fin.elim0

/-- Auxiliary translation of a relational atom `P(ts)` introducing existential witnesses for
its `k .. arity P - 1` arguments before invoking `ℐ.phiRel P`. -/
def translateRelAux {sig₁ : RelSignature.{u₁}} {C₁ : Type v₁} {sig₂ : RelSignature.{u₂}}
    {C₂ : Type v₂} (ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂) {α : Type w₁} {β : Type w₂}
    {n m : ℕ} (P : sig₂.Pred) (ts : Fin (sig₂.arity P) → C₂ ⊕ (α ⊕ Fin n)) :
    ∀ (k : ℕ), k ≤ sig₂.arity P → MSO.BoundedFormula sig₁ C₁ α β (n + k) m
  | k, hk =>
    if hlt : k < sig₂.arity P then
      .ex ((MSO.BoundedFormula.lift α β ℐ.phiTop ![.inr (Fin.last (n + k))] Fin.elim0).and
        ((ℐ.representsTerm (shiftTermLE (Nat.le_add_right n (k + 1)) (ts ⟨k, hlt⟩))
          (.inr (Fin.last (n + k)))).and
          (ℐ.translateRelAux P ts (k + 1) hlt)))
    else
      MSO.BoundedFormula.lift α β (ℐ.phiRel P)
        (fun i ↦ .inr ⟨n + i.1, by have := i.isLt; omega⟩) Fin.elim0
termination_by k => sig₂.arity P - k

/-- MSO formula asserting that the newly quantified set variable is saturated with respect to the
interpreted equality `phiEq` on the `phiTop`-domain. -/
def setSaturationFormula {sig₁ : RelSignature.{u₁}} {C₁ : Type v₁}
    {sig₂ : RelSignature.{u₂}} {C₂ : Type v₂} (ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂)
    (α : Type w₁) (β : Type w₂) (n m : ℕ) : MSO.BoundedFormula sig₁ C₁ α β n (m + 1) :=
  .all (.all
    (((MSO.BoundedFormula.lift α β ℐ.phiTop ![.inr (Fin.last n).castSucc] Fin.elim0).and
      ((MSO.BoundedFormula.lift α β ℐ.phiTop ![.inr (Fin.last (n + 1))] Fin.elim0).and
      ((MSO.BoundedFormula.lift α β ℐ.phiEq
          ![.inr (Fin.last n).castSucc, .inr (Fin.last (n + 1))] Fin.elim0).and
        (.memSet (.inr (Fin.last m)) (.inr (.inr (Fin.last n).castSucc)))))).imp
      (.memSet (.inr (Fin.last m)) (.inr (.inr (Fin.last (n + 1)))))))

/-- Translate an MSO bounded formula over `(sig₂, C₂)` to `(sig₁, C₁)` along `ℐ`. -/
noncomputable def translateBounded {sig₁ : RelSignature.{u₁}} {C₁ : Type v₁}
    {sig₂ : RelSignature.{u₂}} {C₂ : Type v₂} (ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂)
    {α : Type w₁} {β : Type w₂} :
    ∀ {n m : ℕ}, MSO.BoundedFormula sig₂ C₂ α β n m → MSO.BoundedFormula sig₁ C₁ α β n m
  | _, _, .falsum => .falsum
  | _, _, .equal (.inl c₁) (.inl c₂) =>
    @ite _ (c₁ = c₂) (Classical.propDecidable _) .topForm .falsum
  | _, _, .equal (.inl c) (.inr u) => MSO.BoundedFormula.lift α β (ℐ.phiConst c) ![u] Fin.elim0
  | _, _, .equal (.inr u) (.inl c) => MSO.BoundedFormula.lift α β (ℐ.phiConst c) ![u] Fin.elim0
  | _, _, .equal (.inr u₁) (.inr u₂) => MSO.BoundedFormula.lift α β ℐ.phiEq ![u₁, u₂] Fin.elim0
  | _, _, .rel P ts => ℐ.translateRelAux P ts 0 (Nat.zero_le _)
  | n, _, .top t =>
    .ex ((MSO.BoundedFormula.lift α β ℐ.phiTop ![.inr (Fin.last n)] Fin.elim0).and
      (ℐ.representsTerm (shiftTermLE (Nat.le_succ n) t) (.inr (Fin.last n))))
  | n, _, .memSet X t =>
    .ex ((MSO.BoundedFormula.lift α β ℐ.phiTop ![.inr (Fin.last n)] Fin.elim0).and
      ((ℐ.representsTerm (shiftTermLE (Nat.le_succ n) t) (.inr (Fin.last n))).and
        (.memSet X (.inr (.inr (Fin.last n))))))
  | _, _, .imp φ ψ => (ℐ.translateBounded φ).imp (ℐ.translateBounded ψ)
  | n, _, .all φ =>
    .all ((MSO.BoundedFormula.lift α β ℐ.phiTop ![.inr (Fin.last n)] Fin.elim0).imp
      (ℐ.translateBounded φ))
  | n, m, .allSet φ =>
    .allSet ((ℐ.setSaturationFormula α β n m).imp (ℐ.translateBounded φ))

/-- Translate an MSO sentence over `(sig₂, C₂)` to `(sig₁, C₁)` along `ℐ`. -/
noncomputable def translate {sig₁ : RelSignature.{u₁}} {C₁ : Type v₁}
    {sig₂ : RelSignature.{u₂}} {C₂ : Type v₂} (ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂)
    (Φ : MSO.Sentence sig₂ C₂) : MSO.Sentence sig₁ C₁ :=
  ℐ.translateBounded Φ

/-- Definitional unfolding of `MSOInterpretation.translate`. -/
theorem translate_def {sig₁ : RelSignature.{u₁}} {C₁ : Type v₁} {sig₂ : RelSignature.{u₂}}
    {C₂ : Type v₂} (ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂) (Φ : MSO.Sentence sig₂ C₂) :
    ℐ.translate Φ = ℐ.translateBounded Φ := rfl

section TranslationProofs
variable {sig₁ : RelSignature.{u₁}} {C₁ : Type v₁} {sig₂ : RelSignature.{u₂}} {C₂ : Type v₂}
  {N₁ : Type w₁} {N₂ : Type w₂} {ℐ : MSOInterpretation sig₁ C₁ sig₂ C₂}
  {B : RelInstance sig₁ C₁ N₁} {A : RelInstance sig₂ C₂ N₂}

private theorem phiTop_fin_snoc {n : ℕ} {xs : Fin n → B.domain}
    (hxs : ∀ i, ℐ.phiTop.Realize B Empty.elim ![xs i] Empty.elim Fin.elim0)
    {y : B.domain} (hy : ℐ.phiTop.Realize B Empty.elim ![y] Empty.elim Fin.elim0) :
    ∀ i, ℐ.phiTop.Realize B Empty.elim
      ![Fin.snoc (α := fun _ ↦ B.domain) xs y i] Empty.elim Fin.elim0 :=
  fun i ↦ by induction i using Fin.lastCases <;> [simpa using hy; simpa using hxs _]

private theorem evalTermSum_f_eq (f : ℐ.Dom B → A.domain) {α : Type*} {n : ℕ} (v : α → B.domain)
    (hv : ∀ a, ℐ.phiTop.Realize B Empty.elim ![v a] Empty.elim Fin.elim0) (xs : Fin n → B.domain)
    (hxs : ∀ i, ℐ.phiTop.Realize B Empty.elim ![xs i] Empty.elim Fin.elim0) (u : α ⊕ Fin n)
    (hu : ℐ.phiTop.Realize B Empty.elim ![Sum.elim v xs u] Empty.elim Fin.elim0) :
    (f ⟨Sum.elim v xs u, hu⟩).1 =
      SO.evalTermSum A (fun a ↦ f ⟨v a, hv a⟩) (fun i ↦ f ⟨xs i, hxs i⟩) (.inr u) := by
  rcases u with a | i <;> rfl

private theorem f_fin_snoc (f : ℐ.Dom B → A.domain) {n : ℕ} {xs : Fin n → B.domain}
    (hxs : ∀ i, ℐ.phiTop.Realize B Empty.elim ![xs i] Empty.elim Fin.elim0)
    {y : B.domain} (hy : ℐ.phiTop.Realize B Empty.elim ![y] Empty.elim Fin.elim0) :
    (fun i ↦ f ⟨Fin.snoc (α := fun _ ↦ B.domain) xs y i, phiTop_fin_snoc hxs hy i⟩) =
      Fin.snoc (fun i ↦ f ⟨xs i, hxs i⟩) (f ⟨y, hy⟩) :=
  funext fun i ↦ by induction i using Fin.lastCases <;> simp

private theorem dom_congr {a b : B.domain}
    (ha : ℐ.phiTop.Realize B Empty.elim ![a] Empty.elim Fin.elim0)
    (hb : ℐ.phiTop.Realize B Empty.elim ![b] Empty.elim Fin.elim0) (h : a = b)
    (f : ℐ.Dom B → A.domain) : (f ⟨a, ha⟩).1 = (f ⟨b, hb⟩).1 :=
  congrArg (fun x : ℐ.Dom B ↦ (f x).1) (Subtype.ext h)

private theorem phiTop_sum {α : Type*} {n : ℕ} {v : α → B.domain}
    (hv : ∀ a, ℐ.phiTop.Realize B Empty.elim ![v a] Empty.elim Fin.elim0)
    {xs : Fin n → B.domain}
    (hxs : ∀ i, ℐ.phiTop.Realize B Empty.elim ![xs i] Empty.elim Fin.elim0) (u : α ⊕ Fin n) :
    ℐ.phiTop.Realize B Empty.elim ![Sum.elim v xs u] Empty.elim Fin.elim0 := by
  cases u with | inl a => exact hv a | inr i => exact hxs i

private theorem realize_representsTerm_snoc_last (f : ℐ.Dom B → A.domain)
    (heq : ∀ b₁ b₂, ℐ.phiEq.Realize B Empty.elim ![b₁.1, b₂.1] Empty.elim Fin.elim0 ↔ f b₁ = f b₂)
    (hconst : ∀ (c : C₂) (b),
      (ℐ.phiConst c).Realize B Empty.elim ![b.1] Empty.elim Fin.elim0 ↔ (f b).1 = Sum.inl c)
    {α β : Type*} {n k m : ℕ} (hk : n ≤ n + k) (v : α → B.domain)
    (hv : ∀ a, ℐ.phiTop.Realize B Empty.elim ![v a] Empty.elim Fin.elim0) (xs : Fin n → B.domain)
    (hxs : ∀ i, ℐ.phiTop.Realize B Empty.elim ![xs i] Empty.elim Fin.elim0)
    (xs' : Fin (n + k) → B.domain)
    (hxs' : ∀ i, ℐ.phiTop.Realize B Empty.elim ![xs' i] Empty.elim Fin.elim0)
    (horig : ∀ i : Fin n, xs' (Fin.castLE hk i) = xs i) (y : B.domain)
    (hy : ℐ.phiTop.Realize B Empty.elim ![y] Empty.elim Fin.elim0)
    {V : β → Set B.domain} {Xs : Fin m → Set B.domain} (t : C₂ ⊕ (α ⊕ Fin n)) :
    (ℐ.representsTerm (shiftTermLE (Nat.le_trans hk (Nat.le_succ _)) t)
        (.inr (Fin.last (n + k))) : MSO.BoundedFormula sig₁ C₁ α β (n + k + 1) m).Realize
        B v (Fin.snoc xs' y) V Xs ↔
      (f ⟨y, hy⟩).1 = SO.evalTermSum A (fun a ↦ f ⟨v a, hv a⟩) (fun i ↦ f ⟨xs i, hxs i⟩) t := by
  have hev (i : Fin n) : Fin.snoc (α := fun _ ↦ B.domain) xs' y
      (Fin.castLE (Nat.le_trans hk (Nat.le_succ _)) i) = xs i := by
    rw [(Fin.ext rfl : Fin.castLE (Nat.le_trans hk (Nat.le_succ _)) i =
      (Fin.castLE hk i).castSucc), Fin.snoc_castSucc, horig i]
  rw [← evalTermSum_shiftTermLE A (Nat.le_trans hk (Nat.le_succ _)) _ _
    (fun j ↦ f ⟨Fin.snoc (α := fun _ ↦ B.domain) xs' y j, phiTop_fin_snoc hxs' hy j⟩)
    (fun i ↦ congrArg f (Subtype.ext (hev i))) t]
  rcases t with c | (a | i) <;> dsimp only [representsTerm, shiftTermLE]
  · rw [realize_lift1]; simpa using hconst c ⟨y, hy⟩
  · rw [realize_lift2]; simp only [Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
    rw [heq ⟨y, hy⟩ ⟨v a, hv a⟩]; exact ⟨congrArg Subtype.val, Subtype.ext⟩
  · rw [realize_lift2]; simp only [Sum.elim_inr, Fin.snoc_last]
    rw [heq ⟨y, hy⟩ ⟨_, phiTop_fin_snoc hxs' hy _⟩]; exact ⟨congrArg Subtype.val, Subtype.ext⟩

private theorem realize_setSaturationFormula (f : ℐ.Dom B → A.domain)
    (heq : ∀ b₁ b₂, ℐ.phiEq.Realize B Empty.elim ![b₁.1, b₂.1] Empty.elim Fin.elim0 ↔ f b₁ = f b₂)
    {α β : Type*} {n m : ℕ} {v : α → B.domain} {xs : Fin n → B.domain} {V : β → Set B.domain}
    {Xs : Fin m → Set B.domain} (T : Set B.domain) :
    (ℐ.setSaturationFormula α β n m).Realize B v xs V (Fin.snoc Xs T) ↔
      ∀ x y : ℐ.Dom B, f x = f y → x.1 ∈ T → y.1 ∈ T := by
  simp only [setSaturationFormula, MSO.BoundedFormula.realize_all, MSO.BoundedFormula.realize_imp,
    MSO.BoundedFormula.realize_and, MSO.BoundedFormula.realize_memSet, MSO.evalSet_inr,
    Fin.snoc_last, realize_lift1, realize_lift2, Sum.elim_inr, SO.evalTermSum_inr_inr,
    Fin.snoc_castSucc]
  refine ⟨fun h x y hfxy hxT ↦ ?_, fun h x y ⟨hx, hy, hxy, ⟨d, hd, hdT⟩⟩ ↦
    ⟨y, rfl, h ⟨x, hx⟩ ⟨y, hy⟩ ((heq _ _).mp hxy) ((Subtype.ext hd.symm : x = d) ▸ hdT)⟩⟩
  rcases h x.1 y.1 ⟨x.2, y.2, (heq x y).mpr hfxy, ⟨x.1, rfl, hxT⟩⟩ with ⟨d, hd, hdT⟩
  exact (Subtype.ext hd : d = y.1) ▸ hdT

private theorem realize_translateRelAux (f : ℐ.Dom B → A.domain) (hsurj : Function.Surjective f)
    (heq : ∀ b₁ b₂, ℐ.phiEq.Realize B Empty.elim ![b₁.1, b₂.1] Empty.elim Fin.elim0 ↔ f b₁ = f b₂)
    (hconst : ∀ (c : C₂) (b),
      (ℐ.phiConst c).Realize B Empty.elim ![b.1] Empty.elim Fin.elim0 ↔ (f b).1 = Sum.inl c)
    (hrel : ∀ (P : sig₂.Pred) (bs : Fin (sig₂.arity P) → ℐ.Dom B),
      (ℐ.phiRel P).Realize B Empty.elim (fun i ↦ (bs i).1) Empty.elim Fin.elim0 ↔
        ⟨P, fun i ↦ (f (bs i)).1⟩ ∈ A.facts)
    {α β : Type*} {n m : ℕ} (P : sig₂.Pred) (v : α → B.domain)
    (hv : ∀ a, ℐ.phiTop.Realize B Empty.elim ![v a] Empty.elim Fin.elim0) (xs : Fin n → B.domain)
    (hxs : ∀ i, ℐ.phiTop.Realize B Empty.elim ![xs i] Empty.elim Fin.elim0)
    {V : β → Set B.domain} {Xs : Fin m → Set B.domain}
    (ts : Fin (sig₂.arity P) → C₂ ⊕ (α ⊕ Fin n)) :
    ∀ (d k : ℕ) (_ : d = sig₂.arity P - k) (hk : k ≤ sig₂.arity P) (xs' : Fin (n + k) → B.domain)
      (hxs'_top : ∀ i, ℐ.phiTop.Realize B Empty.elim ![xs' i] Empty.elim Fin.elim0)
      (_ : ∀ i : Fin n, xs' (Fin.castLE (Nat.le_add_right n k) i) = xs i)
      (_ : ∀ (j : Fin k) (hj : j.1 < sig₂.arity P),
        (f ⟨xs' ⟨n + j.1, by omega⟩, hxs'_top _⟩).1 =
          SO.evalTermSum A (fun a ↦ f ⟨v a, hv a⟩) (fun i ↦ f ⟨xs i, hxs i⟩) (ts ⟨j.1, hj⟩)),
      (ℐ.translateRelAux P ts k hk :
        MSO.BoundedFormula sig₁ C₁ α β (n + k) m).Realize B v xs' V Xs ↔
        ⟨P, fun i ↦ SO.evalTermSum A (fun a ↦ f ⟨v a, hv a⟩) (fun i ↦ f ⟨xs i, hxs i⟩)
          (ts i)⟩ ∈ A.facts
  | 0, k, hd, hk, xs', hxs'_top, _, hargs_val => by
    have hkeq : k = sig₂.arity P := by omega
    rw [translateRelAux, dite_eq_right (by omega), realize_lift_empty]
    let bs : Fin (sig₂.arity P) → ℐ.Dom B :=
      fun i ↦ ⟨xs' ⟨n + i.1, by have := i.isLt; omega⟩, hxs'_top _⟩
    have h_eq : (⟨P, fun i ↦ (f (bs i)).1⟩ : RelAtom sig₂ (C₂ ⊕ N₂)) =
        ⟨P, fun i ↦ SO.evalTermSum A (fun a ↦ f ⟨v a, hv a⟩) (fun i ↦ f ⟨xs i, hxs i⟩)
          (ts i)⟩ :=
      MSO.relAtom_eq_of_args fun i ↦ hargs_val ⟨i.1, hkeq ▸ i.2⟩ i.2
    change (ℐ.phiRel P).Realize B Empty.elim (fun i ↦ (bs i).1) Empty.elim Fin.elim0 ↔ _
    rw [hrel P bs, h_eq]
  | d + 1, k, hd, hk, xs', hxs'_top, hxs'_orig, hargs_val => by
    have hlt : k < sig₂.arity P := by omega
    rw [translateRelAux, dite_eq_left hlt]
    simp only [MSO.BoundedFormula.realize_ex, MSO.BoundedFormula.realize_and,
      realize_lift1_snoc_last]
    have hstep (y : B.domain) (hy : ℐ.phiTop.Realize B Empty.elim ![y] Empty.elim Fin.elim0)
        (hy_eq : (f ⟨y, hy⟩).1 =
          SO.evalTermSum A (fun a ↦ f ⟨v a, hv a⟩) (fun i ↦ f ⟨xs i, hxs i⟩) (ts ⟨k, hlt⟩)) :
        (ℐ.translateRelAux P ts (k + 1) hlt :
          MSO.BoundedFormula sig₁ C₁ α β (n + (k + 1)) m).Realize B v (Fin.snoc xs' y) V Xs ↔
          ⟨P, fun i ↦ SO.evalTermSum A (fun a ↦ f ⟨v a, hv a⟩) (fun i ↦ f ⟨xs i, hxs i⟩)
            (ts i)⟩ ∈ A.facts := by
      refine realize_translateRelAux f hsurj heq hconst hrel P v hv xs hxs ts d (k + 1)
        (by omega) hlt (Fin.snoc xs' y) (phiTop_fin_snoc hxs'_top hy) (fun i ↦ by
          rw [(Fin.ext rfl : Fin.castLE (Nat.le_add_right n (k + 1)) i =
            (Fin.castLE (Nat.le_add_right n k) i).castSucc), Fin.snoc_castSucc, hxs'_orig i])
        (fun j hj ↦ ?_)
      by_cases hjk : j.1 < k
      · exact (dom_congr _ _ (by
          rw [(Fin.ext rfl : (⟨n + j.1, by omega⟩ : Fin (n + k + 1)) =
            (⟨n + j.1, by omega⟩ : Fin (n + k)).castSucc), Fin.snoc_castSucc]) f).trans
          (hargs_val ⟨j.1, hjk⟩ hj)
      · have hjk_eq : j.1 = k := by omega
        refine (dom_congr _ _ ?_ f).trans (by simpa [hjk_eq] using hy_eq)
        rw [(Fin.ext (by simp [Fin.last]; omega) :
          (⟨n + j.1, by omega⟩ : Fin (n + k + 1)) = Fin.last (n + k))]
        exact Fin.snoc_last (α := fun _ ↦ B.domain) y xs'
    have hrep := fun y hy ↦ realize_representsTerm_snoc_last f heq hconst (Nat.le_add_right n k)
      (β := β) (m := m) (V := V) (Xs := Xs) v hv xs hxs xs' hxs'_top hxs'_orig y hy
      (ts ⟨k, hlt⟩)
    refine ⟨fun ⟨y, hy, hr, hrec⟩ ↦ (hstep y hy ((hrep y hy).mp hr)).mp hrec, fun hfact ↦ ?_⟩
    obtain ⟨⟨y, hy⟩, hy_f⟩ := hsurj ⟨_, A.mem_domain_of_mem_facts hfact ⟨k, hlt⟩⟩
    exact ⟨y, hy, (hrep y hy).mpr (congrArg Subtype.val hy_f),
      (hstep y hy (congrArg Subtype.val hy_f)).mpr hfact⟩

private theorem image_set_fin_snoc (f : ℐ.Dom B → A.domain) {m : ℕ} (Xs : Fin m → Set B.domain)
    (T : Set B.domain) :
    (fun j ↦ {a : A.domain | ∃ d, ∃ hd : ℐ.phiTop.Realize B Empty.elim ![d] Empty.elim Fin.elim0,
      f ⟨d, hd⟩ = a ∧ d ∈ Fin.snoc (α := fun _ ↦ Set B.domain) Xs T j}) =
      Fin.snoc (α := fun _ ↦ Set A.domain) (fun j ↦ {a : A.domain | ∃ d,
        ∃ hd : ℐ.phiTop.Realize B Empty.elim ![d] Empty.elim Fin.elim0, f ⟨d, hd⟩ = a ∧ d ∈ Xs j})
        {a : A.domain | ∃ d, ∃ hd : ℐ.phiTop.Realize B Empty.elim ![d] Empty.elim Fin.elim0,
          f ⟨d, hd⟩ = a ∧ d ∈ T} := by
  funext j; induction j using Fin.lastCases <;> ext a <;> simp

/-- Fundamental preservation theorem for bounded MSO formulas under
`MSOInterpretation.translateBounded`. -/
theorem realize_translateBounded_iff (f : ℐ.Dom B → A.domain) (hsurj : Function.Surjective f)
    (heq : ∀ b₁ b₂, ℐ.phiEq.Realize B Empty.elim ![b₁.1, b₂.1] Empty.elim Fin.elim0 ↔ f b₁ = f b₂)
    (hconst : ∀ (c : C₂) (b),
      (ℐ.phiConst c).Realize B Empty.elim ![b.1] Empty.elim Fin.elim0 ↔ (f b).1 = Sum.inl c)
    (hrel : ∀ (P : sig₂.Pred) (bs : Fin (sig₂.arity P) → ℐ.Dom B),
      (ℐ.phiRel P).Realize B Empty.elim (fun i ↦ (bs i).1) Empty.elim Fin.elim0 ↔
        ⟨P, fun i ↦ (f (bs i)).1⟩ ∈ A.facts)
    {α : Type w₃} {β : Type w₃} :
    ∀ {n m : ℕ} (φ : MSO.BoundedFormula sig₂ C₂ α β n m) (v : α → B.domain)
      (hv : ∀ a, ℐ.phiTop.Realize B Empty.elim ![v a] Empty.elim Fin.elim0)
      (xs : Fin n → B.domain)
      (hxs : ∀ i, ℐ.phiTop.Realize B Empty.elim ![xs i] Empty.elim Fin.elim0)
      (V : β → Set B.domain) (Xs : Fin m → Set B.domain),
      (ℐ.translateBounded φ).Realize B v xs V Xs ↔
        φ.Realize A (fun a ↦ f ⟨v a, hv a⟩) (fun i ↦ f ⟨xs i, hxs i⟩)
          (fun b ↦ {a : A.domain | ∃ d,
            ∃ hd : ℐ.phiTop.Realize B Empty.elim ![d] Empty.elim Fin.elim0,
            f ⟨d, hd⟩ = a ∧ d ∈ V b})
          (fun j ↦ {a : A.domain | ∃ d,
            ∃ hd : ℐ.phiTop.Realize B Empty.elim ![d] Empty.elim Fin.elim0,
            f ⟨d, hd⟩ = a ∧ d ∈ Xs j})
  | _, _, .falsum, _, _, _, _, _, _ => Iff.rfl
  | _, _, .equal (.inl c₁) (.inl c₂), _, _, _, _, _, _ => by
    simp only [translateBounded, MSO.BoundedFormula.realize_equal, SO.evalTermCarrier_eq_iff,
      SO.evalTermSum_inl]; by_cases hc : c₁ = c₂ <;> simp [hc]
  | _, _, .equal (.inl c) (.inr u), v, hv, xs, hxs, _, _ => by
    have hu := phiTop_sum hv hxs u
    simp only [translateBounded, MSO.BoundedFormula.realize_equal, SO.evalTermCarrier_eq_iff,
      SO.evalTermSum_inl, realize_lift1]
    rw [hconst c ⟨_, hu⟩, evalTermSum_f_eq f v hv xs hxs u hu, eq_comm]
  | _, _, .equal (.inr u) (.inl c), v, hv, xs, hxs, _, _ => by
    have hu := phiTop_sum hv hxs u
    simp only [translateBounded, MSO.BoundedFormula.realize_equal, SO.evalTermCarrier_eq_iff,
      SO.evalTermSum_inl, realize_lift1]
    rw [hconst c ⟨_, hu⟩, evalTermSum_f_eq f v hv xs hxs u hu]
  | _, _, .equal (.inr u₁) (.inr u₂), v, hv, xs, hxs, _, _ => by
    have hu₁ := phiTop_sum hv hxs u₁; have hu₂ := phiTop_sum hv hxs u₂
    simp only [translateBounded, MSO.BoundedFormula.realize_equal, SO.evalTermCarrier_eq_iff,
      realize_lift2]
    rw [heq ⟨_, hu₁⟩ ⟨_, hu₂⟩, ← evalTermSum_f_eq f v hv xs hxs u₁ hu₁,
      ← evalTermSum_f_eq f v hv xs hxs u₂ hu₂]; exact ⟨congrArg Subtype.val, Subtype.ext⟩
  | _, _, .rel P ts, v, hv, xs, hxs, V, Xs => by
    simp only [translateBounded, MSO.BoundedFormula.realize_rel]
    exact realize_translateRelAux f hsurj heq hconst hrel P v hv xs hxs ts
      (sig₂.arity P) 0 (by omega) (Nat.zero_le _) xs hxs (fun _ ↦ rfl) (fun j ↦ j.elim0)
  | n, m, .top t, v, hv, xs, hxs, V, Xs => by
    simp only [translateBounded, MSO.BoundedFormula.realize_ex, MSO.BoundedFormula.realize_and,
      MSO.BoundedFormula.realize_top, realize_lift1_snoc_last]
    have hrep := fun y hy ↦ realize_representsTerm_snoc_last f heq hconst (k := 0) (Nat.le_refl n)
      (β := β) (m := m) (V := V) (Xs := Xs) v hv xs hxs xs hxs (fun _ ↦ rfl) y hy t
    refine ⟨fun ⟨y, hy, hr⟩ ↦ (hrep y hy).mp hr ▸ (f ⟨y, hy⟩).2, fun hmem ↦ ?_⟩
    obtain ⟨⟨y, hy⟩, hyf⟩ := hsurj ⟨_, hmem⟩
    exact ⟨y, hy, (hrep y hy).mpr (congrArg Subtype.val hyf)⟩
  | n, m, .memSet X t, v, hv, xs, hxs, V, Xs => by
    simp only [translateBounded, MSO.BoundedFormula.realize_ex, MSO.BoundedFormula.realize_and,
      MSO.BoundedFormula.realize_memSet, SO.evalTermSum_inr_inr, Fin.snoc_last,
      realize_lift1_snoc_last]
    have hrep := fun y hy ↦ realize_representsTerm_snoc_last f heq hconst (k := 0) (Nat.le_refl n)
      (β := β) (m := m) (V := V) (Xs := Xs) v hv xs hxs xs hxs (fun _ ↦ rfl) y hy t
    refine ⟨fun ⟨y, hy, hr, d, hd, hm⟩ ↦ ⟨f ⟨y, hy⟩, (hrep y hy).mp hr, by
      cases X <;> exact ⟨y, hy, rfl, (Subtype.ext hd.symm : y = d) ▸ hm⟩⟩, fun ⟨a, ha, hm⟩ ↦ ?_⟩
    have hmem : ∃ d, ∃ hd : ℐ.phiTop.Realize B Empty.elim ![d] Empty.elim Fin.elim0,
        f ⟨d, hd⟩ = a ∧ d ∈ MSO.evalSet V Xs X := by cases X <;> exact hm
    rcases hmem with ⟨d, hd, hfd, hd_mem⟩
    exact ⟨d, hd, (hrep d hd).mpr ((congrArg Subtype.val hfd).trans ha), d, rfl, hd_mem⟩
  | _, _, .imp φ ψ, v, hv, xs, hxs, V, Xs =>
    imp_congr (realize_translateBounded_iff f hsurj heq hconst hrel φ v hv xs hxs V Xs)
      (realize_translateBounded_iff f hsurj heq hconst hrel ψ v hv xs hxs V Xs)
  | _, _, .all φ, v, hv, xs, hxs, V, Xs => by
    simp only [translateBounded, MSO.BoundedFormula.realize_all,
      MSO.BoundedFormula.realize_imp, realize_lift1_snoc_last]
    have hih := fun y hy ↦ realize_translateBounded_iff f hsurj heq hconst hrel φ v hv
      (Fin.snoc xs y) (phiTop_fin_snoc hxs hy) V Xs
    refine ⟨fun h a ↦ ?_, fun h y hy ↦ ?_⟩
    · obtain ⟨⟨y, hy⟩, rfl⟩ := hsurj a; simpa [f_fin_snoc f hxs hy] using (hih y hy).mp (h y hy)
    · have ha := h (f ⟨y, hy⟩); rw [← f_fin_snoc f hxs hy] at ha; exact (hih y hy).mpr ha
  | _, _, .allSet φ, v, hv, xs, hxs, V, Xs => by
    simp only [translateBounded, MSO.BoundedFormula.realize_allSet,
      MSO.BoundedFormula.realize_imp]
    refine ⟨fun h S ↦ ?_, fun h T _ ↦ ?_⟩
    · let T : Set B.domain :=
        {d | ∃ hd : ℐ.phiTop.Realize B Empty.elim ![d] Empty.elim Fin.elim0, f ⟨d, hd⟩ ∈ S}
      have hih := (realize_translateBounded_iff f hsurj heq hconst hrel φ v hv xs hxs V
        (Fin.snoc Xs T)).mp (h T ((realize_setSaturationFormula f heq T).mpr
          fun _ y hxy ⟨_, hxS⟩ ↦ ⟨y.2, hxy ▸ hxS⟩))
      have hTS : {a : A.domain | ∃ d,
          ∃ hd : ℐ.phiTop.Realize B Empty.elim ![d] Empty.elim Fin.elim0,
          f ⟨d, hd⟩ = a ∧ d ∈ T} = S := by
        ext a; exact ⟨fun ⟨_, _, hfd, _, hS⟩ ↦ hfd ▸ hS, fun ha ↦ by
          obtain ⟨⟨d, hd⟩, hfd⟩ := hsurj a; exact ⟨d, hd, hfd, hd, hfd.symm ▸ ha⟩⟩
      rwa [image_set_fin_snoc f Xs T, hTS] at hih
    · have hS := h {a : A.domain | ∃ d,
        ∃ hd : ℐ.phiTop.Realize B Empty.elim ![d] Empty.elim Fin.elim0,
        f ⟨d, hd⟩ = a ∧ d ∈ T}
      rw [← image_set_fin_snoc f Xs T] at hS
      exact (realize_translateBounded_iff f hsurj heq hconst hrel φ v hv xs hxs V
        (Fin.snoc Xs T)).mpr hS

/-- Fundamental theorem of MSO interpretations: if `ℐ.RealizesMap B A`, then for every closed MSO
sentence `Φ` over `(sig₂, C₂)`, `B ⊨ ℐ.translate Φ ↔ A ⊨ Φ`. -/
theorem models_translate_iff (hreal : ℐ.RealizesMap B A) (Φ : MSO.Sentence sig₂ C₂) :
    (ℐ.translate Φ).Models B ↔ Φ.Models A := by
  rcases hreal with ⟨f, hsurj, heq, hconst, hrel⟩
  rw [MSO.Sentence.models_iff, MSO.Sentence.models_iff, translate_def]
  convert realize_translateBounded_iff f hsurj heq hconst hrel Φ Empty.elim (fun a ↦ a.elim)
    Fin.elim0 (fun i ↦ i.elim0) (fun b ↦ b.elim) Fin.elim0

end TranslationProofs

end MSOInterpretation

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- MSO sentence asserting the existence of two distinct elements `x, y` such that `y` lies in
every `S`-closed set containing `x`. -/
def chainHasReachablePairMSO : MSO.Sentence chainSig Empty :=
  ((MSO.BoundedFormula.equal (.inr (.inr 0)) (.inr (.inr 1))).not.and
    (((MSO.BoundedFormula.memSet (.inr 0) (.inr (.inr 0))).and
      (((MSO.BoundedFormula.memSet (.inr 0) (.inr (.inr 2))).and
        (.rel () ![.inr (.inr 2), .inr (.inr 3)])).imp
        (.memSet (.inr 0) (.inr (.inr 3)))).all.all).imp
      (.memSet (.inr 0) (.inr (.inr 1)))).allSet).ex.ex

/-- `chainInstance` satisfies `chainHasReachablePairMSO` (witnessed by `0` and `1`). -/
theorem chainInstance_models_chainHasReachablePairMSO :
    chainHasReachablePairMSO.Models chainInstance := by
  simp only [chainHasReachablePairMSO, MSO.Sentence.models_iff, MSO.BoundedFormula.realize_ex,
    MSO.BoundedFormula.realize_and, MSO.BoundedFormula.realize_not,
    MSO.BoundedFormula.realize_equal, SO.evalTermCarrier_eq_iff, SO.evalTermSum_inr_inr,
    MSO.BoundedFormula.realize_allSet, MSO.BoundedFormula.realize_imp,
    MSO.BoundedFormula.realize_all, MSO.BoundedFormula.realize_memSet_inr_inr, MSO.evalSet_inr]
  let d0 : chainInstance.domain := ⟨Sum.inr 0, sum_inr_mem_chainInstance_domain 0⟩
  let d1 : chainInstance.domain := ⟨Sum.inr 1, sum_inr_mem_chainInstance_domain 1⟩
  let xs1 : Fin 1 → chainInstance.domain := Fin.snoc Fin.elim0 d0
  let xs2 : Fin 2 → chainInstance.domain := Fin.snoc xs1 d1
  have h0 : xs2 0 = d0 := by
    dsimp only [xs2, xs1]
    rw [show (0 : Fin 2) = Fin.castSucc 0 from Fin.ext rfl,
      Fin.snoc_castSucc (α := fun _ ↦ chainInstance.domain)]
    exact Fin.snoc_last (α := fun _ ↦ chainInstance.domain) d0 Fin.elim0
  have h1 : xs2 1 = d1 := by
    dsimp only [xs2]
    exact Fin.snoc_last (α := fun _ ↦ chainInstance.domain) d1 xs1
  refine ⟨d0, d1, ?_, fun X ⟨hx, hstep⟩ ↦ ?_⟩
  · change ¬ (xs2 0).1 = (xs2 1).1
    rw [h0, h1]; intro h; cases h
  · have hres := hstep d0 d1
    dsimp only [MSO.BoundedFormula.Realize] at hres
    let xs3 : Fin 3 → chainInstance.domain := Fin.snoc xs2 d0
    let xs4 : Fin 4 → chainInstance.domain := Fin.snoc xs3 d1
    have h2 : xs4 2 = d0 := by
      dsimp only [xs4, xs3]
      rw [show (2 : Fin 4) = Fin.castSucc 2 from Fin.ext rfl,
        Fin.snoc_castSucc (α := fun _ ↦ chainInstance.domain)]
      rw [show (2 : Fin 3) = Fin.last 2 from Fin.ext rfl,
        Fin.snoc_last (α := fun _ ↦ chainInstance.domain)]
    have h3 : xs4 3 = d1 := by
      dsimp only [xs4]
      exact Fin.snoc_last (α := fun _ ↦ chainInstance.domain) d1 xs3
    have hfact : ⟨(), fun i ↦ SO.evalTermSum chainInstance Empty.elim xs4
        ((![.inr (.inr 2), .inr (.inr 3)] : Fin 2 → Empty ⊕ (Empty ⊕ Fin 4)) i)⟩ ∈
        chainInstance.facts := ⟨0, by
      ext1; · rfl
      · exact heq_of_eq (funext fun i ↦ by
          fin_cases i
          · change (xs4 2).1 = _; rw [h2]; rfl
          · change (xs4 3).1 = _; rw [h3]; rfl)⟩
    have hx0 : d0 ∈ Fin.snoc (α := fun _ ↦ Set chainInstance.domain) Fin.elim0 X 0 := by
      have hx' : xs2 0 ∈ Fin.snoc (α := fun _ ↦ Set chainInstance.domain) Fin.elim0 X 0 := hx
      rwa [h0] at hx'
    have hx2 : xs4 2 ∈ Fin.snoc (α := fun _ ↦ Set chainInstance.domain) Fin.elim0 X 0 := by
      rw [h2]; exact hx0
    have h1x : xs4 3 ∈ Fin.snoc (α := fun _ ↦ Set chainInstance.domain) Fin.elim0 X 0 :=
      hres ⟨hx2, hfact⟩
    rw [h3] at h1x
    change xs2 1 ∈ Fin.snoc (α := fun _ ↦ Set chainInstance.domain) Fin.elim0 X 0
    rwa [h1]

/-- The empty instance over `(chainSig, Empty)` does not satisfy `chainHasReachablePairMSO`. -/
theorem empty_not_models_chainHasReachablePairMSO :
    ¬ chainHasReachablePairMSO.Models (∅ : RelInstance chainSig Empty Empty) := by
  simp only [chainHasReachablePairMSO, MSO.Sentence.models_iff, MSO.BoundedFormula.realize_ex]
  rintro ⟨x, _⟩; exact x.2

/-- Non-vacuity witness for `IsMSOInterpretableIn`: `chainInstance` is MSO-interpretable in
itself. -/
theorem chainInstance_isMSOInterpretableIn_self :
    IsMSOInterpretableIn chainInstance chainInstance :=
  IsMSOInterpretableIn.refl chainInstance

/-- `chainInstance` satisfies the translation of `chainHasReachablePairMSO` along
`MSOInterpretation.id`. -/
theorem chainInstance_models_id_translate_chainHasReachablePairMSO :
    ((MSOInterpretation.id chainSig Empty).translate chainHasReachablePairMSO).Models
      chainInstance :=
  (MSOInterpretation.models_translate_iff (MSOInterpretation.id_realizesMap chainInstance)
    chainHasReachablePairMSO).mpr chainInstance_models_chainHasReachablePairMSO

end Witnesses

end RelModelTheory
