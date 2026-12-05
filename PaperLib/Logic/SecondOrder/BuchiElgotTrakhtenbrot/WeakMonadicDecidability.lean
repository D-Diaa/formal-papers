module

public import PaperLib.Logic.SecondOrder.BuchiElgotTrakhtenbrot.WordMSOAutomata
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Computability.NFA
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Tauto

/-!
# Weak Monadic Second-Order Logic of One Successor (WS1S) and Automata Decidability

This module formalizes Weak Monadic Second-Order Logic of One Successor (`WS1S`), proves
automata-closure regularity of all `WS1S`-definable valuation languages via computable finite
automata with Boolean operations, projection, and trailing-zero saturation, and establishes
computable decidability of both `WS1S` sentences and `WordMSO` satisfiability over finite
alphabets under standard Lean axioms.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.ws1sDecide`:
  computable decision procedure for closed `WS1S` sentences.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.wordMSOSatDecide`:
  computable satisfiability decision procedure for closed `WordMSO` sentences over finite alphabets.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.weakS1S_decidable_automataClosure`:
  combined theorem bundling `WS1S` decidability, automata-closure regularity of `WS1S` valuation
  languages, and computable decidability of `WordMSO` satisfiability.
-/

public section

universe u

open scoped Computability

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

/-! ## Section 1: Syntax and Semantics of WS1S -/

/-- Formulas of Weak Monadic Second-Order Logic of One Successor (`WS1S`), with `n` first-order
variables ranging over `ℕ` and `m` weak second-order variables ranging over finite sets
`Finset ℕ`. -/
inductive WS1SFormula : ℕ → ℕ → Type
  | lt {n m : ℕ} (i j : Fin n) : WS1SFormula n m
  | eq {n m : ℕ} (i j : Fin n) : WS1SFormula n m
  | succ {n m : ℕ} (i j : Fin n) : WS1SFormula n m
  | zero {n m : ℕ} (i : Fin n) : WS1SFormula n m
  | mem {n m : ℕ} (i : Fin n) (X : Fin m) : WS1SFormula n m
  | bot {n m : ℕ} : WS1SFormula n m
  | imp {n m : ℕ} (φ ψ : WS1SFormula n m) : WS1SFormula n m
  | exFO {n m : ℕ} (φ : WS1SFormula (n + 1) m) : WS1SFormula n m
  | exSO {n m : ℕ} (φ : WS1SFormula n (m + 1)) : WS1SFormula n m

namespace WS1SFormula

/-- Negation `¬φ`. -/
def not {n m : ℕ} (φ : WS1SFormula n m) : WS1SFormula n m := .imp φ .bot

/-- Truth `⊤`. -/
def top {n m : ℕ} : WS1SFormula n m := not .bot

/-- Disjunction `φ ∨ ψ`. -/
def or {n m : ℕ} (φ ψ : WS1SFormula n m) : WS1SFormula n m := .imp (not φ) ψ

/-- Conjunction `φ ∧ ψ`. -/
def and {n m : ℕ} (φ ψ : WS1SFormula n m) : WS1SFormula n m := not (.imp φ (not ψ))

/-- Bi-implication `φ ↔ ψ`. -/
def iff {n m : ℕ} (φ ψ : WS1SFormula n m) : WS1SFormula n m := and (.imp φ ψ) (.imp ψ φ)

/-- Universal first-order quantifier `∀ x : ℕ, φ`. -/
def allFO {n m : ℕ} (φ : WS1SFormula (n + 1) m) : WS1SFormula n m := not (.exFO (not φ))

/-- Universal weak second-order quantifier `∀ X : Finset ℕ, φ`. -/
def allSO {n m : ℕ} (φ : WS1SFormula n (m + 1)) : WS1SFormula n m := not (.exSO (not φ))

/-- Satisfaction of a `WS1S` formula under first-order valuation `ρv : Fin n → ℕ` and weak
second-order valuation `ρs : Fin m → Finset ℕ`. -/
def Sat : ∀ {n m : ℕ}, (Fin n → ℕ) → (Fin m → Finset ℕ) → WS1SFormula n m → Prop
  | _, _, ρv, _, .lt i j => ρv i < ρv j
  | _, _, ρv, _, .eq i j => ρv i = ρv j
  | _, _, ρv, _, .succ i j => ρv j = ρv i + 1
  | _, _, ρv, _, .zero i => ρv i = 0
  | _, _, ρv, ρs, .mem i X => ρv i ∈ ρs X
  | _, _, _, _, .bot => False
  | _, _, ρv, ρs, .imp φ ψ => Sat ρv ρs φ → Sat ρv ρs ψ
  | _, _, ρv, ρs, .exFO φ => ∃ p : ℕ, Sat (Fin.cons p ρv) ρs φ
  | _, _, ρv, ρs, .exSO φ => ∃ S : Finset ℕ, Sat ρv (Fin.cons S ρs) φ

section SimpLemmas
variable {n m : ℕ} (ρv : Fin n → ℕ) (ρs : Fin m → Finset ℕ)
@[simp] theorem sat_lt (i j) : Sat ρv ρs (.lt i j) ↔ ρv i < ρv j := Iff.rfl

@[simp] theorem sat_eq (i j) : Sat ρv ρs (.eq i j) ↔ ρv i = ρv j := Iff.rfl

@[simp] theorem sat_succ (i j) : Sat ρv ρs (.succ i j) ↔ ρv j = ρv i + 1 := Iff.rfl

@[simp] theorem sat_zero (i) : Sat ρv ρs (.zero i) ↔ ρv i = 0 := Iff.rfl

@[simp] theorem sat_mem (i X) : Sat ρv ρs (.mem i X) ↔ ρv i ∈ ρs X := Iff.rfl

@[simp] theorem sat_bot : Sat ρv ρs .bot ↔ False := Iff.rfl

@[simp] theorem sat_imp (φ ψ : WS1SFormula n m) :
    Sat ρv ρs (.imp φ ψ) ↔ (Sat ρv ρs φ → Sat ρv ρs ψ) := Iff.rfl

@[simp] theorem sat_exFO (φ : WS1SFormula (n + 1) m) :
    Sat ρv ρs (.exFO φ) ↔ ∃ p : ℕ, Sat (Fin.cons p ρv) ρs φ := Iff.rfl

@[simp] theorem sat_exSO (φ : WS1SFormula n (m + 1)) :
    Sat ρv ρs (.exSO φ) ↔ ∃ S : Finset ℕ, Sat ρv (Fin.cons S ρs) φ := Iff.rfl

@[simp] theorem sat_not (φ : WS1SFormula n m) : Sat ρv ρs (not φ) ↔ ¬Sat ρv ρs φ := Iff.rfl

@[simp] theorem sat_top : Sat ρv ρs top ↔ True := by simp [top]

@[simp] theorem sat_or (φ ψ : WS1SFormula n m) :
    Sat ρv ρs (or φ ψ) ↔ (Sat ρv ρs φ ∨ Sat ρv ρs ψ) := by simp [or]; tauto

@[simp] theorem sat_and (φ ψ : WS1SFormula n m) :
    Sat ρv ρs (and φ ψ) ↔ (Sat ρv ρs φ ∧ Sat ρv ρs ψ) := by simp [and]

@[simp] theorem sat_iff (φ ψ : WS1SFormula n m) :
    Sat ρv ρs (iff φ ψ) ↔ (Sat ρv ρs φ ↔ Sat ρv ρs ψ) := by simp [iff]; tauto

@[simp] theorem sat_allFO (φ : WS1SFormula (n + 1) m) :
    Sat ρv ρs (allFO φ) ↔ ∀ p : ℕ, Sat (Fin.cons p ρv) ρs φ := by simp [allFO]

@[simp] theorem sat_allSO (φ : WS1SFormula n (m + 1)) :
    Sat ρv ρs (allSO φ) ↔ ∀ S : Finset ℕ, Sat ρv (Fin.cons S ρs) φ := by simp [allSO]
end SimpLemmas

end WS1SFormula

/-- Bit-vector column alphabet encoding `n` first-order and `m` weak second-order variables. -/
abbrev WS1SCol (n m : ℕ) : Type := (Fin n → Bool) × (Fin m → Bool)

/-- A finite bit-vector word `w : List (WS1SCol n m)` encodes a valuation `(ρv, ρs)` if all
variable values and finite-set elements lie below `w.length` and every column matches indicator
bits for `ρv` and `ρs`. -/
def WS1SFormula.Encodes {n m : ℕ} (w : List (WS1SCol n m)) (ρv : Fin n → ℕ)
    (ρs : Fin m → Finset ℕ) : Prop :=
  (∀ i : Fin n, ρv i < w.length) ∧
  (∀ X : Fin m, ∀ p ∈ ρs X, p < w.length) ∧
  (∀ (k : ℕ) (hk : k < w.length) (i : Fin n), (w[k]'hk).1 i = decide (ρv i = k)) ∧
  (∀ (k : ℕ) (hk : k < w.length) (X : Fin m), (w[k]'hk).2 X = decide (k ∈ ρs X))

theorem WS1SFormula.encodes_def {n m : ℕ} (w : List (WS1SCol n m)) (ρv : Fin n → ℕ)
    (ρs : Fin m → Finset ℕ) :
    WS1SFormula.Encodes w ρv ρs ↔
      (∀ i : Fin n, ρv i < w.length) ∧
      (∀ X : Fin m, ∀ p ∈ ρs X, p < w.length) ∧
      (∀ (k : ℕ) (hk : k < w.length) (i : Fin n), (w[k]'hk).1 i = decide (ρv i = k)) ∧
      (∀ (k : ℕ) (hk : k < w.length) (X : Fin m), (w[k]'hk).2 X = decide (k ∈ ρs X)) := Iff.rfl

/-- Language of bit-vector encodings of valuations satisfying a `WS1S` formula. -/
def WS1SFormula.lang {n m : ℕ} (φ : WS1SFormula n m) : Language (WS1SCol n m) :=
  {w : List (WS1SCol n m) | ∃ ρv ρs, WS1SFormula.Encodes w ρv ρs ∧ φ.Sat ρv ρs}

@[simp] theorem WS1SFormula.mem_lang {n m : ℕ} (φ : WS1SFormula n m) (w : List (WS1SCol n m)) :
    w ∈ φ.lang ↔ ∃ ρv ρs, WS1SFormula.Encodes w ρv ρs ∧ φ.Sat ρv ρs := Iff.rfl

/-! ## Section 2: Computable Finite Automata Combinators and Bounded Emptiness -/

private def allPredDFA {α : Type u} (P : α → Bool) : DFA α Bool :=
  ⟨fun b c => b && P c, true, {b | b = true}⟩

private lemma allPredDFA_accepts {α : Type u} (P : α → Bool) (w : List α) :
    w ∈ (allPredDFA P).accepts ↔ ∀ c ∈ w, P c = true := by
  have hev : ∀ (u : List α) (b : Bool),
      (allPredDFA P).evalFrom b u = true ↔ b = true ∧ ∀ c ∈ u, P c = true := fun u => by
    induction u with
    | nil => intro b; simp
    | cons _ _ ih => intro b; rw [DFA.evalFrom_cons, ih]; simp [allPredDFA]; tauto
  change (allPredDFA P).evalFrom true w = true ↔ _; simp [hev]

private def binDFA {α : Type u} {σ₁ σ₂ : Type} (op : Bool → Bool → Bool) (M₁ : DFA α σ₁)
    (M₂ : DFA α σ₂) (a₁ : σ₁ → Bool) (a₂ : σ₂ → Bool) : DFA α (σ₁ × σ₂) :=
  ⟨fun s a => (M₁.step s.1 a, M₂.step s.2 a), (M₁.start, M₂.start),
    {s | op (a₁ s.1) (a₂ s.2) = true}⟩

private lemma binDFA_accepts {α : Type u} {σ₁ σ₂ : Type} (op : Bool → Bool → Bool) (M₁ : DFA α σ₁)
    (M₂ : DFA α σ₂) (a₁ : σ₁ → Bool) (a₂ : σ₂ → Bool) (w : List α) :
    w ∈ (binDFA op M₁ M₂ a₁ a₂).accepts ↔ op (a₁ (M₁.eval w)) (a₂ (M₂.eval w)) = true := by
  have hev : ∀ (u : List α) (s₁ : σ₁) (s₂ : σ₂),
      (binDFA op M₁ M₂ a₁ a₂).evalFrom (s₁, s₂) u = (M₁.evalFrom s₁ u, M₂.evalFrom s₂ u) :=
    fun u => by
      induction u with
      | nil => intros; rfl
      | cons _ _ ih => intro _ _; simp only [DFA.evalFrom_cons, binDFA] at ih ⊢; exact ih _ _
  change op (a₁ ((binDFA op M₁ M₂ a₁ a₂).evalFrom (M₁.start, M₂.start) w).1)
    (a₂ ((binDFA op M₁ M₂ a₁ a₂).evalFrom (M₁.start, M₂.start) w).2) = true ↔ _
  rw [hev]; rfl

private def projDFA {α : Type u} {β : Type*} {σ : Type} [Fintype α] [DecidableEq β]
    [DecidableEq σ] (f : α → β) (M : DFA α σ) (acc : σ → Bool) : DFA β (Finset σ) :=
  ⟨fun S b => S.biUnion fun s =>
      ((Finset.univ : Finset α).filter fun a => decide (f a = b)).image (M.step s),
    {M.start}, {S | decide (S.filter fun s => acc s = true).Nonempty = true}⟩

private lemma projDFA_accepts {α : Type u} {β : Type*} {σ : Type} [Fintype α] [DecidableEq β]
    [DecidableEq σ] (f : α → β) (M : DFA α σ) (acc : σ → Bool)
    (hacc : M.accept = {s | acc s = true}) (y : List β) :
    y ∈ (projDFA f M acc).accepts ↔ ∃ x : List α, x.map f = y ∧ x ∈ M.accepts := by
  have hev : ∀ (y : List β) (S : Finset σ) (t : σ),
      t ∈ (projDFA f M acc).evalFrom S y ↔
        ∃ s ∈ S, ∃ x : List α, x.map f = y ∧ M.evalFrom s x = t := fun y => by
    induction y with
    | nil =>
      intro S t; simp only [List.map_eq_nil_iff]
      exact ⟨fun h => ⟨t, h, [], rfl, rfl⟩, fun ⟨s, hs, _, rfl, h⟩ => h ▸ hs⟩
    | cons b y' ih =>
      intro S t; rw [DFA.evalFrom_cons, ih]; constructor
      · rintro ⟨s', hs', x', rfl, rfl⟩
        simp only [projDFA, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq] at hs'
        obtain ⟨s, hs, a, ha, rfl⟩ := hs'; exact ⟨s, hs, a :: x', by simp [ha], rfl⟩
      · rintro ⟨s, hs, x, hx, rfl⟩; cases x with | nil => simp at hx | cons a x' =>
        simp only [List.map_cons, List.cons.injEq] at hx
        refine ⟨M.step s a, ?_, x', hx.2, rfl⟩
        simp only [projDFA, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq]; exact ⟨s, hs, a, hx.1, rfl⟩
  change decide (((projDFA f M acc).evalFrom {M.start} y).filter fun s => acc s = true).Nonempty
    = true ↔ _
  rw [decide_eq_true_eq, Finset.filter_nonempty_iff]; constructor
  · rintro ⟨t, htS, ht⟩; obtain ⟨s, hs, x, hx, rfl⟩ := (hev y {M.start} t).mp htS
    obtain rfl : s = M.start := Finset.mem_singleton.mp hs
    refine ⟨x, hx, ?_⟩; change M.eval x ∈ M.accept; rw [hacc]; exact ht
  · rintro ⟨x, hx, ht⟩
    refine ⟨M.eval x, (hev y {M.start} _).mpr ⟨M.start, Finset.mem_singleton_self _, x, hx, rfl⟩,
      ?_⟩
    change M.eval x ∈ M.accept at ht; rw [hacc] at ht; exact ht

private def saturateDFA {α : Type u} {σ : Type} [Fintype σ] (z : α) (M : DFA α σ) (acc : σ → Bool) :
    DFA α σ :=
  ⟨M.step, M.start,
    {q | (List.range (Fintype.card σ + 1)).any (fun k => acc ((fun s => M.step s z)^[k] q)) = true}⟩

private lemma evalFrom_replicate {α : Type u} {σ : Type} (M : DFA α σ) (z : α) (q : σ) (k : ℕ) :
    M.evalFrom q (List.replicate k z) = (fun s => M.step s z)^[k] q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, DFA.evalFrom_cons, ih, Function.iterate_succ_apply]

private lemma iterate_exists_lt_card {σ : Type} [Fintype σ] (f : σ → σ) (q : σ) (k : ℕ) :
    ∃ k' ≤ Fintype.card σ, f^[k'] q = f^[k] q := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hle : k ≤ Fintype.card σ
    · exact ⟨k, hle, rfl⟩
    · have hlt : Fintype.card σ < Fintype.card (Fin (Fintype.card σ + 1)) := by simp
      obtain ⟨i, j, hne, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (Fintype.card σ + 1) => f^[r.1] q) hlt
      wlog hij : i.1 < j.1 generalizing i j
      · exact this j i hne.symm heq.symm
          (lt_of_le_of_ne (Nat.le_of_not_lt hij) (Fin.val_ne_of_ne hne.symm))
      have hsub : k - (j.1 - i.1) < k := by omega
      obtain ⟨k', hk', hfk'⟩ := ih (k - (j.1 - i.1)) hsub
      refine ⟨k', hk', hfk'.trans ?_⟩
      have hsplit : k = (k - j.1) + j.1 := by omega
      have hsplit' : k - (j.1 - i.1) = (k - j.1) + i.1 := by omega
      conv_lhs => rw [hsplit']
      conv_rhs => rw [hsplit]
      rw [Function.iterate_add_apply, Function.iterate_add_apply, heq]

private lemma dfa_eval_append {α : Type u} {σ : Type} (M : DFA α σ) (u v : List α) :
    M.eval (u ++ v) = M.evalFrom (M.eval u) v := by
  have h : ∀ (q : σ) (u : List α), M.evalFrom q (u ++ v) = M.evalFrom (M.evalFrom q u) v := by
    intro q u; induction u generalizing q with
    | nil => rfl
    | cons a u ih => simp only [List.cons_append, DFA.evalFrom_cons]; exact ih _
  exact h M.start u

private lemma saturateDFA_accepts {α : Type u} {σ : Type} [Fintype σ] (z : α) (M : DFA α σ)
    (acc : σ → Bool) (hacc : M.accept = {s | acc s = true}) (w : List α) :
    w ∈ (saturateDFA z M acc).accepts ↔ ∃ k : ℕ, w ++ List.replicate k z ∈ M.accepts := by
  have hev : ∀ (u : List α) (q : σ), (saturateDFA z M acc).evalFrom q u = M.evalFrom q u :=
    fun u => by induction u with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
  change (List.range (Fintype.card σ + 1)).any
    (fun k => acc ((fun s => M.step s z)^[k] ((saturateDFA z M acc).evalFrom M.start w))) = true ↔ _
  rw [hev, List.any_eq_true]
  simp only [List.mem_range, DFA.mem_accepts, hacc, Set.mem_ofPred_eq, dfa_eval_append,
    evalFrom_replicate]
  constructor
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨k', hk', hfk'⟩ := iterate_exists_lt_card (fun s => M.step s z) (M.eval w) k
    exact ⟨k', Nat.lt_succ_of_le hk', hfk'.symm ▸ hk⟩

private structure CompDFA (α : Type u) where
  σ : Type
  dfa : DFA α σ
  fin : Fintype σ
  dec : DecidableEq σ
  acc : σ → Bool
  acc_eq : dfa.accept = {s | acc s = true}

private lemma CompDFA.mem_accepts {α : Type u} (M : CompDFA α) (w : List α) :
    w ∈ M.dfa.accepts ↔ M.acc (M.dfa.eval w) = true := by
  change M.dfa.eval w ∈ M.dfa.accept ↔ _; rw [M.acc_eq]; rfl

private def compPred {α : Type u} (P : α → Bool) : CompDFA α :=
  ⟨Bool, allPredDFA P, inferInstance, inferInstance, id, rfl⟩

private lemma compPred_accepts {α : Type u} (P : α → Bool) (w : List α) :
    w ∈ (compPred P).dfa.accepts ↔ ∀ c ∈ w, P c = true := allPredDFA_accepts P w

private def compBot {α : Type u} : CompDFA α :=
  ⟨Unit, ⟨fun _ _ => (), (), {s | (fun _ : Unit => false) s = true}⟩,
    inferInstance, inferInstance, fun _ => false, rfl⟩

private lemma compBot_accepts {α : Type u} (w : List α) :
    w ∈ (compBot : CompDFA α).dfa.accepts ↔ False := by
  change (false = true) ↔ False; simp

private def compBin {α : Type u} (op : Bool → Bool → Bool) (M₁ M₂ : CompDFA α) : CompDFA α :=
  let _ := M₁.fin; let _ := M₂.fin; let _ := M₁.dec; let _ := M₂.dec
  ⟨M₁.σ × M₂.σ, binDFA op M₁.dfa M₂.dfa M₁.acc M₂.acc, inferInstance, inferInstance,
    fun s => op (M₁.acc s.1) (M₂.acc s.2), rfl⟩

private lemma compAnd_accepts {α : Type u} (M₁ M₂ : CompDFA α) (w : List α) :
    w ∈ (compBin (· && ·) M₁ M₂).dfa.accepts ↔ w ∈ M₁.dfa.accepts ∧ w ∈ M₂.dfa.accepts := by
  change w ∈ (binDFA (· && ·) M₁.dfa M₂.dfa M₁.acc M₂.acc).accepts ↔ _
  rw [binDFA_accepts, CompDFA.mem_accepts, CompDFA.mem_accepts]; simp

private lemma compImp_accepts {α : Type u} (M₁ M₂ : CompDFA α) (w : List α) :
    w ∈ (compBin (fun a b => !a || b) M₁ M₂).dfa.accepts ↔
      (w ∈ M₁.dfa.accepts → w ∈ M₂.dfa.accepts) := by
  change w ∈ (binDFA (fun a b => !a || b) M₁.dfa M₂.dfa M₁.acc M₂.acc).accepts ↔ _
  rw [binDFA_accepts, CompDFA.mem_accepts, CompDFA.mem_accepts]
  cases M₁.acc (M₁.dfa.eval w) <;> cases M₂.acc (M₂.dfa.eval w) <;> simp

private def compProj {α : Type u} {β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (M : CompDFA α) : CompDFA β :=
  let _ := M.fin; let _ := M.dec
  ⟨Finset M.σ, projDFA f M.dfa M.acc, inferInstance, inferInstance,
    fun S => decide (S.filter fun s => M.acc s = true).Nonempty, rfl⟩

private lemma compProj_accepts {α : Type u} {β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (M : CompDFA α) (y : List β) :
    y ∈ (compProj f M).dfa.accepts ↔ ∃ x : List α, x.map f = y ∧ x ∈ M.dfa.accepts := by
  let _ := M.fin; let _ := M.dec
  exact projDFA_accepts f M.dfa M.acc M.acc_eq y

private def compSaturate {α : Type u} (z : α) (M : CompDFA α) : CompDFA α :=
  let _ := M.fin
  ⟨M.σ, saturateDFA z M.dfa M.acc, M.fin, M.dec,
    fun q => (List.range (Fintype.card M.σ + 1)).any fun k =>
      M.acc ((fun s => M.dfa.step s z)^[k] q),
    rfl⟩

private lemma compSaturate_accepts {α : Type u} (z : α) (M : CompDFA α) (w : List α) :
    w ∈ (compSaturate z M).dfa.accepts ↔ ∃ k : ℕ, w ++ List.replicate k z ∈ M.dfa.accepts := by
  let _ := M.fin
  exact saturateDFA_accepts z M.dfa M.acc M.acc_eq w

private def dfaReachStep {α : Type u} [Fintype α] (M : CompDFA α) (S : Finset M.σ) : Finset M.σ :=
  let _ := M.dec
  S ∪ S.biUnion fun s => (Finset.univ : Finset α).image (M.dfa.step s)

private def dfaNonemptyBool {α : Type u} [Fintype α] (M : CompDFA α) : Bool :=
  let _ := M.fin; let _ := M.dec
  decide ((((dfaReachStep M)^[Fintype.card M.σ] {M.dfa.start}).filter
    fun s => M.acc s = true).Nonempty)

private lemma mem_dfaReachStep_iter {α : Type u} [Fintype α] (M : CompDFA α) (k : ℕ) (s : M.σ) :
    let _ := M.dec
    s ∈ (dfaReachStep M)^[k] {M.dfa.start} ↔
      ∃ w : List α, w.length ≤ k ∧ M.dfa.eval w = s := by
  let _ := M.dec
  induction k generalizing s with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton, Nat.le_zero,
      List.length_eq_zero_iff]
    exact ⟨fun h => ⟨[], rfl, h.symm⟩, fun ⟨w, hw, hev⟩ => by rw [hw] at hev; exact hev.symm⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [dfaReachStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and, ih]
    constructor
    · rintro (⟨w, hw, hev⟩ | ⟨t, ⟨w, hw, rfl⟩, a, rfl⟩)
      · exact ⟨w, Nat.le_succ_of_le hw, hev⟩
      · exact ⟨w ++ [a], by simp; omega, by rw [DFA.eval_append_singleton]⟩
    · rintro ⟨w, hw, rfl⟩
      by_cases hle : w.length ≤ k
      · exact Or.inl ⟨w, hle, rfl⟩
      · right
        have hne : w ≠ [] := fun h0 => by simp [h0] at hle
        have hcat : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
        refine ⟨M.dfa.eval w.dropLast, ⟨w.dropLast, ?_, rfl⟩, w.getLast hne, ?_⟩
        · simp only [List.length_dropLast]; omega
        · rw [← DFA.eval_append_singleton, hcat]

private lemma exists_short_word_of_eval {α : Type u} (M : CompDFA α) (s : M.σ)
    (h : ∃ w : List α, M.dfa.eval w = s) :
    let _ := M.fin
    ∃ w : List α, w.length ≤ Fintype.card M.σ ∧ M.dfa.eval w = s := by
  let _ := M.fin
  obtain ⟨w0, hw0⟩ := h
  induction hn : w0.length using Nat.strong_induction_on generalizing w0 with
  | ind len ih =>
    by_cases hle : len ≤ Fintype.card M.σ
    · exact ⟨w0, hn ▸ hle, hw0⟩
    · have hlt : Fintype.card M.σ < Fintype.card (Fin (Fintype.card M.σ + 1)) := by simp
      obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun r : Fin (Fintype.card M.σ + 1) => M.dfa.eval (w0.take r.1)) hlt
      wlog hij : i.1 < j.1 generalizing i j
      · exact this j i hne.symm heq.symm
          (lt_of_le_of_ne (Nat.le_of_not_lt hij) (Fin.val_ne_of_ne hne.symm))
      let w1 := w0.take i.1 ++ w0.drop j.1
      have hlen1 : w1.length < len := by
        simp only [w1, List.length_append, List.length_take, List.length_drop]
        have := j.2; omega
      have hev1 : M.dfa.eval w1 = s := by
        rw [← hw0]
        have hsplit : w0 = w0.take j.1 ++ w0.drop j.1 := (List.take_append_drop j.1 w0).symm
        conv_rhs => rw [hsplit]
        simp only [w1, dfa_eval_append, heq]
      exact ih w1.length hlen1 w1 hev1 rfl

private lemma dfaNonemptyBool_eq_true_iff {α : Type u} [Fintype α] (M : CompDFA α) :
    dfaNonemptyBool M = true ↔ ∃ w : List α, w ∈ M.dfa.accepts := by
  let _ := M.fin; let _ := M.dec
  change decide ((((dfaReachStep M)^[Fintype.card M.σ] {M.dfa.start}).filter
    fun s => M.acc s = true).Nonempty) = true ↔ _
  rw [decide_eq_true_eq, Finset.filter_nonempty_iff]
  simp only [mem_dfaReachStep_iter, CompDFA.mem_accepts]
  constructor
  · rintro ⟨s, ⟨w, _, rfl⟩, hs⟩; exact ⟨w, hs⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w', hlen, hev⟩ := exists_short_word_of_eval M (M.dfa.eval w) ⟨w, rfl⟩
    exact ⟨M.dfa.eval w, ⟨w', hlen, hev⟩, hw⟩

/-! ## Section 3: WS1S Automata Compilation and Closure -/

private def zeroCol (n m : ℕ) : WS1SCol n m := (fun _ => false, fun _ => false)

private lemma count_ofFn_eq_one {k : ℕ} (f : Fin k → Bool) (p : Fin k)
    (hf : ∀ q, f q = true ↔ q = p) : (List.ofFn f).count true = 1 := by
  induction k with
  | zero => exact p.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.count_cons]; revert hf; refine Fin.cases ?_ ?_ p
    · intro hf
      have hr : (List.ofFn (fun i : Fin k => f i.succ)).count true = 0 :=
        List.count_eq_zero.mpr fun hm => by
          obtain ⟨q, hq⟩ := List.mem_ofFn.mp hm; exact Fin.succ_ne_zero q ((hf q.succ).mp hq)
      simp [(hf 0).mpr rfl, hr]
    · intro p' hf
      have h0 : f 0 = false :=
        Bool.eq_false_iff.mpr fun h => Fin.succ_ne_zero p' ((hf 0).mp h).symm
      simp [h0, ih (fun i => f i.succ) p' (fun q => by rw [hf q.succ, Fin.succ_inj])]

private lemma existsUnique_of_count_eq_one {l : List Bool} (h : l.count true = 1) :
    ∃! p : Fin l.length, l[p] = true := by
  induction l with
  | nil => simp at h
  | cons b l' ih =>
    rw [List.count_cons] at h; cases b with
    | true =>
      simp only [beq_self_eq_true, ↓reduceIte, Nat.add_eq_right] at h
      exact ⟨0, rfl, fun q => Fin.cases (fun _ => rfl)
        (fun q' hq => absurd (hq ▸ List.getElem_mem q'.2) (List.count_eq_zero.mp h)) q⟩
    | false =>
      simp only [Bool.false_eq_true, beq_iff_eq, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨p', hp', hu⟩ := ih h
      exact ⟨p'.succ, hp', fun q => Fin.cases (fun hq => by simp at hq)
        (fun q' hq => congrArg Fin.succ (hu q' hq)) q⟩

private def ws1sValidLang (n m : ℕ) : Language (WS1SCol n m) :=
  {w | ∀ i : Fin n, (w.map fun c => c.1 i).count true = 1}

private lemma mem_ws1sValidLang_iff {n m : ℕ} (w : List (WS1SCol n m)) :
    w ∈ ws1sValidLang n m ↔ ∃ ρv ρs, WS1SFormula.Encodes w ρv ρs := by
  constructor
  · intro hw
    have hex : ∀ i : Fin n, ∃! p : Fin w.length, (w[p]).1 i = true := fun i => by
      obtain ⟨p, hp, hu⟩ := existsUnique_of_count_eq_one (hw i)
      refine ⟨⟨p.1, by simpa using p.2⟩, by simpa using hp, fun q hq => Fin.ext ?_⟩
      simpa using congrArg Fin.val (hu ⟨q.1, by simp⟩ (by simpa using hq))
    let ρv : Fin n → ℕ := fun i => ((hex i).choose).1
    let ρs : Fin m → Finset ℕ := fun X =>
      (Finset.univ.filter fun p : Fin w.length => (w[p]).2 X = true).image Fin.val
    refine ⟨ρv, ρs, fun i => ((hex i).choose).2, fun X p hp => ?_, fun k hk i => ?_,
      fun k hk X => ?_⟩
    · simp only [ρs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨q, _, rfl⟩ := hp; exact q.2
    · have hsp := (hex i).choose_spec
      by_cases h : ρv i = k
      · have hp : (hex i).choose = ⟨k, hk⟩ := Fin.ext h
        rw [decide_eq_true h]; simpa [hp] using hsp.1
      · rw [decide_eq_false h]
        exact Bool.eq_false_iff.mpr fun hc => h (congrArg Fin.val (hsp.2 ⟨k, hk⟩ hc)).symm
    · cases hc : (w[k]'hk).2 X
      · symm; rw [decide_eq_false_iff_not]
        simp only [ρs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and]
        intro q hq heq; have hqp : q = ⟨k, hk⟩ := Fin.ext heq; rw [hqp] at hq; simp [hc] at hq
      · symm; rw [decide_eq_true_eq]
        simp only [ρs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨k, hk⟩, hc, rfl⟩
  · rintro ⟨ρv, ρs, hlt, _, h1, _⟩ i
    have hmap : w.map (fun c => c.1 i) = List.ofFn fun p : Fin w.length => decide (ρv i = p.1) := by
      refine List.ext_getElem (by simp) fun k hk1 _ => ?_
      have hkw : k < w.length := by simpa using hk1
      simp [List.getElem_map, h1 k hkw i]
    rw [hmap]
    exact count_ofFn_eq_one _ ⟨ρv i, hlt i⟩ fun q => by simp [Fin.ext_iff, eq_comm]

private lemma encodes_unique {n m : ℕ} {w : List (WS1SCol n m)}
    {ρv₁ ρv₂ : Fin n → ℕ} {ρs₁ ρs₂ : Fin m → Finset ℕ}
    (h1 : WS1SFormula.Encodes w ρv₁ ρs₁) (h2 : WS1SFormula.Encodes w ρv₂ ρs₂) :
    ρv₁ = ρv₂ ∧ ρs₁ = ρs₂ := by
  refine ⟨funext fun i => ?_, funext fun X => Finset.ext fun p => ?_⟩
  · have ha := h1.2.2.1 (ρv₁ i) (h1.1 i) i
    have hb := h2.2.2.1 (ρv₁ i) (h1.1 i) i
    simp only [decide_true] at ha
    exact (decide_eq_true_eq.mp (hb.symm.trans ha)).symm
  · by_cases hp : p < w.length
    · have ha := h1.2.2.2 p hp X
      have hb := h2.2.2.2 p hp X
      have hdec : decide (p ∈ ρs₁ X) = decide (p ∈ ρs₂ X) := ha.symm.trans hb
      simpa using hdec
    · exact ⟨fun h => absurd (h1.2.1 X p h) hp, fun h => absurd (h2.2.1 X p h) hp⟩

private lemma encodes_append_replicate {n m : ℕ} {w : List (WS1SCol n m)}
    {ρv : Fin n → ℕ} {ρs : Fin m → Finset ℕ} (h : WS1SFormula.Encodes w ρv ρs) (k : ℕ) :
    WS1SFormula.Encodes (w ++ List.replicate k (zeroCol n m)) ρv ρs := by
  refine ⟨fun i => by simp; have := h.1 i; omega,
    fun X p hp => by simp; have := h.2.1 X p hp; omega, fun p hp i => ?_, fun p hp X => ?_⟩
  · by_cases hpw : p < w.length
    · simpa [List.getElem_append_left hpw] using h.2.2.1 p hpw i
    · rw [List.getElem_append_right (Nat.le_of_not_lt hpw), List.getElem_replicate]
      have hne : ρv i ≠ p := by have := h.1 i; omega
      simp [zeroCol, hne]
  · by_cases hpw : p < w.length
    · simpa [List.getElem_append_left hpw] using h.2.2.2 p hpw X
    · rw [List.getElem_append_right (Nat.le_of_not_lt hpw), List.getElem_replicate]
      have hnm : p ∉ ρs X := fun hm => hpw (h.2.1 X p hm)
      simp [zeroCol, hnm]

private def validWS1SDFA (n m : ℕ) : DFA (WS1SCol n m) (Fin n → Fin 3) :=
  ⟨fun f c i => if c.1 i then ⟨min 2 ((f i).1 + 1), by omega⟩ else f i,
    fun _ => 0, {f | ((List.finRange n).all fun i => decide (f i = 1)) = true}⟩

private lemma validWS1SDFA_accepts (n m : ℕ) (w : List (WS1SCol n m)) :
    w ∈ (validWS1SDFA n m).accepts ↔ w ∈ ws1sValidLang n m := by
  have hev : ∀ (u : List (WS1SCol n m)) (f : Fin n → Fin 3) (i : Fin n),
      ((validWS1SDFA n m).evalFrom f u i).1 =
        min 2 ((f i).1 + (u.map fun c => c.1 i).count true) := fun u => by
    induction u with
    | nil => intro f i; simp; have := (f i).2; omega
    | cons c _ ih =>
      intro f i; rw [DFA.evalFrom_cons, ih]
      cases hc : c.1 i <;> simp [validWS1SDFA, hc]; omega
  change ((List.finRange n).all fun i => decide ((validWS1SDFA n m).eval w i = 1)) = true ↔ _
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · have := congrArg Fin.val (h i); rw [DFA.eval, hev] at this
    change min 2 ((0 : Fin 3).1 + _) = 1 at this; simp at this; omega
  · rw [Fin.ext_iff, DFA.eval, hev]; change min 2 ((0 : Fin 3).1 + _) = 1; simp [h i]

private def compValidWS1S (n m : ℕ) : CompDFA (WS1SCol n m) :=
  ⟨Fin n → Fin 3, validWS1SDFA n m, inferInstance, inferInstance,
    fun f => (List.finRange n).all fun i => decide (f i = 1), rfl⟩

private lemma compValidWS1S_accepts (n m : ℕ) (w : List (WS1SCol n m)) :
    w ∈ (compValidWS1S n m).dfa.accepts ↔ w ∈ ws1sValidLang n m := validWS1SDFA_accepts n m w

private def ltWS1SDFA (n m : ℕ) (i j : Fin n) : DFA (WS1SCol n m) (Fin 3) :=
  ⟨fun s c => match s with
    | 0 => if c.1 j then 2 else if c.1 i then 1 else 0
    | 1 => 1
    | 2 => 2,
    0, {s | decide (s = 1) = true}⟩

private lemma ltWS1SDFA_accepts (n m : ℕ) (i j : Fin n) (w : List (WS1SCol n m)) :
    w ∈ (ltWS1SDFA n m i j).accepts ↔ ∃ p : Fin w.length,
      (w[p.1]).1 i = true ∧ ∀ q : Fin w.length, q ≤ p → (w[q.1]).1 j = false := by
  have h1 : ∀ u : List (WS1SCol n m), (ltWS1SDFA n m i j).evalFrom 1 u = 1 := fun u => by
    induction u with | nil => rfl | cons _ _ ih => simpa [DFA.evalFrom_cons, ltWS1SDFA] using ih
  have h2 : ∀ u : List (WS1SCol n m), (ltWS1SDFA n m i j).evalFrom 2 u = 2 := fun u => by
    induction u with | nil => rfl | cons _ _ ih => simpa [DFA.evalFrom_cons, ltWS1SDFA] using ih
  have h0 : ∀ u : List (WS1SCol n m), (ltWS1SDFA n m i j).evalFrom 0 u = 1 ↔
      ∃ p : Fin u.length, (u[p.1]).1 i = true ∧
        ∀ q : Fin u.length, q ≤ p → (u[q.1]).1 j = false := fun u => by
    induction u with
    | nil => simp
    | cons c u' ih =>
      rw [DFA.evalFrom_cons]
      have hs0 : (ltWS1SDFA n m i j).step 0 c =
          if c.1 j then 2 else if c.1 i then 1 else 0 := rfl
      rw [hs0]; cases hj : c.1 j
      · cases hi : c.1 i
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
          exact ⟨fun ⟨p, ha, hb⟩ => ⟨p.succ, ha, fun q => Fin.cases (fun _ => hj)
            (fun q' hq => hb q' (Fin.succ_le_succ_iff.mp hq)) q⟩,
            fun ⟨p, ha, hb⟩ => Fin.cases (fun ha _ => by simp [hi] at ha) (fun p' ha hb =>
              ⟨p', ha, fun q' hq' => hb q'.succ (Fin.succ_le_succ_iff.mpr hq')⟩) p ha hb⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, h1, true_iff]
          exact ⟨0, hi, fun q hq => by rw [Fin.le_zero_iff.mp hq]; exact hj⟩
      · simp only [↓reduceIte, h2]
        exact ⟨fun h => absurd h (by decide),
          fun ⟨p, _, hp⟩ => by have := hp 0 (Fin.zero_le p); simp [hj] at this⟩
  change decide ((ltWS1SDFA n m i j).evalFrom 0 w = 1) = true ↔ _
  rw [decide_eq_true_eq, h0]

private def compLtWS1S (n m : ℕ) (i j : Fin n) : CompDFA (WS1SCol n m) :=
  ⟨Fin 3, ltWS1SDFA n m i j, inferInstance, inferInstance, fun s => decide (s = 1), rfl⟩

private lemma compLtWS1S_accepts (n m : ℕ) (i j : Fin n) (w : List (WS1SCol n m)) :
    w ∈ (compLtWS1S n m i j).dfa.accepts ↔ ∃ p : Fin w.length,
      (w[p.1]).1 i = true ∧ ∀ q : Fin w.length, q ≤ p → (w[q.1]).1 j = false :=
  ltWS1SDFA_accepts n m i j w

private def zeroWS1SDFA (n m : ℕ) (i : Fin n) : DFA (WS1SCol n m) (Fin 3) :=
  ⟨fun s c => match s with
    | 0 => if c.1 i then 1 else 2
    | 1 => 1
    | 2 => 2,
    0, {s | decide (s = 1) = true}⟩

private lemma zeroWS1SDFA_accepts (n m : ℕ) (i : Fin n) (w : List (WS1SCol n m)) :
    w ∈ (zeroWS1SDFA n m i).accepts ↔ ∃ c w', w = c :: w' ∧ c.1 i = true := by
  have h1 : ∀ u : List (WS1SCol n m), (zeroWS1SDFA n m i).evalFrom 1 u = 1 := fun u => by
    induction u with | nil => rfl | cons _ _ ih => simpa [DFA.evalFrom_cons, zeroWS1SDFA] using ih
  have h2 : ∀ u : List (WS1SCol n m), (zeroWS1SDFA n m i).evalFrom 2 u = 2 := fun u => by
    induction u with | nil => rfl | cons _ _ ih => simpa [DFA.evalFrom_cons, zeroWS1SDFA] using ih
  change decide ((zeroWS1SDFA n m i).evalFrom 0 w = 1) = true ↔ _
  rw [decide_eq_true_eq]
  cases w with
  | nil => simp
  | cons c w' =>
    rw [DFA.evalFrom_cons]
    have hs0 : (zeroWS1SDFA n m i).step 0 c = if c.1 i then 1 else 2 := rfl
    rw [hs0]; cases hc : c.1 i <;> simp [hc, h1, h2]

private def compZeroWS1S (n m : ℕ) (i : Fin n) : CompDFA (WS1SCol n m) :=
  ⟨Fin 3, zeroWS1SDFA n m i, inferInstance, inferInstance, fun s => decide (s = 1), rfl⟩

private lemma compZeroWS1S_accepts (n m : ℕ) (i : Fin n) (w : List (WS1SCol n m)) :
    w ∈ (compZeroWS1S n m i).dfa.accepts ↔ ∃ c w', w = c :: w' ∧ c.1 i = true :=
  zeroWS1SDFA_accepts n m i w

private def succWS1SDFA (n m : ℕ) (i j : Fin n) : DFA (WS1SCol n m) (Fin 4) :=
  ⟨fun s c => match s with
    | 0 => if c.1 i then 1 else 0
    | 1 => if c.1 j then 2 else 3
    | 2 => 2
    | 3 => 3,
    0, {s | decide (s = 2) = true}⟩

private lemma succWS1SDFA_accepts (n m : ℕ) (i j : Fin n) (w : List (WS1SCol n m))
    (ρv : Fin n → ℕ) (ρs : Fin m → Finset ℕ) (henc : WS1SFormula.Encodes w ρv ρs) :
    w ∈ (succWS1SDFA n m i j).accepts ↔ ρv j = ρv i + 1 := by
  have h2 : ∀ u : List (WS1SCol n m), (succWS1SDFA n m i j).evalFrom 2 u = 2 := fun u => by
    induction u with | nil => rfl | cons _ _ ih => simpa [DFA.evalFrom_cons, succWS1SDFA] using ih
  have h3 : ∀ u : List (WS1SCol n m), (succWS1SDFA n m i j).evalFrom 3 u = 3 := fun u => by
    induction u with | nil => rfl | cons _ _ ih => simpa [DFA.evalFrom_cons, succWS1SDFA] using ih
  have hpref : ∀ (u : List (WS1SCol n m)), (∀ c ∈ u, c.1 i = false) →
      (succWS1SDFA n m i j).evalFrom 0 u = 0 := fun u hu => by
    induction u with
    | nil => rfl
    | cons c u' ih =>
      rw [DFA.evalFrom_cons]
      have hs0 : (succWS1SDFA n m i j).step 0 c = if c.1 i then 1 else 0 := rfl
      rw [hs0, hu c List.mem_cons_self]; exact ih fun x hx => hu x (List.mem_cons_of_mem c hx)
  change decide ((succWS1SDFA n m i j).eval w = 2) = true ↔ _
  rw [decide_eq_true_eq]
  have hi_lt : ρv i < w.length := henc.1 i
  have hsplit : w = w.take (ρv i) ++ w[ρv i] :: w.drop (ρv i + 1) := by
    conv_lhs => rw [← List.take_append_drop (ρv i) w]
    congr 1
    exact (List.cons_getElem_drop_succ (h := hi_lt)).symm
  have htake_false : ∀ c ∈ w.take (ρv i), c.1 i = false := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have hkl : k < ρv i := by simp only [List.length_take] at hk; omega
    have hkw : k < w.length := lt_trans hkl hi_lt
    rw [List.getElem_take]
    have hbit := henc.2.2.1 k hkw i
    simp only [decide_eq_false (Nat.ne_of_gt hkl)] at hbit
    exact hbit
  have hstep_i : (w[ρv i]).1 i = true := by
    have hbit := henc.2.2.1 (ρv i) hi_lt i
    simpa using hbit
  have hev : (succWS1SDFA n m i j).eval w =
      (succWS1SDFA n m i j).evalFrom 1 (w.drop (ρv i + 1)) := by
    conv_lhs => rw [hsplit]
    rw [dfa_eval_append, DFA.eval, show (succWS1SDFA n m i j).start = 0 from rfl,
      hpref _ htake_false, DFA.evalFrom_cons]
    have hs0 : (succWS1SDFA n m i j).step 0 (w[ρv i]) = if (w[ρv i]).1 i then 1 else 0 := rfl
    rw [hs0, hstep_i]; rfl
  rw [hev]
  by_cases hlt : ρv i + 1 < w.length
  · have hdrop : w.drop (ρv i + 1) = w[ρv i + 1] :: w.drop (ρv i + 2) :=
      (List.cons_getElem_drop_succ (h := hlt)).symm
    rw [hdrop, DFA.evalFrom_cons]
    have hs1 : (succWS1SDFA n m i j).step 1 (w[ρv i + 1]) =
        if (w[ρv i + 1]).1 j then 2 else 3 := rfl
    rw [hs1, henc.2.2.1 (ρv i + 1) hlt j]
    by_cases heq : ρv j = ρv i + 1 <;> simp [heq, h2, h3]
  · have hnil : w.drop (ρv i + 1) = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt)
    rw [hnil, DFA.evalFrom_nil]
    have hne : ρv j ≠ ρv i + 1 := by have := henc.1 j; omega
    simp [hne]

private def compSuccWS1S (n m : ℕ) (i j : Fin n) : CompDFA (WS1SCol n m) :=
  ⟨Fin 4, succWS1SDFA n m i j, inferInstance, inferInstance, fun s => decide (s = 2), rfl⟩

private lemma compSuccWS1S_accepts (n m : ℕ) (i j : Fin n) (w : List (WS1SCol n m))
    (ρv : Fin n → ℕ) (ρs : Fin m → Finset ℕ) (henc : WS1SFormula.Encodes w ρv ρs) :
    w ∈ (compSuccWS1S n m i j).dfa.accepts ↔ ρv j = ρv i + 1 :=
  succWS1SDFA_accepts n m i j w ρv ρs henc

private def ws1sCompile : ∀ {n m : ℕ}, WS1SFormula n m → CompDFA (WS1SCol n m)
  | n, m, .lt i j => compBin (· && ·) (compValidWS1S n m) (compLtWS1S n m i j)
  | n, m, .eq i j => compBin (· && ·) (compValidWS1S n m)
      (compPred fun c => decide (c.1 i = c.1 j))
  | n, m, .succ i j => compBin (· && ·) (compValidWS1S n m) (compSuccWS1S n m i j)
  | n, m, .zero i => compBin (· && ·) (compValidWS1S n m) (compZeroWS1S n m i)
  | n, m, .mem i X => compBin (· && ·) (compValidWS1S n m) (compPred fun c => !c.1 i || c.2 X)
  | _, _, .bot => compBot
  | n, m, .imp φ ψ => compBin (· && ·) (compValidWS1S n m)
      (compBin (fun a b => !a || b) (ws1sCompile φ) (ws1sCompile ψ))
  | n, m, .exFO φ => compBin (· && ·) (compValidWS1S n m)
      (compSaturate (zeroCol n m) (compProj (fun c => (Fin.tail c.1, c.2)) (ws1sCompile φ)))
  | n, m, .exSO φ => compBin (· && ·) (compValidWS1S n m)
      (compSaturate (zeroCol n m) (compProj (fun c => (c.1, Fin.tail c.2)) (ws1sCompile φ)))

private lemma ws1sCompile_accepts :
    ∀ {n m : ℕ} (φ : WS1SFormula n m) (w : List (WS1SCol n m)),
      w ∈ (ws1sCompile φ).dfa.accepts ↔ w ∈ φ.lang := by
  intro n m φ
  induction φ with
  | @lt n m i j =>
    intro w
    rw [ws1sCompile, compAnd_accepts, compValidWS1S_accepts, compLtWS1S_accepts,
      mem_ws1sValidLang_iff, WS1SFormula.mem_lang]
    constructor
    · rintro ⟨⟨ρv, ρs, henc⟩, p, hp1, hp2⟩
      refine ⟨ρv, ρs, henc, ?_⟩
      simp only [WS1SFormula.sat_lt]
      have hpi : ρv i = p.1 := decide_eq_true_eq.mp ((henc.2.2.1 p.1 p.2 i).symm.trans hp1)
      by_contra hnot
      have hle : (⟨ρv j, henc.1 j⟩ : Fin w.length) ≤ p := by
        change ρv j ≤ p.1; omega
      have hbad := hp2 ⟨ρv j, henc.1 j⟩ hle
      have htrue := henc.2.2.1 (ρv j) (henc.1 j) j
      simp [hbad] at htrue
    · rintro ⟨ρv, ρs, henc, hlt⟩
      simp only [WS1SFormula.sat_lt] at hlt
      refine ⟨⟨ρv, ρs, henc⟩, ⟨ρv i, henc.1 i⟩, by simpa using henc.2.2.1 (ρv i) (henc.1 i) i,
        fun q hq => ?_⟩
      have hne : ρv j ≠ q.1 := by change q.1 ≤ ρv i at hq; omega
      simpa [hne] using henc.2.2.1 q.1 q.2 j
  | @eq n m i j =>
    intro w
    rw [ws1sCompile, compAnd_accepts, compValidWS1S_accepts, compPred_accepts,
      mem_ws1sValidLang_iff, WS1SFormula.mem_lang]
    constructor
    · rintro ⟨⟨ρv, ρs, henc⟩, hp⟩
      refine ⟨ρv, ρs, henc, ?_⟩
      simp only [WS1SFormula.sat_eq]
      have h1 := decide_eq_true_eq.mp (hp _ (List.getElem_mem (henc.1 i)))
      have hi := henc.2.2.1 (ρv i) (henc.1 i) i
      have hj := henc.2.2.1 (ρv i) (henc.1 i) j
      simp only [decide_true] at hi
      exact (decide_eq_true_eq.mp (hj.symm.trans (h1.symm.trans hi))).symm
    · rintro ⟨ρv, ρs, henc, heq⟩
      simp only [WS1SFormula.sat_eq] at heq
      refine ⟨⟨ρv, ρs, henc⟩, fun c hc => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      simp only [decide_eq_true_eq]
      rw [henc.2.2.1 k hk i, henc.2.2.1 k hk j, heq]
  | @succ n m i j =>
    intro w
    rw [ws1sCompile, compAnd_accepts, compValidWS1S_accepts, mem_ws1sValidLang_iff,
      WS1SFormula.mem_lang]
    constructor
    · rintro ⟨⟨ρv, ρs, henc⟩, hacc⟩
      exact ⟨ρv, ρs, henc, (compSuccWS1S_accepts n m i j w ρv ρs henc).mp hacc⟩
    · rintro ⟨ρv, ρs, henc, hs⟩
      exact ⟨⟨ρv, ρs, henc⟩, (compSuccWS1S_accepts n m i j w ρv ρs henc).mpr hs⟩
  | @zero n m i =>
    intro w
    rw [ws1sCompile, compAnd_accepts, compValidWS1S_accepts, compZeroWS1S_accepts,
      mem_ws1sValidLang_iff, WS1SFormula.mem_lang]
    constructor
    · rintro ⟨⟨ρv, ρs, henc⟩, c, w', rfl, hc⟩
      refine ⟨ρv, ρs, henc, ?_⟩
      simp only [WS1SFormula.sat_zero]
      have h0 := henc.2.2.1 0 (by simp) i
      simp only [List.getElem_cons_zero] at h0
      exact decide_eq_true_eq.mp (h0.symm.trans hc)
    · rintro ⟨ρv, ρs, henc, hz⟩
      simp only [WS1SFormula.sat_zero] at hz
      refine ⟨⟨ρv, ρs, henc⟩, ?_⟩
      cases w with
      | nil => have := henc.1 i; simp at this
      | cons c w' =>
        have h0 := henc.2.2.1 0 (by simp) i
        simp only [List.getElem_cons_zero, hz, decide_true] at h0
        exact ⟨c, w', rfl, h0⟩
  | @mem n m i X =>
    intro w
    rw [ws1sCompile, compAnd_accepts, compValidWS1S_accepts, compPred_accepts,
      mem_ws1sValidLang_iff, WS1SFormula.mem_lang]
    constructor
    · rintro ⟨⟨ρv, ρs, henc⟩, hp⟩
      refine ⟨ρv, ρs, henc, ?_⟩
      simp only [WS1SFormula.sat_mem]
      have h1 := hp _ (List.getElem_mem (henc.1 i))
      have hi := henc.2.2.1 (ρv i) (henc.1 i) i
      have hX := henc.2.2.2 (ρv i) (henc.1 i) X
      simp only [decide_true] at hi
      rw [hi] at h1; simp only [Bool.not_true, Bool.false_or] at h1
      exact decide_eq_true_eq.mp (hX.symm.trans h1)
    · rintro ⟨ρv, ρs, henc, hm⟩
      simp only [WS1SFormula.sat_mem] at hm
      refine ⟨⟨ρv, ρs, henc⟩, fun c hc => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [henc.2.2.1 k hk i, henc.2.2.2 k hk X]
      by_cases h : ρv i = k
      · simp [h, h ▸ hm]
      · simp [h]
  | @bot n m =>
    intro w; rw [ws1sCompile, compBot_accepts, WS1SFormula.mem_lang]
    exact ⟨False.elim, fun ⟨_, _, _, hf⟩ => hf⟩
  | @imp n m φ ψ ihφ ihψ =>
    intro w
    rw [ws1sCompile, compAnd_accepts, compValidWS1S_accepts, compImp_accepts, ihφ, ihψ,
      mem_ws1sValidLang_iff, WS1SFormula.mem_lang, WS1SFormula.mem_lang, WS1SFormula.mem_lang]
    constructor
    · rintro ⟨⟨ρv, ρs, henc⟩, himp⟩
      refine ⟨ρv, ρs, henc, fun hφ => ?_⟩
      obtain ⟨ρv', ρs', henc', hψ'⟩ := himp ⟨ρv, ρs, henc, hφ⟩
      obtain ⟨rfl, rfl⟩ := encodes_unique henc henc'
      exact hψ'
    · rintro ⟨ρv, ρs, henc, himp⟩
      refine ⟨⟨ρv, ρs, henc⟩, fun ⟨ρv', ρs', henc', hφ'⟩ => ?_⟩
      obtain ⟨rfl, rfl⟩ := encodes_unique henc henc'
      exact ⟨ρv, ρs, henc, himp hφ'⟩
  | @exFO n m φ ih =>
    intro w
    rw [ws1sCompile, compAnd_accepts, compValidWS1S_accepts, compSaturate_accepts,
      mem_ws1sValidLang_iff, WS1SFormula.mem_lang]
    simp only [compProj_accepts, ih, WS1SFormula.mem_lang]
    constructor
    · rintro ⟨⟨ρv, ρs, henc⟩, k, t, htmap, ρv', ρs', htenc, hsat⟩
      have hdrop : WS1SFormula.Encodes (t.map fun c => (Fin.tail c.1, c.2)) (Fin.tail ρv') ρs' := by
        refine ⟨fun i => by rw [List.length_map]; exact htenc.1 i.succ,
          fun X p hp => by rw [List.length_map]; exact htenc.2.1 X p hp,
          fun p hp i => ?_, fun p hp X => ?_⟩
        · have hlen : p < t.length := by simpa using hp
          simp only [List.getElem_map, Fin.tail]
          exact htenc.2.2.1 p hlen i.succ
        · have hlen : p < t.length := by simpa using hp
          simpa [List.getElem_map] using htenc.2.2.2 p hlen X
      rw [htmap] at hdrop
      obtain ⟨hveq, hseq⟩ := encodes_unique (encodes_append_replicate henc k) hdrop
      refine ⟨ρv, ρs, henc, ρv' 0, ?_⟩
      rw [hveq, hseq]; simpa [Fin.cons_self_tail] using hsat
    · rintro ⟨ρv, ρs, henc, q, hsat⟩
      let k := (q + 1) - w.length
      let w' := w ++ List.replicate k (zeroCol n m)
      have henc' : WS1SFormula.Encodes w' ρv ρs := encodes_append_replicate henc k
      have hqlt : q < w'.length := by simp [w', k]; omega
      let t : List (WS1SCol (n + 1) m) :=
        List.ofFn fun p : Fin w'.length => (Fin.cons (decide (q = p.1)) (w'[p]).1, (w'[p]).2)
      refine ⟨⟨ρv, ρs, henc⟩, k, t, ?_, Fin.cons q ρv, ρs, ?_, hsat⟩
      · refine List.ext_getElem (by simp [t, w']) fun j hj1 _ => ?_
        simp [t, w']
      · refine ⟨fun i => Fin.cases (by simpa [t] using hqlt)
            (fun i' => by simpa [t] using henc'.1 i') i,
          fun X p hp => by simpa [t] using henc'.2.1 X p hp, fun p hp i => ?_, fun p hp X => ?_⟩
        · have hplen : p < w'.length := by simpa [t] using hp
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp [t]
          · simpa [t] using henc'.2.2.1 p hplen i'
        · have hplen : p < w'.length := by simpa [t] using hp
          simpa [t] using henc'.2.2.2 p hplen X
  | @exSO n m φ ih =>
    intro w
    rw [ws1sCompile, compAnd_accepts, compValidWS1S_accepts, compSaturate_accepts,
      mem_ws1sValidLang_iff, WS1SFormula.mem_lang]
    simp only [compProj_accepts, ih, WS1SFormula.mem_lang]
    constructor
    · rintro ⟨⟨ρv, ρs, henc⟩, k, t, htmap, ρv', ρs', htenc, hsat⟩
      have hdrop : WS1SFormula.Encodes (t.map fun c => (c.1, Fin.tail c.2)) ρv' (Fin.tail ρs') := by
        refine ⟨fun i => by rw [List.length_map]; exact htenc.1 i,
          fun X p hp => by rw [List.length_map]; exact htenc.2.1 X.succ p hp,
          fun p hp i => ?_, fun p hp X => ?_⟩
        · have hlen : p < t.length := by simpa using hp
          simpa [List.getElem_map] using htenc.2.2.1 p hlen i
        · have hlen : p < t.length := by simpa using hp
          simp only [List.getElem_map, Fin.tail]
          exact htenc.2.2.2 p hlen X.succ
      rw [htmap] at hdrop
      obtain ⟨hveq, hseq⟩ := encodes_unique (encodes_append_replicate henc k) hdrop
      refine ⟨ρv, ρs, henc, ρs' 0, ?_⟩
      rw [hveq, hseq]; simpa [Fin.cons_self_tail] using hsat
    · rintro ⟨ρv, ρs, henc, S, hsat⟩
      let bound := S.sup id + 1
      let k := bound - w.length
      let w' := w ++ List.replicate k (zeroCol n m)
      have henc' : WS1SFormula.Encodes w' ρv ρs := encodes_append_replicate henc k
      have hSlt : ∀ p ∈ S, p < w'.length := fun p hp => by
        have hle : p ≤ S.sup id := Finset.le_sup (f := id) hp
        simp only [w', List.length_append, List.length_replicate, k, bound]; omega
      let t : List (WS1SCol n (m + 1)) :=
        List.ofFn fun p : Fin w'.length => ((w'[p]).1, Fin.cons (decide (p.1 ∈ S)) (w'[p]).2)
      refine ⟨⟨ρv, ρs, henc⟩, k, t, ?_, ρv, Fin.cons S ρs, ?_, hsat⟩
      · refine List.ext_getElem (by simp [t, w']) fun j hj1 _ => ?_
        simp [t, w']
      · refine ⟨fun i => by simpa [t] using henc'.1 i, fun X p => ?_, fun p hp i => ?_,
          fun p hp X => ?_⟩
        · refine Fin.cases (fun hp => by simpa [t] using hSlt p hp)
            (fun X' hp => by simpa [t] using henc'.2.1 X' p hp) X
        · have hplen : p < w'.length := by simpa [t] using hp
          simpa [t] using henc'.2.2.1 p hplen i
        · have hplen : p < w'.length := by simpa [t] using hp
          refine Fin.cases ?_ (fun X' => ?_) X
          · simp [t]
          · simpa [t] using henc'.2.2.2 p hplen X'

/-- Every `WS1S` formula defines a regular language of bit-vector valuation encodings. -/
theorem ws1sFormula_lang_isRegular {n m : ℕ} (φ : WS1SFormula n m) : φ.lang.IsRegular := by
  let M := ws1sCompile φ
  refine (Language.isRegular_iff.{0, 0}).mpr ⟨M.σ, M.fin, M.dfa, ?_⟩
  ext w; exact ws1sCompile_accepts φ w

/-- Computable decision procedure for closed `WS1S` sentences via automata compilation. -/
def ws1sDecide (φ : WS1SFormula 0 0) : Bool :=
  (ws1sCompile φ).acc (ws1sCompile φ).dfa.start

/-- Soundness and completeness of `ws1sDecide`. -/
theorem ws1sDecide_eq_true_iff (φ : WS1SFormula 0 0) :
    ws1sDecide φ = true ↔ φ.Sat Fin.elim0 Fin.elim0 := by
  have hnil : ([] : List (WS1SCol 0 0)) ∈ (ws1sCompile φ).dfa.accepts ↔ ws1sDecide φ = true := by
    rw [CompDFA.mem_accepts]; rfl
  rw [← hnil, ws1sCompile_accepts, WS1SFormula.mem_lang]
  constructor
  · rintro ⟨ρv, ρs, _, hsat⟩
    have h1 : ρv = Fin.elim0 := funext fun i => i.elim0
    have h2 : ρs = Fin.elim0 := funext fun X => X.elim0
    rwa [← h1, ← h2]
  · intro hsat
    exact ⟨Fin.elim0, Fin.elim0,
      ⟨fun i => i.elim0, fun X => X.elim0, fun _ _ i => i.elim0, fun _ _ X => X.elim0⟩, hsat⟩

/-- Computable `Decidable` witness for closed `WS1S` sentence satisfaction. -/
def decidableWS1SSat (φ : WS1SFormula 0 0) : Decidable (φ.Sat Fin.elim0 Fin.elim0) :=
  decidable_of_iff (ws1sDecide φ = true) (ws1sDecide_eq_true_iff φ)

/-! ## Section 4: Computable Decidability of WordMSO Satisfiability -/

private abbrev MSOTrack (α : Type u) (n m : ℕ) : Type u := α × (Fin n → Bool) × (Fin m → Bool)

private def validMSODFA (α : Type u) (n m : ℕ) : DFA (MSOTrack α n m) (Fin n → Fin 3) :=
  ⟨fun f c i => if c.2.1 i then ⟨min 2 ((f i).1 + 1), by omega⟩ else f i,
    fun _ => 0, {f | ((List.finRange n).all fun i => decide (f i = 1)) = true}⟩

private def compValidMSO (α : Type u) (n m : ℕ) : CompDFA (MSOTrack α n m) :=
  ⟨Fin n → Fin 3, validMSODFA α n m, inferInstance, inferInstance,
    fun f => (List.finRange n).all fun i => decide (f i = 1), rfl⟩

private def ltMSODFA (α : Type u) (n m : ℕ) (i j : Fin n) : DFA (MSOTrack α n m) (Fin 3) :=
  ⟨fun s c => match s with
    | 0 => if c.2.1 j then 2 else if c.2.1 i then 1 else 0
    | 1 => 1
    | 2 => 2,
    0, {s | decide (s = 1) = true}⟩

private def compLtMSO (α : Type u) (n m : ℕ) (i j : Fin n) : CompDFA (MSOTrack α n m) :=
  ⟨Fin 3, ltMSODFA α n m i j, inferInstance, inferInstance, fun s => decide (s = 1), rfl⟩

private def msoCompile {α : Type u} [Fintype α] [DecidableEq α] :
    ∀ {n m : ℕ}, WordMSO α n m → CompDFA (MSOTrack α n m)
  | n, m, .lt i j => compBin (· && ·) (compValidMSO α n m) (compLtMSO α n m i j)
  | n, m, .eq i j => compBin (· && ·) (compValidMSO α n m)
      (compPred fun c => decide (c.2.1 i = c.2.1 j))
  | n, m, .letter a i => compBin (· && ·) (compValidMSO α n m)
      (compPred fun c => !c.2.1 i || decide (c.1 = a))
  | n, m, .mem i X => compBin (· && ·) (compValidMSO α n m)
      (compPred fun c => !c.2.1 i || c.2.2 X)
  | _, _, .bot => compBot
  | n, m, .imp φ ψ => compBin (· && ·) (compValidMSO α n m)
      (compBin (fun a b => !a || b) (msoCompile φ) (msoCompile ψ))
  | _, _, .exFO φ => compProj (fun c => (c.1, Fin.tail c.2.1, c.2.2)) (msoCompile φ)
  | _, _, .exSO φ => compProj (fun c => (c.1, c.2.1, Fin.tail c.2.2)) (msoCompile φ)

private def msoEncodes {α : Type u} {n m : ℕ} (t : List (MSOTrack α n m)) (w : List α)
    (ρv : Fin n → Fin w.length) (ρs : Fin m → Set (Fin w.length)) : Prop :=
  ∃ hlen : t.length = w.length,
    (∀ (k : ℕ) (hk : k < t.length), (t[k]'hk).1 = w[k]'(hlen ▸ hk)) ∧
    (∀ (k : ℕ) (hk : k < t.length) (i : Fin n), (t[k]'hk).2.1 i = true ↔ (ρv i).1 = k) ∧
    (∀ (k : ℕ) (hk : k < t.length) (X : Fin m), (t[k]'hk).2.2 X = true ↔ ⟨k, hlen ▸ hk⟩ ∈ ρs X)

private lemma compValidMSO_accepts {α : Type u} (n m : ℕ) (t : List (MSOTrack α n m)) :
    t ∈ (compValidMSO α n m).dfa.accepts ↔
      ∃ (w : List α) (ρv : Fin n → Fin w.length) (ρs : Fin m → Set (Fin w.length)),
        msoEncodes t w ρv ρs := by
  have hev : ∀ (u : List (MSOTrack α n m)) (f : Fin n → Fin 3) (i : Fin n),
      ((validMSODFA α n m).evalFrom f u i).1 =
        min 2 ((f i).1 + (u.map fun c => c.2.1 i).count true) := fun u => by
    induction u with
    | nil => intro f i; simp; have := (f i).2; omega
    | cons c _ ih =>
      intro f i; rw [DFA.evalFrom_cons, ih]
      cases hc : c.2.1 i <;> simp [validMSODFA, hc]; omega
  change ((List.finRange n).all fun i => decide ((validMSODFA α n m).eval t i = 1)) = true ↔ _
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  have hcnt : (∀ i : Fin n, (validMSODFA α n m).eval t i = 1) ↔
      ∀ i : Fin n, (t.map fun c => c.2.1 i).count true = 1 := by
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · have := congrArg Fin.val (h i); rw [DFA.eval, hev] at this
      change min 2 ((0 : Fin 3).1 + _) = 1 at this; simp at this; omega
    · rw [Fin.ext_iff, DFA.eval, hev]; change min 2 ((0 : Fin 3).1 + _) = 1; simp [h i]
  rw [hcnt]; constructor
  · intro ht
    let w := t.map Prod.fst
    have hlen : t.length = w.length := (List.length_map _).symm
    have hex : ∀ i : Fin n, ∃! p : Fin w.length, (t[p.1]'(hlen.symm ▸ p.2)).2.1 i = true :=
      fun i => by
      obtain ⟨p, hp, hu⟩ := existsUnique_of_count_eq_one (ht i)
      have hp_lt : p.1 < t.length := by simpa using p.2
      refine ⟨⟨p.1, hlen ▸ hp_lt⟩, by simpa using hp, fun q hq => ?_⟩
      have hqt : q.1 < (t.map fun c => c.2.1 i).length := by
        have := q.2; simp only [List.length_map]; omega
      have hv : q.1 = p.1 := congrArg Fin.val (hu ⟨q.1, hqt⟩ (by simpa using hq))
      exact Fin.ext hv
    let ρv : Fin n → Fin w.length := fun i => (hex i).choose
    let ρs : Fin m → Set (Fin w.length) := fun X => {p | (t[p.1]'(hlen.symm ▸ p.2)).2.2 X = true}
    refine ⟨w, ρv, ρs, hlen, fun k hk => by simp [w], fun k hk i => ?_, fun k hk X => Iff.rfl⟩
    have hsp := (hex i).choose_spec
    exact ⟨fun hc => congrArg Fin.val (hsp.2 ⟨k, hlen ▸ hk⟩ hc).symm,
      fun heq => by
        have h1 : (t[(ρv i).1]'(hlen.symm ▸ (ρv i).2)).2.1 i = true := hsp.1
        simpa [heq] using h1⟩
  · rintro ⟨w, ρv, ρs, hlen, _, h1, _⟩ i
    have hmap : t.map (fun c => c.2.1 i) =
      List.ofFn fun p : Fin t.length => (t[p.1]'p.2).2.1 i := by
      refine List.ext_getElem (by simp) fun k hk1 _ => by simp
    rw [hmap]
    exact count_ofFn_eq_one _ ⟨(ρv i).1, hlen.symm ▸ (ρv i).2⟩ fun q => by
      rw [h1 q.1 q.2 i, Fin.ext_iff, eq_comm]

private lemma msoEncodes_sat_iff {α : Type u} {n m : ℕ} {φ : WordMSO α n m}
    {t : List (MSOTrack α n m)} {w₁ w₂ : List α}
    {ρv₁ : Fin n → Fin w₁.length} {ρv₂ : Fin n → Fin w₂.length}
    {ρs₁ : Fin m → Set (Fin w₁.length)} {ρs₂ : Fin m → Set (Fin w₂.length)}
    (h1 : msoEncodes t w₁ ρv₁ ρs₁) (h2 : msoEncodes t w₂ ρv₂ ρs₂) :
    φ.Sat w₁ ρv₁ ρs₁ ↔ φ.Sat w₂ ρv₂ ρs₂ := by
  obtain ⟨hl1, ha1, hv1, hs1⟩ := h1
  obtain ⟨hl2, ha2, hv2, hs2⟩ := h2
  have hw : w₁ = w₂ := List.ext_getElem (hl1.symm.trans hl2) fun k hk1 _ =>
    (ha1 k (hl1.symm ▸ hk1)).symm.trans (ha2 k (hl1.symm ▸ hk1))
  subst hw
  have hrv : ρv₁ = ρv₂ := funext fun i => Fin.ext (by
    have h := (hv1 (ρv₁ i).1 (hl1.symm ▸ (ρv₁ i).2) i).mpr rfl
    exact ((hv2 (ρv₁ i).1 (hl1.symm ▸ (ρv₁ i).2) i).mp h).symm)
  have hrs : ρs₁ = ρs₂ := funext fun X => Set.ext fun p =>
    (hs1 p.1 (hl1.symm ▸ p.2) X).symm.trans (hs2 p.1 (hl1.symm ▸ p.2) X)
  subst hrv; subst hrs; rfl

private lemma compLtMSO_accepts {α : Type u} (n m : ℕ) (i j : Fin n) (t : List (MSOTrack α n m)) :
    t ∈ (compLtMSO α n m i j).dfa.accepts ↔ ∃ p : Fin t.length,
      (t[p.1]).2.1 i = true ∧ ∀ q : Fin t.length, q ≤ p → (t[q.1]).2.1 j = false := by
  have h1 : ∀ u : List (MSOTrack α n m), (ltMSODFA α n m i j).evalFrom 1 u = 1 := fun u => by
    induction u with | nil => rfl | cons _ _ ih => simpa [DFA.evalFrom_cons, ltMSODFA] using ih
  have h2 : ∀ u : List (MSOTrack α n m), (ltMSODFA α n m i j).evalFrom 2 u = 2 := fun u => by
    induction u with | nil => rfl | cons _ _ ih => simpa [DFA.evalFrom_cons, ltMSODFA] using ih
  have h0 : ∀ u : List (MSOTrack α n m), (ltMSODFA α n m i j).evalFrom 0 u = 1 ↔
      ∃ p : Fin u.length, (u[p.1]).2.1 i = true ∧
        ∀ q : Fin u.length, q ≤ p → (u[q.1]).2.1 j = false := fun u => by
    induction u with
    | nil => simp
    | cons c u' ih =>
      rw [DFA.evalFrom_cons]
      have hs0 : (ltMSODFA α n m i j).step 0 c =
          if c.2.1 j then 2 else if c.2.1 i then 1 else 0 := rfl
      rw [hs0]; cases hj : c.2.1 j
      · cases hi : c.2.1 i
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
          exact ⟨fun ⟨p, ha, hb⟩ => ⟨p.succ, ha, fun q => Fin.cases (fun _ => hj)
            (fun q' hq => hb q' (Fin.succ_le_succ_iff.mp hq)) q⟩,
            fun ⟨p, ha, hb⟩ => Fin.cases (fun ha _ => by simp [hi] at ha) (fun p' ha hb =>
              ⟨p', ha, fun q' hq' => hb q'.succ (Fin.succ_le_succ_iff.mpr hq')⟩) p ha hb⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, h1, true_iff]
          exact ⟨0, hi, fun q hq => by rw [Fin.le_zero_iff.mp hq]; exact hj⟩
      · simp only [↓reduceIte, h2]
        exact ⟨fun h => absurd h (by decide),
          fun ⟨p, _, hp⟩ => by have := hp 0 (Fin.zero_le p); simp [hj] at this⟩
  change decide ((ltMSODFA α n m i j).evalFrom 0 t = 1) = true ↔ _
  rw [decide_eq_true_eq, h0]

private lemma msoCompile_accepts {α : Type u} [Fintype α] [DecidableEq α] :
    ∀ {n m : ℕ} (φ : WordMSO α n m) (t : List (MSOTrack α n m)),
      t ∈ (msoCompile φ).dfa.accepts ↔
        ∃ (w : List α) (ρv : Fin n → Fin w.length) (ρs : Fin m → Set (Fin w.length)),
          msoEncodes t w ρv ρs ∧ φ.Sat w ρv ρs := by
  intro n m φ
  induction φ with
  | @lt n m i j =>
    intro t
    rw [msoCompile, compAnd_accepts, compValidMSO_accepts, compLtMSO_accepts]
    constructor
    · rintro ⟨⟨w, ρv, ρs, henc⟩, p, hp1, hp2⟩
      obtain ⟨hl, ha, hv, hs⟩ := henc
      refine ⟨w, ρv, ρs, ⟨hl, ha, hv, hs⟩, ?_⟩
      rw [WordMSO.sat_lt]
      have hpi : (ρv i).1 = p.1 := (hv p.1 p.2 i).mp hp1
      by_contra hnot
      have hle : (⟨(ρv j).1, hl.symm ▸ (ρv j).2⟩ : Fin t.length) ≤ p := by
        change (ρv j).1 ≤ p.1; change ¬((ρv i).1 < (ρv j).1) at hnot; omega
      have hbad := hp2 ⟨(ρv j).1, hl.symm ▸ (ρv j).2⟩ hle
      have htrue := (hv (ρv j).1 (hl.symm ▸ (ρv j).2) j).mpr rfl
      simp [hbad] at htrue
    · rintro ⟨w, ρv, ρs, henc, hlt⟩
      rw [WordMSO.sat_lt] at hlt
      obtain ⟨hl, ha, hv, hs⟩ := henc
      refine ⟨⟨w, ρv, ρs, ⟨hl, ha, hv, hs⟩⟩, ⟨(ρv i).1, hl.symm ▸ (ρv i).2⟩,
        (hv (ρv i).1 (hl.symm ▸ (ρv i).2) i).mpr rfl, fun q hq => ?_⟩
      exact Bool.eq_false_iff.mpr fun ht => by
        have hqj := (hv q.1 q.2 j).mp ht
        change q.1 ≤ (ρv i).1 at hq; change (ρv i).1 < (ρv j).1 at hlt; omega
  | @eq n m i j =>
    intro t
    rw [msoCompile, compAnd_accepts, compValidMSO_accepts, compPred_accepts]
    constructor
    · rintro ⟨⟨w, ρv, ρs, henc⟩, hp⟩
      obtain ⟨hl, ha, hv, hs⟩ := henc
      refine ⟨w, ρv, ρs, ⟨hl, ha, hv, hs⟩, ?_⟩
      rw [WordMSO.sat_eq]; apply Fin.ext
      have hkt : (ρv i).1 < t.length := by rw [hl]; exact (ρv i).2
      have hmem := hp _ (List.getElem_mem hkt)
      have heq := decide_eq_true_eq.mp hmem
      have hi := (hv (ρv i).1 hkt i).mpr rfl
      exact ((hv (ρv i).1 hkt j).mp (heq.symm.trans hi)).symm
    · rintro ⟨w, ρv, ρs, henc, heq⟩
      rw [WordMSO.sat_eq] at heq
      obtain ⟨hl, ha, hv, hs⟩ := henc
      refine ⟨⟨w, ρv, ρs, ⟨hl, ha, hv, hs⟩⟩, fun c hc => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      simp only [decide_eq_true_eq]
      cases h1 : (t[k]'hk).2.1 i <;> cases h2 : (t[k]'hk).2.1 j <;> try rfl
      · have := (hv k hk j).mp h2; rw [← heq] at this
        have := (hv k hk i).mpr this; simp [h1] at this
      · have := (hv k hk i).mp h1; rw [heq] at this
        have := (hv k hk j).mpr this; simp [h2] at this
  | @letter n m a i =>
    intro t
    rw [msoCompile, compAnd_accepts, compValidMSO_accepts, compPred_accepts]
    constructor
    · rintro ⟨⟨w, ρv, ρs, henc⟩, hp⟩
      obtain ⟨hl, ha, hv, hs⟩ := henc
      refine ⟨w, ρv, ρs, ⟨hl, ha, hv, hs⟩, ?_⟩
      rw [WordMSO.sat_letter]
      have hkt : (ρv i).1 < t.length := hl.symm ▸ (ρv i).2
      have h1 := hp _ (List.getElem_mem hkt)
      have hi := (hv (ρv i).1 hkt i).mpr rfl
      simp only [hi, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
      exact (ha (ρv i).1 hkt).symm.trans h1
    · rintro ⟨w, ρv, ρs, henc, hla⟩
      rw [WordMSO.sat_letter] at hla
      obtain ⟨hl, ha, hv, hs⟩ := henc
      refine ⟨⟨w, ρv, ρs, ⟨hl, ha, hv, hs⟩⟩, fun c hc => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      cases hi : (t[k]'hk).2.1 i
      · simp
      · have hk' := (hv k hk i).mp hi
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
        rw [ha k hk]; simpa [← hk'] using hla
  | @mem n m i X =>
    intro t
    rw [msoCompile, compAnd_accepts, compValidMSO_accepts, compPred_accepts]
    constructor
    · rintro ⟨⟨w, ρv, ρs, henc⟩, hp⟩
      obtain ⟨hl, ha, hv, hs⟩ := henc
      refine ⟨w, ρv, ρs, ⟨hl, ha, hv, hs⟩, ?_⟩
      rw [WordMSO.sat_mem]
      have hkt : (ρv i).1 < t.length := hl.symm ▸ (ρv i).2
      have h1 := hp _ (List.getElem_mem hkt)
      have hi := (hv (ρv i).1 hkt i).mpr rfl
      simp only [hi, Bool.not_true, Bool.false_or] at h1
      simpa using (hs (ρv i).1 hkt X).mp h1
    · rintro ⟨w, ρv, ρs, henc, hm⟩
      rw [WordMSO.sat_mem] at hm
      obtain ⟨hl, ha, hv, hs⟩ := henc
      refine ⟨⟨w, ρv, ρs, ⟨hl, ha, hv, hs⟩⟩, fun c hc => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      cases hi : (t[k]'hk).2.1 i
      · simp
      · have hk' := (hv k hk i).mp hi
        simp only [Bool.not_true, Bool.false_or]
        refine (hs k hk X).mpr ?_
        have hfin : (⟨k, hl ▸ hk⟩ : Fin w.length) = ρv i := Fin.ext hk'.symm
        rwa [hfin]
  | @bot n m =>
    intro t; rw [msoCompile, compBot_accepts]
    exact ⟨False.elim, fun ⟨_, _, _, _, hf⟩ => (WordMSO.sat_bot _ _ _).mp hf⟩
  | @imp n m φ ψ ihφ ihψ =>
    intro t
    rw [msoCompile, compAnd_accepts, compValidMSO_accepts, compImp_accepts, ihφ, ihψ]
    constructor
    · rintro ⟨⟨w, ρv, ρs, henc⟩, himp⟩
      refine ⟨w, ρv, ρs, henc, (WordMSO.sat_imp _ _ _ _ _).mpr fun hφ => ?_⟩
      obtain ⟨w', ρv', ρs', henc', hψ'⟩ := himp ⟨w, ρv, ρs, henc, hφ⟩
      exact (msoEncodes_sat_iff henc henc').mpr hψ'
    · rintro ⟨w, ρv, ρs, henc, himp⟩
      rw [WordMSO.sat_imp] at himp
      refine ⟨⟨w, ρv, ρs, henc⟩, fun ⟨w', ρv', ρs', henc', hφ'⟩ => ?_⟩
      exact ⟨w, ρv, ρs, henc, himp ((msoEncodes_sat_iff henc henc').mpr hφ')⟩
  | @exFO n m φ ih =>
    intro t
    rw [msoCompile, compProj_accepts]; simp only [ih]
    constructor
    · rintro ⟨t', rfl, w, ρv', ρs, ⟨hl, ha, hv, hs⟩, hsat⟩
      refine ⟨w, Fin.tail ρv', ρs, ⟨by simpa using hl, fun k hk => ?_, fun k hk i => ?_,
        fun k hk X => ?_⟩, (WordMSO.sat_exFO _ _ _ _).mpr
        ⟨ρv' 0, by simpa [Fin.cons_self_tail] using hsat⟩⟩
      · have hkt : k < t'.length := by simpa using hk
        simpa [List.getElem_map] using ha k hkt
      · have hkt : k < t'.length := by simpa using hk
        simp only [List.getElem_map, Fin.tail]; exact hv k hkt i.succ
      · have hkt : k < t'.length := by simpa using hk
        simpa [List.getElem_map] using hs k hkt X
    · rintro ⟨w, ρv, ρs, ⟨hl, ha, hv, hs⟩, hsat⟩
      obtain ⟨p, hsat⟩ := (WordMSO.sat_exFO _ _ _ _).mp hsat
      let t' : List (MSOTrack α (n + 1) m) :=
        List.ofFn fun k : Fin t.length =>
          ((t[k]).1, Fin.cons (decide (p.1 = k.1)) (t[k]).2.1, (t[k]).2.2)
      refine ⟨t', ?_, w, Fin.cons p ρv, ρs,
        ⟨by simpa [t'] using hl, fun k hk => ?_, fun k hk i => ?_, fun k hk X => ?_⟩, hsat⟩
      · refine List.ext_getElem (by simp [t']) fun k hk _ => by simp [t']
      · have hkt : k < t.length := by simpa [t'] using hk
        simpa [t'] using ha k hkt
      · have hkt : k < t.length := by simpa [t'] using hk
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [t']
        · simpa [t'] using hv k hkt i'
      · have hkt : k < t.length := by simpa [t'] using hk
        simpa [t'] using hs k hkt X
  | @exSO n m φ ih =>
    intro t
    rw [msoCompile, compProj_accepts]; simp only [ih]
    constructor
    · rintro ⟨t', rfl, w, ρv, ρs', ⟨hl, ha, hv, hs⟩, hsat⟩
      refine ⟨w, ρv, Fin.tail ρs', ⟨by simpa using hl, fun k hk => ?_, fun k hk i => ?_,
        fun k hk X => ?_⟩, (WordMSO.sat_exSO _ _ _ _).mpr
        ⟨ρs' 0, by simpa [Fin.cons_self_tail] using hsat⟩⟩
      · have hkt : k < t'.length := by simpa using hk
        simpa [List.getElem_map] using ha k hkt
      · have hkt : k < t'.length := by simpa using hk
        simpa [List.getElem_map] using hv k hkt i
      · have hkt : k < t'.length := by simpa using hk
        simp only [List.getElem_map, Fin.tail]; exact hs k hkt X.succ
    · rintro ⟨w, ρv, ρs, ⟨hl, ha, hv, hs⟩, hsat⟩
      obtain ⟨S, hsat⟩ := (WordMSO.sat_exSO _ _ _ _).mp hsat
      classical
      let t' : List (MSOTrack α n (m + 1)) :=
        List.ofFn fun k : Fin t.length =>
          ((t[k]).1, (t[k]).2.1, Fin.cons (decide (⟨k.1, hl ▸ k.2⟩ ∈ S)) (t[k]).2.2)
      refine ⟨t', ?_, w, ρv, Fin.cons S ρs,
        ⟨by simpa [t'] using hl, fun k hk => ?_, fun k hk i => ?_, fun k hk X => ?_⟩, hsat⟩
      · refine List.ext_getElem (by simp [t']) fun k hk _ => by simp [t']
      · have hkt : k < t.length := by simpa [t'] using hk
        simpa [t'] using ha k hkt
      · have hkt : k < t.length := by simpa [t'] using hk
        simpa [t'] using hv k hkt i
      · have hkt : k < t.length := by simpa [t'] using hk
        refine Fin.cases ?_ (fun X' => ?_) X
        · simp [t']
        · simpa [t'] using hs k hkt X'

/-- Computable satisfiability decision procedure for closed `WordMSO` sentences over any finite
alphabet. -/
def wordMSOSatDecide {α : Type u} [Fintype α] [DecidableEq α] (φ : WordMSO α 0 0) : Bool :=
  dfaNonemptyBool (compProj Prod.fst (msoCompile φ))

/-- Soundness and completeness of `wordMSOSatDecide`. -/
theorem wordMSOSatDecide_eq_true_iff {α : Type u} [Fintype α] [DecidableEq α]
    (φ : WordMSO α 0 0) :
    wordMSOSatDecide φ = true ↔ ∃ w : List α, φ.Sat w Fin.elim0 Fin.elim0 := by
  rw [wordMSOSatDecide, dfaNonemptyBool_eq_true_iff]
  simp only [compProj_accepts, msoCompile_accepts]
  constructor
  · rintro ⟨w, t, rfl, w', ρv', ρs', ⟨hl, ha, _, _⟩, hsat⟩
    have hw : w' = t.map Prod.fst := List.ext_getElem (by simpa using hl.symm) fun k hk _ => by
      have hkt : k < t.length := by rw [hl]; exact hk
      simpa using (ha k hkt).symm
    subst hw
    have hv : ρv' = Fin.elim0 := funext fun i => i.elim0
    have hs : ρs' = Fin.elim0 := funext fun X => X.elim0
    subst hv; subst hs
    exact ⟨t.map Prod.fst, hsat⟩
  · rintro ⟨w, hsat⟩
    let t : List (MSOTrack α 0 0) := w.map fun a => (a, Fin.elim0, Fin.elim0)
    refine ⟨w, t, by simp [t, Function.comp_def], w, Fin.elim0, Fin.elim0,
      ⟨by simp [t], fun k hk => by simp [t], fun _ _ i => i.elim0, fun _ _ X => X.elim0⟩, hsat⟩

/-- Computable `Decidable` witness for closed `WordMSO` satisfiability. -/
def decidableWordMSOSat {α : Type u} [Fintype α] [DecidableEq α] (φ : WordMSO α 0 0) :
    Decidable (∃ w : List α, φ.Sat w Fin.elim0 Fin.elim0) :=
  decidable_of_iff (wordMSOSatDecide φ = true) (wordMSOSatDecide_eq_true_iff φ)

/-! ## Section 5: Headline Decidability Theorem and Concrete Witnesses -/

/-- **WS1S Decidability via Automata Closure**:
1. Closed `WS1S` sentences are computably decidable via `ws1sDecide`.
2. Every `WS1S` formula defines a regular language of bit-vector valuation encodings (closure of
   regular languages under Boolean operations, projection, and trailing-zero saturation).
3. Satisfiability of closed `WordMSO` sentences over any finite alphabet is computably decidable
   via `wordMSOSatDecide`. -/
theorem weakS1S_decidable_automataClosure :
    (∀ φ : WS1SFormula 0 0, ws1sDecide φ = true ↔ φ.Sat Fin.elim0 Fin.elim0) ∧
    (∀ {n m : ℕ} (φ : WS1SFormula n m), φ.lang.IsRegular) ∧
    (∀ {α : Type u} [Fintype α] [DecidableEq α] (φ : WordMSO α 0 0),
      wordMSOSatDecide φ = true ↔ ∃ w : List α, φ.Sat w Fin.elim0 Fin.elim0) :=
  ⟨ws1sDecide_eq_true_iff, fun φ => ws1sFormula_lang_isRegular φ,
   fun φ => wordMSOSatDecide_eq_true_iff φ⟩

private theorem ws1s_forall_exists_succ_witness :
    let φ : WS1SFormula 0 0 := .allFO (.exFO (.succ 1 0))
    ws1sDecide φ = true ∧ φ.Sat Fin.elim0 Fin.elim0 := by
  intro φ
  have hsat : φ.Sat Fin.elim0 Fin.elim0 := by simp [φ]
  exact ⟨(ws1sDecide_eq_true_iff φ).mpr hsat, hsat⟩

private theorem ws1s_exists_lt_self_false_witness :
    let φ : WS1SFormula 0 0 := .exFO (.lt 0 0)
    ws1sDecide φ = false ∧ ¬ φ.Sat Fin.elim0 Fin.elim0 := by
  intro φ
  have hnsat : ¬ φ.Sat Fin.elim0 Fin.elim0 := by simp [φ]
  exact ⟨Bool.eq_false_iff.mpr fun h => hnsat ((ws1sDecide_eq_true_iff φ).mp h), hnsat⟩

private theorem ws1s_exists_finset_zero_witness :
    let φ : WS1SFormula 0 0 := .exSO (.exFO (WS1SFormula.and (.zero 0) (.mem 0 0)))
    ws1sDecide φ = true ∧ φ.Sat Fin.elim0 Fin.elim0 := by
  intro φ
  have hsat : φ.Sat Fin.elim0 Fin.elim0 := by
    simp only [φ, WS1SFormula.sat_exSO, WS1SFormula.sat_exFO, WS1SFormula.sat_and,
      WS1SFormula.sat_zero, WS1SFormula.sat_mem, Fin.cons_zero]
    exact ⟨{0}, 0, rfl, Finset.mem_singleton_self 0⟩
  exact ⟨(ws1sDecide_eq_true_iff φ).mpr hsat, hsat⟩

private theorem wordMSOSatDecide_bool_witness :
    wordMSOSatDecide (.exFO (.letter true 0) : WordMSO Bool 0 0) = true ∧
    wordMSOSatDecide (.exFO (.lt 0 0) : WordMSO Bool 0 0) = false := by
  refine ⟨(wordMSOSatDecide_eq_true_iff _).mpr ⟨[true], ?_⟩,
    Bool.eq_false_iff.mpr fun h => ?_⟩
  · rw [WordMSO.sat_exFO]; exact ⟨0, (WordMSO.sat_letter _ _ _ _ _).mpr rfl⟩
  · obtain ⟨w, hw⟩ := (wordMSOSatDecide_eq_true_iff _).mp h
    obtain ⟨p, hp⟩ := (WordMSO.sat_exFO _ _ _ _).mp hw
    exact lt_irrefl p ((WordMSO.sat_lt _ _ _ _ _).mp hp)

end PaperLib.Logic.KripkeJoyalGentzenBuchi
