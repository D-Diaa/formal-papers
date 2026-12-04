/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import PaperLib.Logic.Substructural.GirardPhaseQuantale.PhaseSpaceSoundness
public import Mathlib.GroupTheory.FreeGroup.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Order.Basic
import Mathlib.Order.CompleteLattice.Basic

/-!
# Associative Lambek Calculus and Girard Exponential Phase Semantics

This module develops the associative Lambek calculus ($\mathrm{L}$) alongside Girard's
$!$-exponential translation of intuitionistic propositional calculus ($\mathrm{IPC}$) into
classical multiplicative–additive–exponential linear logic ($\mathrm{MELL}$) and commutative
Girard phase semantics under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.Substructural.LambekFormula`,
  `PaperLib.Logic.Substructural.LambekDeriv`,
  `PaperLib.Logic.Substructural.lambekSeqSize`,
  `PaperLib.Logic.Substructural.decideLambek`: formulas, non-empty antecedent sequent calculus, and
  bounded proof-search decision procedure for the associative Lambek calculus $\mathrm{L}$.
* `PaperLib.Logic.Substructural.lambekFreeGroupEval`: Pentus free-group evaluation into
  `FreeGroup α`.
* `PaperLib.Logic.Substructural.girardTrans`: Girard's $!$-exponential translation embedding
  `IntFormula α` into `LinearFormula α`.

## Main results

* `PaperLib.Logic.Substructural.lambekDeriv_ne_nil`,
  `PaperLib.Logic.Substructural.lambek_cutElimination`,
  `PaperLib.Logic.Substructural.decideLambek_iff`: non-empty antecedent invariant, syntactic
  Gentzen cut-elimination, and proof-search decidability for $\mathrm{L}$.
* `PaperLib.Logic.Substructural.lambekFreeGroupEval_sound`,
  `PaperLib.Logic.Substructural.lambek_not_comm_freeGroup`,
  `PaperLib.Logic.Substructural.lambek_freeGroup_converse_fails`,
  `PaperLib.Logic.Substructural.lambekCalculus_pentusFreeGroup_decidable`: Pentus free-group
  soundness, non-commutativity, resource sensitivity, and packaged metatheory of $\mathrm{L}$.
* `PaperLib.Logic.Substructural.intProvable_girard_sound`,
  `PaperLib.Logic.Substructural.intProvable_empty_girard_seqProves`,
  `PaperLib.Logic.Substructural.seqProves_lolli_refl`,
  `PaperLib.Logic.Substructural.intProvable_double_neg_girard_seqProves`,
  `PaperLib.Logic.Substructural.exists_nonIdempotent_phaseExpSubmonoid`,
  `PaperLib.Logic.Substructural.girardPhaseSpace_orthogonality_complete`: phase-space and syntactic
  soundness of Girard's $!$-translation of $\mathrm{IPC}$ into $\mathrm{MELL}$, non-idempotent
  exponential phase submonoid construction, and unified Girard phase-space characterization.

## References

* J. Lambek, *The mathematics of sentence structure*, The American Mathematical Monthly **65**
  (1958), no. 3, 154–170, doi:10.1080/00029890.1958.11989160.
* M. Pentus, *Models for the Lambek calculus*, Annals of Pure and Applied Logic **75** (1995),
  no. 1–2, 179–213, doi:10.1016/0168-0072(94)00063-9.
* J.-Y. Girard, *Linear logic*, Theoretical Computer Science **50** (1987), no. 1, 1–101,
  doi:10.1016/0304-3975(87)90045-4, Zbl 0625.03037.
* W. Buszkowski, *Completeness results for Lambek syntactic calculus*, Zeitschrift für
  mathematische Logik und Grundlagen der Mathematik **32** (1986), 13–28,
  doi:10.1002/malq.19860320104.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, Vol. 151, Elsevier
  (2007), doi:10.1016/S0049-237X(07)X8002-9.

## Tags

Lambek calculus, linear logic, Girard phase semantics, cut elimination, free group
-/

public section

open Logic.KleeneGirardHenkin
open scoped Pointwise

namespace PaperLib.Logic.Substructural

universe u v

/-! ### Private List Splitting Helpers -/

private theorem list_split_elem {α : Type*} {l₁ l₂ Γ₁ Γ₂ : List α} {a : α}
    (h : l₁ ++ l₂ = Γ₁ ++ [a] ++ Γ₂) :
    (∃ m, l₁ = Γ₁ ++ [a] ++ m ∧ Γ₂ = m ++ l₂) ∨
    (∃ m, l₂ = m ++ [a] ++ Γ₂ ∧ Γ₁ = l₁ ++ m) := by
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · exact Or.inr ⟨m, by simpa [List.append_assoc] using hm, rfl⟩
  · cases m with
    | nil => exact Or.inr ⟨[], by simpa using hm.symm, by simp⟩
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at hm; exact Or.inl ⟨xs, by simp [hm.1], hm.2⟩

private theorem list_mid_eq_mid {α : Type*} {l₁ l₂ Γ₁ Γ₂ : List α} {p a : α}
    (h : l₁ ++ [p] ++ l₂ = Γ₁ ++ [a] ++ Γ₂) :
    (∃ m, Γ₁ = l₁ ++ [p] ++ m ∧ l₂ = m ++ [a] ++ Γ₂) ∨ (l₁ = Γ₁ ∧ p = a ∧ l₂ = Γ₂) ∨
    (∃ m, l₁ = Γ₁ ++ [a] ++ m ∧ Γ₂ = m ++ [p] ++ l₂) := by
  have h' : l₁ ++ (p :: l₂) = Γ₁ ++ [a] ++ Γ₂ := by simpa [List.append_assoc] using h
  rcases list_split_elem h' with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
  · exact Or.inr (Or.inr ⟨m, hm1, by simpa [List.append_assoc] using hm2⟩)
  · cases m with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hm1
      exact Or.inr (Or.inl ⟨by simpa using hm2.symm, hm1.1, hm1.2⟩)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at hm1
      exact Or.inl ⟨ys, by simp [hm2, hm1.1, List.append_assoc], hm1.2⟩

private def listSplits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => ([], x :: xs) :: (listSplits xs).map fun p => (x :: p.1, p.2)

private theorem mem_listSplits_iff {α : Type*} :
    ∀ {l l₁ l₂ : List α}, (l₁, l₂) ∈ listSplits l ↔ l₁ ++ l₂ = l
  | [], _, _ => by simp [listSplits]
  | x :: xs, l₁, l₂ => by
      simp only [listSplits, List.mem_cons, List.mem_map, Prod.mk.injEq, Prod.exists]
      refine ⟨fun h => h.elim (by rintro ⟨rfl, rfl⟩; rfl)
        (by rintro ⟨a, b, hab, rfl, rfl⟩; rw [← (mem_listSplits_iff (l := xs)).mp hab]; rfl),
        fun h => ?_⟩
      cases l₁ with
      | nil => exact Or.inl ⟨rfl, by simpa using h⟩
      | cons _ ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact Or.inr ⟨ys, l₂, (mem_listSplits_iff (l := xs)).mpr h.2, by simp [h.1], rfl⟩

private def listElemSplits {α : Type*} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (listElemSplits xs).map fun t => (x :: t.1, t.2.1, t.2.2)

private theorem mem_listElemSplits_iff {α : Type*} :
    ∀ {l l₁ l₂ : List α} {a : α}, (l₁, a, l₂) ∈ listElemSplits l ↔ l₁ ++ [a] ++ l₂ = l
  | [], _, _, _ => by simp [listElemSplits]
  | x :: xs, l₁, l₂, a => by
      simp only [listElemSplits, List.mem_cons, List.mem_map, Prod.mk.injEq, Prod.exists]
      refine ⟨fun h => h.elim (by rintro ⟨rfl, rfl, rfl⟩; rfl)
        (by rintro ⟨u, y, v, huv, rfl, rfl, rfl⟩
            rw [← (mem_listElemSplits_iff (l := xs)).mp huv]; rfl), fun h => ?_⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact Or.inl ⟨rfl, h.1, h.2⟩
      | cons _ ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact Or.inr ⟨ys, a, l₂, (mem_listElemSplits_iff (l := xs)).mpr h.2,
          by simp [h.1], rfl, rfl⟩

/-! ### Associative Lambek Calculus L and Free-Group Interpretation -/

/-- Formulas of the associative Lambek calculus ($\mathrm{L}$) over atoms `α`. -/
inductive LambekFormula (α : Type u) : Type u
  | atom (a : α) | mul (A B : LambekFormula α)
  | ldiv (A B : LambekFormula α) | rdiv (A B : LambekFormula α)
  deriving DecidableEq

namespace LambekFormula

variable {α : Type u}

/-- Syntactic size (node count) of a `LambekFormula`, strictly positive on every formula. -/
@[expose] def size : LambekFormula α → ℕ
  | .atom _ => 1
  | .mul A B | .ldiv A B | .rdiv A B => A.size + B.size + 1

/-- Every `LambekFormula` has positive size. -/
theorem size_pos : ∀ A : LambekFormula α, 0 < A.size
  | .atom _ => Nat.zero_lt_one
  | .mul _ _ | .ldiv _ _ | .rdiv _ _ => Nat.succ_pos _

end LambekFormula

/-- Non-empty antecedent sequent calculus for the associative Lambek calculus $\mathrm{L}$,
parameterized by `bCut : Bool`. -/
inductive LambekDeriv (bCut : Bool) {α : Type u} :
    List (LambekFormula α) → LambekFormula α → Prop
  | ax (A : LambekFormula α) : LambekDeriv bCut [A] A
  | mulL {Γ₁ Γ₂} {A B C : LambekFormula α} :
      LambekDeriv bCut (Γ₁ ++ [A, B] ++ Γ₂) C → LambekDeriv bCut (Γ₁ ++ [A.mul B] ++ Γ₂) C
  | mulR {Γ₁ Γ₂} {A B : LambekFormula α} :
      LambekDeriv bCut Γ₁ A → LambekDeriv bCut Γ₂ B → LambekDeriv bCut (Γ₁ ++ Γ₂) (A.mul B)
  | ldivL {Γ₁ Δ Γ₂} {A B C : LambekFormula α} :
      LambekDeriv bCut Δ A → LambekDeriv bCut (Γ₁ ++ [B] ++ Γ₂) C →
      LambekDeriv bCut (Γ₁ ++ Δ ++ [A.ldiv B] ++ Γ₂) C
  | ldivR {Γ} {A B : LambekFormula α} (hΓ : Γ ≠ []) :
      LambekDeriv bCut (A :: Γ) B → LambekDeriv bCut Γ (A.ldiv B)
  | rdivL {Γ₁ Δ Γ₂} {A B C : LambekFormula α} :
      LambekDeriv bCut Δ A → LambekDeriv bCut (Γ₁ ++ [B] ++ Γ₂) C →
      LambekDeriv bCut (Γ₁ ++ [B.rdiv A] ++ Δ ++ Γ₂) C
  | rdivR {Γ} {A B : LambekFormula α} (hΓ : Γ ≠ []) :
      LambekDeriv bCut (Γ ++ [A]) B → LambekDeriv bCut Γ (B.rdiv A)
  | cut {Γ₁ Δ Γ₂} {A C : LambekFormula α} (hcut : bCut = true) :
      LambekDeriv bCut Δ A → LambekDeriv bCut (Γ₁ ++ [A] ++ Γ₂) C →
      LambekDeriv bCut (Γ₁ ++ Δ ++ Γ₂) C

private inductive LambekTree (bCut : Bool) {α : Type u} :
    List (LambekFormula α) → LambekFormula α → Type u
  | ax (A : LambekFormula α) : LambekTree bCut [A] A
  | mulL {Γ₁ Γ₂} {A B C : LambekFormula α} :
      LambekTree bCut (Γ₁ ++ [A, B] ++ Γ₂) C → LambekTree bCut (Γ₁ ++ [A.mul B] ++ Γ₂) C
  | mulR {Γ₁ Γ₂} {A B : LambekFormula α} :
      LambekTree bCut Γ₁ A → LambekTree bCut Γ₂ B → LambekTree bCut (Γ₁ ++ Γ₂) (A.mul B)
  | ldivL {Γ₁ Δ Γ₂} {A B C : LambekFormula α} :
      LambekTree bCut Δ A → LambekTree bCut (Γ₁ ++ [B] ++ Γ₂) C →
      LambekTree bCut (Γ₁ ++ Δ ++ [A.ldiv B] ++ Γ₂) C
  | ldivR {Γ} {A B : LambekFormula α} (hΓ : Γ ≠ []) :
      LambekTree bCut (A :: Γ) B → LambekTree bCut Γ (A.ldiv B)
  | rdivL {Γ₁ Δ Γ₂} {A B C : LambekFormula α} :
      LambekTree bCut Δ A → LambekTree bCut (Γ₁ ++ [B] ++ Γ₂) C →
      LambekTree bCut (Γ₁ ++ [B.rdiv A] ++ Δ ++ Γ₂) C
  | rdivR {Γ} {A B : LambekFormula α} (hΓ : Γ ≠ []) :
      LambekTree bCut (Γ ++ [A]) B → LambekTree bCut Γ (B.rdiv A)
  | cut {Γ₁ Δ Γ₂} {A C : LambekFormula α} (hcut : bCut = true) :
      LambekTree bCut Δ A → LambekTree bCut (Γ₁ ++ [A] ++ Γ₂) C →
      LambekTree bCut (Γ₁ ++ Δ ++ Γ₂) C

private def LambekTree.height {bCut : Bool} {α : Type u} :
    ∀ {Γ : List (LambekFormula α)} {A : LambekFormula α}, LambekTree bCut Γ A → ℕ
  | _, _, .ax _ => 1
  | _, _, .mulL d | _, _, .ldivR _ d | _, _, .rdivR _ d => d.height + 1
  | _, _, .mulR d₁ d₂ | _, _, .ldivL d₁ d₂ | _, _, .rdivL d₁ d₂
  | _, _, .cut _ d₁ d₂ => max d₁.height d₂.height + 1

private theorem LambekTree.ne_nil {bCut : Bool} {α : Type u}
    {Γ : List (LambekFormula α)} {A : LambekFormula α} (d : LambekTree bCut Γ A) : Γ ≠ [] := by
  induction d with
  | ax _ | mulL _ | ldivL _ _ | rdivL _ _ => simp
  | ldivR hΓ _ | rdivR hΓ _ => exact hΓ
  | mulR _ _ ih₁ _ => exact List.append_ne_nil_of_left_ne_nil ih₁ _
  | cut _ _ _ ih₁ _ =>
      intro heq; exact ih₁ (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp heq).1).2

private theorem LambekTree.toDeriv {bCut : Bool} {α : Type u} :
    ∀ {Γ : List (LambekFormula α)} {A : LambekFormula α},
      LambekTree bCut Γ A → LambekDeriv bCut Γ A
  | _, _, .ax A => .ax A | _, _, .mulL d => .mulL d.toDeriv
  | _, _, .mulR d₁ d₂ => .mulR d₁.toDeriv d₂.toDeriv
  | _, _, .ldivL d₁ d₂ => .ldivL d₁.toDeriv d₂.toDeriv
  | _, _, .ldivR hΓ d => .ldivR hΓ d.toDeriv | _, _, .rdivR hΓ d => .rdivR hΓ d.toDeriv
  | _, _, .rdivL d₁ d₂ => .rdivL d₁.toDeriv d₂.toDeriv
  | _, _, .cut hc d₁ d₂ => .cut hc d₁.toDeriv d₂.toDeriv

private theorem lambekTree_iff_deriv {bCut : Bool} {α : Type u}
    {Γ : List (LambekFormula α)} {A : LambekFormula α} :
    Nonempty (LambekTree bCut Γ A) ↔ LambekDeriv bCut Γ A := by
  refine ⟨fun ⟨d⟩ => d.toDeriv, fun h => ?_⟩
  induction h with
  | ax A => exact ⟨.ax A⟩ | mulL _ ih => exact let ⟨d⟩ := ih; ⟨.mulL d⟩
  | mulR _ _ ih₁ ih₂ => exact let ⟨d₁⟩ := ih₁; let ⟨d₂⟩ := ih₂; ⟨.mulR d₁ d₂⟩
  | ldivL _ _ ih₁ ih₂ => exact let ⟨d₁⟩ := ih₁; let ⟨d₂⟩ := ih₂; ⟨.ldivL d₁ d₂⟩
  | ldivR hΓ _ ih => exact let ⟨d⟩ := ih; ⟨.ldivR hΓ d⟩
  | rdivL _ _ ih₁ ih₂ => exact let ⟨d₁⟩ := ih₁; let ⟨d₂⟩ := ih₂; ⟨.rdivL d₁ d₂⟩
  | rdivR hΓ _ ih => exact let ⟨d⟩ := ih; ⟨.rdivR hΓ d⟩
  | cut hc _ _ ih₁ ih₂ => exact let ⟨d₁⟩ := ih₁; let ⟨d₂⟩ := ih₂; ⟨.cut hc d₁ d₂⟩

/-- Every derivable Lambek sequent has a non-empty antecedent. -/
theorem lambekDeriv_ne_nil {bCut : Bool} {α : Type u}
    {Γ : List (LambekFormula α)} {A : LambekFormula α} (h : LambekDeriv bCut Γ A) : Γ ≠ [] :=
  let ⟨t⟩ := lambekTree_iff_deriv.mpr h; t.ne_nil

private theorem lambekCutAdm {α : Type u}
    (w h : ℕ) {Δ Γ Γ₁ Γ₂ : List (LambekFormula α)} {A C : LambekFormula α}
    (d₁ : LambekTree false Δ A) (d₂ : LambekTree false Γ C)
    (hΓ : Γ = Γ₁ ++ [A] ++ Γ₂) (hw : A.size ≤ w) (hh : d₁.height + d₂.height ≤ h) :
    Nonempty (LambekTree false (Γ₁ ++ Δ ++ Γ₂) C) := by
  have goRight : ∀ {Δ₀ : List (LambekFormula α)} {A₀ : LambekFormula α}
      (d₁₀ : LambekTree false Δ₀ A₀),
      Γ = Γ₁ ++ [A₀] ++ Γ₂ → A₀.size ≤ w → d₁₀.height + d₂.height ≤ h →
      (∀ {P Q}, A₀ = P.mul Q →
        ∃ Δ₁ Δ₂, Nonempty (LambekTree false Δ₁ P) ∧
          Nonempty (LambekTree false Δ₂ Q) ∧ Δ₀ = Δ₁ ++ Δ₂) →
      (∀ {P Q}, A₀ = P.ldiv Q → Nonempty (LambekTree false (P :: Δ₀) Q)) →
      (∀ {P Q}, A₀ = Q.rdiv P → Nonempty (LambekTree false (Δ₀ ++ [P]) Q)) →
      Nonempty (LambekTree false (Γ₁ ++ Δ₀ ++ Γ₂) C) := by
    intro Δ₀ A₀ d₁₀ hΓ₀ hw₀ hh₀ hMul hLdiv hRdiv
    have hCtxNe₀ : Γ₁ ++ Δ₀ ++ Γ₂ ≠ [] := fun heq =>
      d₁₀.ne_nil (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp heq).1).2
    match d₂ with
    | .ax C =>
        have hlen := congrArg List.length hΓ₀
        simp only [List.length_singleton, List.length_append] at hlen
        have h1 : Γ₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
        have h2 : Γ₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst h1 h2; simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at hΓ₀
        subst hΓ₀; simpa using (⟨d₁₀⟩ : Nonempty _)
    | .mulL (Γ₁ := L₁) (Γ₂ := L₂) (A := P) (B := Q) d₂' =>
        rcases list_mid_eq_mid hΓ₀ with ⟨m, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨m, rfl, rfl⟩
        · obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := L₁ ++ [P, Q] ++ m) (Γ₂ := Γ₂)
            (by simp [List.append_assoc]) hw₀ (by simp [LambekTree.height] at hh₀; omega)
          have r' : LambekTree false (L₁ ++ [P, Q] ++ (m ++ Δ₀ ++ Γ₂)) C := by
            simpa [List.append_assoc] using r
          simpa [List.append_assoc] using (⟨LambekTree.mulL r'⟩ : Nonempty _)
        · obtain ⟨Δ₁, Δ₂, ⟨d₁a⟩, ⟨d₁b⟩, rfl⟩ := hMul hEq.symm
          have : P.size < A₀.size := by rw [← hEq]; simp [LambekFormula.size]; omega
          have : Q.size < A₀.size := by rw [← hEq]; simp [LambekFormula.size]; omega
          obtain ⟨r1⟩ := lambekCutAdm Q.size (d₁b.height + d₂'.height) d₁b d₂'
            (Γ₁ := L₁ ++ [P]) (Γ₂ := L₂) (by simp [List.append_assoc]) le_rfl le_rfl
          obtain ⟨r2⟩ := lambekCutAdm P.size (d₁a.height + r1.height) d₁a r1
            (Γ₁ := L₁) (Γ₂ := Δ₂ ++ L₂) (by simp [List.append_assoc]) le_rfl le_rfl
          simpa [List.append_assoc] using (⟨r2⟩ : Nonempty _)
        · obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := Γ₁) (Γ₂ := m ++ [P, Q] ++ L₂)
            (by simp [List.append_assoc]) hw₀ (by simp [LambekTree.height] at hh₀; omega)
          have r' : LambekTree false ((Γ₁ ++ Δ₀ ++ m) ++ [P, Q] ++ L₂) C := by
            simpa [List.append_assoc] using r
          simpa [List.append_assoc] using (⟨LambekTree.mulL r'⟩ : Nonempty _)
    | .mulR (Γ₁ := L₁) (Γ₂ := L₂) d₂a d₂b =>
        rcases list_split_elem hΓ₀ with ⟨m, hm1, rfl⟩ | ⟨m, hm1, rfl⟩
        · obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂a (Γ₁ := Γ₁) (Γ₂ := m) hm1 hw₀
            (by simp [LambekTree.height] at hh₀; omega)
          simpa [List.append_assoc] using (⟨r.mulR d₂b⟩ : Nonempty _)
        · obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := m) (Γ₂ := Γ₂) hm1 hw₀
            (by simp [LambekTree.height] at hh₀; omega)
          simpa [List.append_assoc] using (⟨d₂a.mulR r⟩ : Nonempty _)
    | .ldivL (Γ₁ := L₁) (Δ := Θ) (Γ₂ := L₂) (A := P) (B := Q) d₂a d₂b =>
        have hΓ' : (L₁ ++ Θ) ++ [P.ldiv Q] ++ L₂ = Γ₁ ++ [A₀] ++ Γ₂ := by
          simpa [List.append_assoc] using hΓ₀
        rcases list_mid_eq_mid hΓ' with ⟨m, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨m, hm1, rfl⟩
        · obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := L₁ ++ [Q] ++ m) (Γ₂ := Γ₂)
            (by simp [List.append_assoc]) hw₀ (by simp [LambekTree.height] at hh₀; omega)
          have r' : LambekTree false (L₁ ++ [Q] ++ (m ++ Δ₀ ++ Γ₂)) C := by
            simpa [List.append_assoc] using r
          simpa [List.append_assoc] using (⟨LambekTree.ldivL d₂a r'⟩ : Nonempty _)
        · obtain ⟨d₁'⟩ := hLdiv hEq.symm
          have : P.size < A₀.size := by rw [← hEq]; simp [LambekFormula.size]; omega
          have : Q.size < A₀.size := by rw [← hEq]; simp [LambekFormula.size]; omega
          obtain ⟨r1⟩ := lambekCutAdm P.size (d₂a.height + d₁'.height) d₂a d₁'
            (Γ₁ := []) (Γ₂ := Δ₀) (by simp) le_rfl le_rfl
          obtain ⟨r2⟩ := lambekCutAdm Q.size (r1.height + d₂b.height) r1 d₂b
            (Γ₁ := L₁) (Γ₂ := L₂) rfl le_rfl le_rfl
          simpa [List.append_assoc] using (⟨r2⟩ : Nonempty _)
        · rcases list_split_elem hm1 with ⟨k, hk1, rfl⟩ | ⟨k, hk1, rfl⟩
          · obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := Γ₁) (Γ₂ := k ++ [Q] ++ L₂)
              (by rw [hk1]; simp [List.append_assoc]) hw₀
              (by simp [LambekTree.height] at hh₀; omega)
            have r' : LambekTree false ((Γ₁ ++ Δ₀ ++ k) ++ [Q] ++ L₂) C := by
              simpa [List.append_assoc] using r
            simpa [List.append_assoc] using (⟨LambekTree.ldivL d₂a r'⟩ : Nonempty _)
          · obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂a (Γ₁ := k) (Γ₂ := m) hk1 hw₀
              (by simp [LambekTree.height] at hh₀; omega)
            simpa [List.append_assoc] using (⟨LambekTree.ldivL r d₂b⟩ : Nonempty _)
    | .ldivR (A := P) _ d₂' =>
        obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := P :: Γ₁) (Γ₂ := Γ₂)
          (by simp [hΓ₀]) hw₀ (by simp [LambekTree.height] at hh₀; omega)
        exact ⟨LambekTree.ldivR hCtxNe₀ (by simpa using r)⟩
    | .rdivL (Γ₁ := L₁) (Δ := Θ) (Γ₂ := L₂) (A := P) (B := Q) d₂a d₂b =>
        have hΓ' : L₁ ++ [Q.rdiv P] ++ (Θ ++ L₂) = Γ₁ ++ [A₀] ++ Γ₂ := by
          simpa [List.append_assoc] using hΓ₀
        rcases list_mid_eq_mid hΓ' with ⟨m, rfl, hm2⟩ | ⟨rfl, hEq, rfl⟩ | ⟨m, rfl, rfl⟩
        · rcases list_split_elem hm2 with ⟨k, hk1, rfl⟩ | ⟨k, hk1, rfl⟩
          · obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂a (Γ₁ := m) (Γ₂ := k) hk1 hw₀
              (by simp [LambekTree.height] at hh₀; omega)
            simpa [List.append_assoc] using (⟨LambekTree.rdivL r d₂b⟩ : Nonempty _)
          · obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := L₁ ++ [Q] ++ k) (Γ₂ := Γ₂)
              (by rw [hk1]; simp [List.append_assoc]) hw₀
              (by simp [LambekTree.height] at hh₀; omega)
            have r' : LambekTree false (L₁ ++ [Q] ++ (k ++ Δ₀ ++ Γ₂)) C := by
              simpa [List.append_assoc] using r
            simpa [List.append_assoc] using (⟨LambekTree.rdivL d₂a r'⟩ : Nonempty _)
        · obtain ⟨d₁'⟩ := hRdiv hEq.symm
          have : P.size < A₀.size := by rw [← hEq]; simp [LambekFormula.size]; omega
          have : Q.size < A₀.size := by rw [← hEq]; simp [LambekFormula.size]; omega
          obtain ⟨r1⟩ := lambekCutAdm P.size (d₂a.height + d₁'.height) d₂a d₁'
            (Γ₁ := Δ₀) (Γ₂ := []) (by simp) le_rfl le_rfl
          obtain ⟨r2⟩ := lambekCutAdm Q.size (r1.height + d₂b.height) r1 d₂b
            (Γ₁ := L₁) (Γ₂ := L₂) rfl le_rfl le_rfl
          simpa [List.append_assoc] using (⟨r2⟩ : Nonempty _)
        · obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂b (Γ₁ := Γ₁) (Γ₂ := m ++ [Q] ++ L₂)
            (by simp [List.append_assoc]) hw₀ (by simp [LambekTree.height] at hh₀; omega)
          have r' : LambekTree false ((Γ₁ ++ Δ₀ ++ m) ++ [Q] ++ L₂) C := by
            simpa [List.append_assoc] using r
          simpa [List.append_assoc] using (⟨LambekTree.rdivL d₂a r'⟩ : Nonempty _)
    | .rdivR (A := P) _ d₂' =>
        obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁₀ d₂' (Γ₁ := Γ₁) (Γ₂ := Γ₂ ++ [P])
          (by simp [hΓ₀, List.append_assoc]) hw₀ (by simp [LambekTree.height] at hh₀; omega)
        exact ⟨LambekTree.rdivR hCtxNe₀ (by simpa [List.append_assoc] using r)⟩
  match d₁ with
  | .ax _ => exact ⟨hΓ ▸ d₂⟩
  | .mulL (Γ₁ := Ξ₁) (Γ₂ := Ξ₂) (A := P) (B := Q) d₁' =>
      obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁' d₂ hΓ hw (by simp [LambekTree.height] at hh; omega)
      have r' : LambekTree false ((Γ₁ ++ Ξ₁) ++ [P, Q] ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using r
      simpa [List.append_assoc] using (⟨LambekTree.mulL r'⟩ : Nonempty _)
  | .ldivL (Γ₁ := Ξ₁) (Δ := Θ) (Γ₂ := Ξ₂) (A := P) (B := Q) d₁a d₁b =>
      obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁b d₂ hΓ hw (by simp [LambekTree.height] at hh; omega)
      have r' : LambekTree false ((Γ₁ ++ Ξ₁) ++ [Q] ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using r
      simpa [List.append_assoc] using (⟨LambekTree.ldivL d₁a r'⟩ : Nonempty _)
  | .rdivL (Γ₁ := Ξ₁) (Δ := Θ) (Γ₂ := Ξ₂) (A := P) (B := Q) d₁a d₁b =>
      obtain ⟨r⟩ := lambekCutAdm w (h - 1) d₁b d₂ hΓ hw (by simp [LambekTree.height] at hh; omega)
      have r' : LambekTree false ((Γ₁ ++ Ξ₁) ++ [Q] ++ (Ξ₂ ++ Γ₂)) C := by
        simpa [List.append_assoc] using r
      simpa [List.append_assoc] using (⟨LambekTree.rdivL d₁a r'⟩ : Nonempty _)
  | .mulR d₁a d₁b =>
      exact goRight (d₁a.mulR d₁b) hΓ hw hh
        (by rintro P Q h; cases h; exact ⟨_, _, ⟨d₁a⟩, ⟨d₁b⟩, rfl⟩)
        (by rintro _ _ h; cases h) (by rintro _ _ h; cases h)
  | .ldivR hΔ d₁' =>
      exact goRight (d₁'.ldivR hΔ) hΓ hw hh (by rintro _ _ h; cases h)
        (by rintro P Q h; cases h; exact ⟨d₁'⟩) (by rintro _ _ h; cases h)
  | .rdivR hΔ d₁' =>
      exact goRight (d₁'.rdivR hΔ) hΓ hw hh (by rintro _ _ h; cases h)
        (by rintro _ _ h; cases h) (by rintro P Q h; cases h; exact ⟨d₁'⟩)
termination_by (w, h)
decreasing_by
  all_goals
    simp_wf
    first
    | omega
    | (simp only [LambekTree.height] at hh₀; omega)
    | (simp only [LambekTree.height] at hh; omega)

/-- Syntactic Gentzen cut-elimination for the associative Lambek calculus $\mathrm{L}$. -/
theorem lambek_cutElimination {α : Type u}
    (Γ : List (LambekFormula α)) (A : LambekFormula α) :
    LambekDeriv true Γ A ↔ LambekDeriv false Γ A := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨t⟩ := lambekTree_iff_deriv.mpr h
    clear h
    apply lambekTree_iff_deriv.mp
    induction t with
    | ax A => exact ⟨.ax A⟩
    | mulL _ ih => exact let ⟨e⟩ := ih; ⟨.mulL e⟩
    | mulR _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.mulR e₁ e₂⟩
    | ldivL _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.ldivL e₁ e₂⟩
    | ldivR hΓ _ ih => exact let ⟨e⟩ := ih; ⟨.ldivR hΓ e⟩
    | rdivL _ _ ih₁ ih₂ => exact let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; ⟨.rdivL e₁ e₂⟩
    | rdivR hΓ _ ih => exact let ⟨e⟩ := ih; ⟨.rdivR hΓ e⟩
    | cut _ _ _ ih₁ ih₂ =>
        obtain ⟨e₁⟩ := ih₁; obtain ⟨e₂⟩ := ih₂
        exact lambekCutAdm _ (e₁.height + e₂.height) e₁ e₂ rfl le_rfl le_rfl
  · induction h with
    | ax A => exact .ax A | mulL _ ih => exact .mulL ih
    | mulR _ _ ih₁ ih₂ => exact .mulR ih₁ ih₂ | ldivL _ _ ih₁ ih₂ => exact .ldivL ih₁ ih₂
    | ldivR hΓ _ ih => exact .ldivR hΓ ih | rdivL _ _ ih₁ ih₂ => exact .rdivL ih₁ ih₂
    | rdivR hΓ _ ih => exact .rdivR hΓ ih
    | cut hc _ _ => exact absurd hc Bool.noConfusion

/-- Total syntactic size of a Lambek sequent `Γ ⊢ A`. -/
@[expose] def lambekSeqSize {α : Type u} (Γ : List (LambekFormula α)) (A : LambekFormula α) : ℕ :=
  (Γ.map LambekFormula.size).sum + A.size

private theorem lambekSeqSize_pos {α : Type u} (Γ : List (LambekFormula α))
    (A : LambekFormula α) : 0 < lambekSeqSize Γ A :=
  Nat.add_pos_right _ A.size_pos

/-- Bounded proof-search decision procedure for the cut-free associative Lambek calculus. -/
def decideLambek {α : Type u} [DecidableEq α] :
    ℕ → List (LambekFormula α) → LambekFormula α → Bool
  | 0, _, _ => false
  | n + 1, Γ, C =>
      (Γ == [C]) ||
      (match C with
        | .mul A B => (listSplits Γ).any fun p => decideLambek n p.1 A && decideLambek n p.2 B
        | .ldiv A B => !Γ.isEmpty && decideLambek n (A :: Γ) B
        | .rdiv B A => !Γ.isEmpty && decideLambek n (Γ ++ [A]) B
        | .atom _ => false) ||
      (listElemSplits Γ).any fun (L₁, F, L₂) =>
        match F with
        | .mul A B => decideLambek n (L₁ ++ [A, B] ++ L₂) C
        | .ldiv A B => (listSplits L₁).any fun (G₁, Δ) =>
            decideLambek n Δ A && decideLambek n (G₁ ++ [B] ++ L₂) C
        | .rdiv B A => (listSplits L₂).any fun (Δ, G₂) =>
            decideLambek n Δ A && decideLambek n (L₁ ++ [B] ++ G₂) C
        | .atom _ => false

private theorem decideLambek_sound {α : Type u} [DecidableEq α] :
    ∀ {n : ℕ} {Γ : List (LambekFormula α)} {C : LambekFormula α},
      decideLambek n Γ C = true → LambekDeriv false Γ C
  | 0, _, _, h => by simp [decideLambek] at h
  | n + 1, Γ, C, h => by
      simp only [decideLambek, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
      rcases h with (rfl | hr) | ⟨⟨L₁, F, L₂⟩, hsp, hF⟩
      · exact .ax C
      · cases C with
        | atom _ => simp at hr
        | mul _ _ =>
          simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists] at hr
          rcases hr with ⟨G₁, G₂, hsp, h1, h2⟩
          rw [← mem_listSplits_iff.mp hsp]
          exact .mulR (decideLambek_sound h1) (decideLambek_sound h2)
        | ldiv _ _ =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hr
          exact .ldivR hr.1 (decideLambek_sound hr.2)
        | rdiv _ _ =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hr
          exact .rdivR hr.1 (decideLambek_sound hr.2)
      · rw [← mem_listElemSplits_iff.mp hsp]
        cases F with
        | atom _ => simp at hF
        | mul _ _ => exact .mulL (decideLambek_sound hF)
        | ldiv _ _ =>
          simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists] at hF
          rcases hF with ⟨G₁, Δ, hsp', h1, h2⟩
          rw [← mem_listSplits_iff.mp hsp']
          exact .ldivL (decideLambek_sound h1) (decideLambek_sound h2)
        | rdiv _ _ =>
          simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists] at hF
          rcases hF with ⟨Δ, G₂, hsp', h1, h2⟩
          rw [← mem_listSplits_iff.mp hsp']
          simpa [List.append_assoc] using LambekDeriv.rdivL (Γ₁ := L₁) (Δ := Δ) (Γ₂ := G₂)
            (decideLambek_sound h1) (decideLambek_sound h2)

private theorem decideLambek_mono {α : Type u} [DecidableEq α] :
    ∀ {n m : ℕ} {Γ : List (LambekFormula α)} {C : LambekFormula α},
      n ≤ m → decideLambek n Γ C = true → decideLambek m Γ C = true
  | 0, _, _, _, _, h => by simp [decideLambek] at h
  | _ + 1, 0, _, _, hnm, _ => by omega
  | n + 1, m + 1, Γ, C, hnm, h => by
      have hle : n ≤ m := Nat.le_of_succ_le_succ hnm
      let go {G F} := @decideLambek_mono α _ n m G F hle
      simp only [decideLambek, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h ⊢
      rcases h with (h | h) | ⟨⟨L₁, F, L₂⟩, hsp, hF⟩
      · exact Or.inl (Or.inl h)
      · refine Or.inl (Or.inr ?_)
        cases C with
        | atom _ => simp at h
        | mul _ _ =>
          simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists] at h ⊢
          rcases h with ⟨a, b, hab, h1, h2⟩; exact ⟨a, b, hab, go h1, go h2⟩
        | ldiv _ _ | rdiv _ _ =>
          simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, go h.2⟩
      · refine Or.inr ⟨(L₁, F, L₂), hsp, ?_⟩
        cases F with
        | atom _ => simp at hF
        | mul _ _ => exact go hF
        | ldiv _ _ | rdiv _ _ =>
          simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists] at hF ⊢
          rcases hF with ⟨a, b, hab, h1, h2⟩; exact ⟨a, b, hab, go h1, go h2⟩

private theorem decideLambek_complete_tree {α : Type u} [DecidableEq α] :
    ∀ {Γ : List (LambekFormula α)} {C : LambekFormula α}, LambekTree false Γ C →
      decideLambek (lambekSeqSize Γ C) Γ C = true
  | _, _, .ax _ => by
      rw [← Nat.succ_pred_eq_of_pos (lambekSeqSize_pos _ _)]; simp [decideLambek]
  | _, _, .mulL (Γ₁ := L₁) (Γ₂ := L₂) (A := A) (B := B) d' => by
      have ih := decideLambek_complete_tree d'
      rw [← Nat.succ_pred_eq_of_pos (lambekSeqSize_pos _ _)]
      simp only [decideLambek, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨(L₁, A.mul B, L₂), mem_listElemSplits_iff.mpr rfl,
        decideLambek_mono (by simp [lambekSeqSize, LambekFormula.size]; omega) ih⟩
  | _, _, .mulR (Γ₁ := G₁) (Γ₂ := G₂) (A := A) (B := B) d₁ d₂ => by
      have ih₁ := decideLambek_complete_tree d₁; have ih₂ := decideLambek_complete_tree d₂
      have := A.size_pos; have := B.size_pos
      rw [← Nat.succ_pred_eq_of_pos (lambekSeqSize_pos _ _)]
      simp only [decideLambek, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      exact Or.inl (Or.inr ⟨(G₁, G₂), mem_listSplits_iff.mpr rfl,
        decideLambek_mono (by simp [lambekSeqSize, LambekFormula.size]; omega) ih₁,
        decideLambek_mono (by simp [lambekSeqSize, LambekFormula.size]; omega) ih₂⟩)
  | _, _, .ldivL (Γ₁ := L₁) (Δ := Δ) (Γ₂ := L₂) (A := A) (B := B) (C := C) d₁ d₂ => by
      have ih₁ := decideLambek_complete_tree d₁; have ih₂ := decideLambek_complete_tree d₂
      have := A.size_pos; have := B.size_pos; have := C.size_pos
      rw [← Nat.succ_pred_eq_of_pos (lambekSeqSize_pos _ _)]
      simp only [decideLambek, Bool.or_eq_true, List.any_eq_true]
      refine Or.inr ⟨(L₁ ++ Δ, A.ldiv B, L₂), mem_listElemSplits_iff.mpr (by simp), ?_⟩
      simp only [List.any_eq_true, Bool.and_eq_true]
      exact ⟨(L₁, Δ), mem_listSplits_iff.mpr rfl,
        decideLambek_mono (by simp [lambekSeqSize, LambekFormula.size]; omega) ih₁,
        decideLambek_mono (by simp [lambekSeqSize, LambekFormula.size]; omega) ih₂⟩
  | _, _, .ldivR hG d' | _, _, .rdivR hG d' => by
      have ih := decideLambek_complete_tree d'
      rw [← Nat.succ_pred_eq_of_pos (lambekSeqSize_pos _ _)]
      simp only [decideLambek, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff]
      exact Or.inl (Or.inr ⟨hG, decideLambek_mono
        (by simp [lambekSeqSize, LambekFormula.size]; omega) ih⟩)
  | _, _, .rdivL (Γ₁ := L₁) (Δ := Δ) (Γ₂ := L₂) (A := A) (B := B) (C := C) d₁ d₂ => by
      have ih₁ := decideLambek_complete_tree d₁; have ih₂ := decideLambek_complete_tree d₂
      have := A.size_pos; have := B.size_pos; have := C.size_pos
      rw [← Nat.succ_pred_eq_of_pos (lambekSeqSize_pos _ _)]
      simp only [decideLambek, Bool.or_eq_true, List.any_eq_true]
      refine Or.inr ⟨(L₁, B.rdiv A, Δ ++ L₂),
        mem_listElemSplits_iff.mpr (by simp [List.append_assoc]), ?_⟩
      simp only [List.any_eq_true, Bool.and_eq_true]
      exact ⟨(Δ, L₂), mem_listSplits_iff.mpr rfl,
        decideLambek_mono (by simp [lambekSeqSize, LambekFormula.size]; omega) ih₁,
        decideLambek_mono (by simp [lambekSeqSize, LambekFormula.size]; omega) ih₂⟩

private theorem decideLambek_complete {α : Type u} [DecidableEq α]
    {Γ : List (LambekFormula α)} {C : LambekFormula α} (h : LambekDeriv false Γ C) :
    decideLambek (lambekSeqSize Γ C) Γ C = true :=
  let ⟨t⟩ := lambekTree_iff_deriv.mpr h
  decideLambek_complete_tree t

/-- Soundness and completeness of the bounded decision procedure `decideLambek`. -/
theorem decideLambek_iff {α : Type u} [DecidableEq α]
    (Γ : List (LambekFormula α)) (A : LambekFormula α) :
    decideLambek (lambekSeqSize Γ A) Γ A = true ↔ LambekDeriv false Γ A :=
  ⟨decideLambek_sound, decideLambek_complete⟩

/-- Decidability of cut-free derivability in the associative Lambek calculus $\mathrm{L}$. -/
instance instDecidableLambekCutFree {α : Type u} [DecidableEq α]
    (Γ : List (LambekFormula α)) (A : LambekFormula α) :
    Decidable (LambekDeriv false Γ A) :=
  decidable_of_iff (decideLambek (lambekSeqSize Γ A) Γ A = true) (decideLambek_iff Γ A)

/-- Decidability of full (cut-enabled) derivability in the associative Lambek calculus. -/
instance instDecidableLambekDeriv {α : Type u} [DecidableEq α]
    (Γ : List (LambekFormula α)) (A : LambekFormula α) :
    Decidable (LambekDeriv true Γ A) :=
  decidable_of_iff (LambekDeriv false Γ A) (lambek_cutElimination Γ A).symm

/-- Pentus free-group evaluation mapping `LambekFormula α` into `FreeGroup α`. -/
@[expose] def lambekFreeGroupEval {α : Type u} : LambekFormula α → FreeGroup α
  | .atom a => FreeGroup.of a
  | .mul A B => lambekFreeGroupEval A * lambekFreeGroupEval B
  | .ldiv A B => (lambekFreeGroupEval A)⁻¹ * lambekFreeGroupEval B
  | .rdiv B A => lambekFreeGroupEval B * (lambekFreeGroupEval A)⁻¹

/-- Soundness of the Pentus free-group interpretation for the associative Lambek calculus. -/
theorem lambekFreeGroupEval_sound {α : Type u} {bCut : Bool}
    {Γ : List (LambekFormula α)} {A : LambekFormula α} (h : LambekDeriv bCut Γ A) :
    (Γ.map lambekFreeGroupEval).prod = lambekFreeGroupEval A := by
  induction h with
  | ax _ => simp
  | mulL _ ih => simpa [lambekFreeGroupEval, mul_assoc] using ih
  | mulR _ _ ih₁ ih₂ => simp [lambekFreeGroupEval, ih₁, ih₂]
  | ldivL _ _ ih₁ ih₂ =>
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        lambekFreeGroupEval] at ih₁ ih₂ ⊢
      rw [ih₁]; simp only [mul_assoc, mul_inv_cancel_left]; simpa [mul_assoc] using ih₂
  | ldivR _ _ ih =>
      simp only [List.map_cons, List.prod_cons] at ih
      simp only [lambekFreeGroupEval, ← ih, inv_mul_cancel_left]
  | rdivL _ _ ih₁ ih₂ =>
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        lambekFreeGroupEval] at ih₁ ih₂ ⊢
      rw [ih₁]; simpa [mul_assoc] using ih₂
  | rdivR _ _ ih =>
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton] at ih
      simp only [lambekFreeGroupEval, ← ih, mul_inv_cancel_right]
  | cut _ _ _ ih₁ ih₂ =>
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
        at ih₁ ih₂ ⊢
      rw [ih₁]; exact ih₂

/-- Free-group refutation witness: `[atom 0, atom 1] ⊬ atom 1 · atom 0` in the Lambek calculus. -/
theorem lambek_not_comm_freeGroup :
    ¬ LambekDeriv true [LambekFormula.atom (0 : Fin 2), .atom 1]
      ((LambekFormula.atom 1).mul (.atom 0)) := by
  intro h
  have heq := lambekFreeGroupEval_sound h
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    lambekFreeGroupEval] at heq
  have h1 : FreeGroup.IsReduced [((0 : Fin 2), true), (1, true)] :=
    FreeGroup.isReduced_cons_cons.mpr ⟨by decide, FreeGroup.IsReduced.singleton⟩
  have h2 : FreeGroup.IsReduced [((1 : Fin 2), true), (0, true)] :=
    FreeGroup.isReduced_cons_cons.mpr ⟨by decide, FreeGroup.IsReduced.singleton⟩
  rw [← FreeGroup.mk_eq_of, ← FreeGroup.mk_eq_of, FreeGroup.mul_mk, FreeGroup.mul_mk,
    FreeGroup.Red.exact] at heq
  rcases heq with ⟨w, hw1, hw2⟩
  have heqw := (h1.red_iff_eq.mp hw1).symm.trans (h2.red_iff_eq.mp hw2)
  simp at heqw

/-- Resource-sensitivity witness: `[a / a]` and `(a / a) · (a / a)` both evaluate to `1` in
`FreeGroup α`, yet `[a / a] ⊬ (a / a) · (a / a)` in the Lambek calculus. -/
theorem lambek_freeGroup_converse_fails {α : Type u} (a : α) :
    let I : LambekFormula α := (LambekFormula.atom a).rdiv (.atom a)
    ([I].map lambekFreeGroupEval).prod = lambekFreeGroupEval (I.mul I) ∧
      ¬ LambekDeriv true [I] (I.mul I) := by
  intro I
  refine ⟨by simp [I, lambekFreeGroupEval], ?_⟩
  rw [lambek_cutElimination]; intro h
  generalize hG : [I] = G at h
  generalize hT : I.mul I = T at h
  cases h with
  | ax A =>
      simp only [List.cons.injEq, and_true] at hG
      subst hG; simp [I] at hT
  | mulR h1 h2 =>
      have := List.length_pos_of_ne_nil (lambekDeriv_ne_nil h1)
      have := List.length_pos_of_ne_nil (lambekDeriv_ne_nil h2)
      have hlen := congrArg List.length hG; simp at hlen; omega
  | rdivL h1 _ =>
      have := List.length_pos_of_ne_nil (lambekDeriv_ne_nil h1)
      have hlen := congrArg List.length hG; simp at hlen; omega
  | ldivR | rdivR => simp [I] at hT
  | mulL =>
      rename_i Γ₁ Γ₂ A B _
      have hmem : A.mul B ∈ [I] := hG ▸ by simp
      simp [I] at hmem
  | ldivL =>
      rename_i Γ₁ Δ Γ₂ A B _ _
      have hmem : A.ldiv B ∈ [I] := hG ▸ by simp
      simp [I] at hmem
  | cut hc _ _ => exact absurd hc Bool.noConfusion

/-- Packaged theorem for the associative Lambek calculus: syntactic cut-elimination,
non-emptiness invariant, computable proof-search decidability, Pentus free-group soundness, and
separation witnesses. -/
theorem lambekCalculus_pentusFreeGroup_decidable {α : Type u} [DecidableEq α] :
    (∀ Γ (A : LambekFormula α), LambekDeriv true Γ A ↔ LambekDeriv false Γ A) ∧
    (∀ bCut Γ (A : LambekFormula α), LambekDeriv bCut Γ A → Γ ≠ []) ∧
    (∀ Γ (A : LambekFormula α),
      decideLambek (lambekSeqSize Γ A) Γ A = true ↔ LambekDeriv true Γ A) ∧
    (∀ Γ (A : LambekFormula α), LambekDeriv true Γ A →
      (Γ.map lambekFreeGroupEval).prod = lambekFreeGroupEval A) ∧
    (¬ LambekDeriv true [LambekFormula.atom (0 : Fin 2), .atom 1]
      ((LambekFormula.atom 1).mul (.atom 0))) ∧
    (∀ a : α,
      let I : LambekFormula α := (LambekFormula.atom a).rdiv (.atom a)
      ([I].map lambekFreeGroupEval).prod = lambekFreeGroupEval (I.mul I) ∧
        ¬ LambekDeriv true [I] (I.mul I)) :=
  ⟨lambek_cutElimination, fun _ _ _ h => lambekDeriv_ne_nil h,
   fun Γ A => (decideLambek_iff Γ A).trans (lambek_cutElimination Γ A).symm,
   fun _ _ h => lambekFreeGroupEval_sound h, lambek_not_comm_freeGroup,
   lambek_freeGroup_converse_fails⟩

/-! ### Girard `!`-Exponential Translation of IPC and Full MELL Phase Semantics -/

/-- Girard's `!`-exponential translation `(-)^∘ : IntFormula α → LinearFormula α` embedding
intuitionistic propositional calculus into classical $\mathrm{MELL}$:
- `var a ↦ posAtom a`, `bot ↦ zero`,
- `(φ ∧ ψ)^∘ = φ^∘ & ψ^∘`,
- `(φ ∨ ψ)^∘ = !φ^∘ ⊕ !ψ^∘`,
- `(φ → ψ)^∘ = (!φ^∘) ⊸ ψ^∘`. -/
@[expose] def girardTrans {α : Type u} : IntFormula α → LinearFormula α
  | .var a => .posAtom a
  | .bot => .zero
  | .and φ ψ => .withConj (girardTrans φ) (girardTrans ψ)
  | .or φ ψ => .plusDisj (.bang (girardTrans φ)) (.bang (girardTrans ψ))
  | .imp φ ψ => (LinearFormula.bang (girardTrans φ)).lolli (girardTrans ψ)

/-- Evaluation of `girardTrans` on an atomic formula. -/
@[simp] theorem girardTrans_var {α : Type u} (a : α) :
    girardTrans (IntFormula.var a) = .posAtom a := rfl

/-- Evaluation of `girardTrans` on intuitionistic falsity `⊥`. -/
@[simp] theorem girardTrans_bot {α : Type u} :
    girardTrans (IntFormula.bot : IntFormula α) = .zero := rfl

/-- Evaluation of `girardTrans` on intuitionistic conjunction. -/
@[simp] theorem girardTrans_and {α : Type u} (φ ψ : IntFormula α) :
    girardTrans (φ.and ψ) = .withConj (girardTrans φ) (girardTrans ψ) := rfl

/-- Evaluation of `girardTrans` on intuitionistic disjunction. -/
@[simp] theorem girardTrans_or {α : Type u} (φ ψ : IntFormula α) :
    girardTrans (φ.or ψ) = .plusDisj (.bang (girardTrans φ)) (.bang (girardTrans ψ)) := rfl

/-- Evaluation of `girardTrans` on intuitionistic implication. -/
@[simp] theorem girardTrans_imp {α : Type u} (φ ψ : IntFormula α) :
    girardTrans (φ.imp ψ) = (LinearFormula.bang (girardTrans φ)).lolli (girardTrans ψ) := rfl

private theorem phaseFact_one_le_lolli_iff {M : Type u} [CommMonoid M]
    {P : GirardPhaseSpace M} (X Y : PhaseFact P) :
    (1 : PhaseFact P) ≤ X.lolli Y ↔ X ≤ Y := by
  rw [PhaseFact.one_eq_one, ← PhaseFact.tensor_le_iff_le_lolli, PhaseFact.one_tensor]

private theorem phaseFact_tensor_mono {M : Type u} [CommMonoid M]
    {P : GirardPhaseSpace M} {X₁ X₂ Y₁ Y₂ : PhaseFact P} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    X₁.tensor Y₁ ≤ X₂.tensor Y₂ := by
  rw [PhaseFact.tensor_le_iff_le_lolli]
  exact hX.trans ((PhaseFact.tensor_le_iff_le_lolli _ _ _).mp
    (by rw [PhaseFact.tensor_comm, PhaseFact.tensor_le_iff_le_lolli]
        exact hY.trans ((PhaseFact.tensor_le_iff_le_lolli _ _ _).mp
          (by rw [PhaseFact.tensor_comm]))))

private theorem phaseFact_tensor_lolli_le {M : Type u} [CommMonoid M]
    {P : GirardPhaseSpace M} (X Y : PhaseFact P) :
    (X.lolli Y).tensor X ≤ Y :=
  (PhaseFact.tensor_le_iff_le_lolli _ _ _).mpr le_rfl

private theorem phaseFact_one_le_bang_one {M : Type u} [CommMonoid M]
    {P : GirardPhaseSpace M} (E : PhaseExpSubmonoid P) :
    (1 : PhaseFact P) ≤ E.bang (1 : PhaseFact P) := by
  rw [PhaseFact.one_eq_one, PhaseFact.one_le_iff_one_mem, ← SetLike.mem_coe,
    PhaseExpSubmonoid.coe_bang]
  exact P.subset_perpPerp _ ⟨(PhaseFact.one_le_iff_one_mem).mp le_rfl, E.carrier.one_mem⟩

private theorem evalFormula_zero {α M : Type u} [CommMonoid M]
    (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P) (v : α → PhaseFact P) :
    evalFormula P E v .zero = PhaseFact.zeroFact P := rfl

private theorem evalFormula_par {α M : Type u} [CommMonoid M]
    (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P) (v : α → PhaseFact P)
    (A B : LinearFormula α) :
    evalFormula P E v (.par A B) = (evalFormula P E v A).par (evalFormula P E v B) := rfl

private theorem evalFormula_withConj {α M : Type u} [CommMonoid M]
    (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P) (v : α → PhaseFact P)
    (A B : LinearFormula α) :
    evalFormula P E v (.withConj A B) = (evalFormula P E v A).withConj (evalFormula P E v B) := rfl

private theorem evalFormula_plusDisj {α M : Type u} [CommMonoid M]
    (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P) (v : α → PhaseFact P)
    (A B : LinearFormula α) :
    evalFormula P E v (.plusDisj A B) = (evalFormula P E v A).plusDisj (evalFormula P E v B) := rfl

private theorem evalFormula_bang {α M : Type u} [CommMonoid M]
    (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P) (v : α → PhaseFact P)
    (A : LinearFormula α) :
    evalFormula P E v (.bang A) = E.bang (evalFormula P E v A) := rfl

private theorem linearFormula_lolli_eq {α : Type u} (A B : LinearFormula α) :
    A.lolli B = .par A.neg B := rfl

private theorem phaseFact_eval_lolli {α M : Type u} [CommMonoid M]
    (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P) (v : α → PhaseFact P)
    (A B : LinearFormula α) :
    evalFormula P E v (A.lolli B) = (evalFormula P E v A).lolli (evalFormula P E v B) := by
  rw [linearFormula_lolli_eq, evalFormula_par, evalFormula_neg, PhaseFact.lolli_eq_par_perp,
    PhaseFact.perp_eq_compl]

private theorem phaseFact_bang_tensor_bang_le_bang {M : Type u} [CommMonoid M]
    {P : GirardPhaseSpace M} (E : PhaseExpSubmonoid P) {X Y Z : PhaseFact P}
    (h : (E.bang X).tensor (E.bang Y) ≤ Z) :
    (E.bang X).tensor (E.bang Y) ≤ E.bang Z := by
  have hprod := E.prod_map_bang_le_bang ({0, 1} : Multiset (Fin 2))
    (fun i => if i = 0 then X else Y) (A := Z)
  have hmul : (({0, 1} : Multiset (Fin 2)).map fun i => E.bang (if i = 0 then X else Y)).prod =
      (E.bang X).tensor (E.bang Y) := by
    simp [PhaseFact.mul_eq_tensor]
  rw [hmul] at hprod
  exact hprod h

private theorem phaseFact_tensor_sup_le {M : Type u} [CommMonoid M]
    {P : GirardPhaseSpace M} {X Y₁ Y₂ Z : PhaseFact P}
    (h₁ : X.tensor Y₁ ≤ Z) (h₂ : X.tensor Y₂ ≤ Z) :
    X.tensor (Y₁.plusDisj Y₂) ≤ Z := by
  rw [← PhaseFact.sup_eq_plusDisj, PhaseFact.tensor_comm, PhaseFact.tensor_le_iff_le_lolli]
  exact sup_le
    ((PhaseFact.tensor_le_iff_le_lolli _ _ _).mp (by rw [PhaseFact.tensor_comm]; exact h₁))
    ((PhaseFact.tensor_le_iff_le_lolli _ _ _).mp (by rw [PhaseFact.tensor_comm]; exact h₂))

/-- **Phase-Space Soundness of Girard's `!`-Exponential Translation of $\mathrm{IPC}$**:
every intuitionistic derivation `IntProvable Γ φ` is valid in every Girard exponential phase
space `(P, E)` whenever every hypothesis in `Γ` is valid under `girardTrans`. -/
theorem intProvable_girard_sound {α M : Type u} [CommMonoid M]
    (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P) (v : α → PhaseFact P)
    {Γ : Set (IntFormula α)} {φ : IntFormula α} (h : IntProvable Γ φ)
    (hΓ : ∀ ψ ∈ Γ, (1 : PhaseFact P) ≤ evalFormula P E v (girardTrans ψ)) :
    (1 : PhaseFact P) ≤ evalFormula P E v (girardTrans φ) := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | mp _ _ ih₁ ih₂ =>
    rw [girardTrans_imp, phaseFact_eval_lolli, evalFormula_bang, phaseFact_one_le_lolli_iff] at ih₁
    exact (phaseFact_one_le_bang_one E).trans ((E.bang_mono ih₂).trans ih₁)
  | axI1 φ ψ =>
    simp only [girardTrans_imp, phaseFact_eval_lolli, evalFormula_bang, phaseFact_one_le_lolli_iff]
    rw [← PhaseFact.tensor_le_iff_le_lolli]
    calc (E.bang (evalFormula P E v (girardTrans φ))).tensor
          (E.bang (evalFormula P E v (girardTrans ψ)))
        ≤ (evalFormula P E v (girardTrans φ)).tensor (PhaseFact.one P) :=
          phaseFact_tensor_mono (E.bang_le _) (E.bang_le_one _)
      _ = evalFormula P E v (girardTrans φ) := PhaseFact.tensor_one _
  | axI2 φ ψ χ =>
    simp only [girardTrans_imp, phaseFact_eval_lolli, evalFormula_bang, phaseFact_one_le_lolli_iff]
    set A := evalFormula P E v (girardTrans φ)
    set B := evalFormula P E v (girardTrans ψ)
    set C := evalFormula P E v (girardTrans χ)
    rw [← PhaseFact.tensor_le_iff_le_lolli, ← PhaseFact.tensor_le_iff_le_lolli]
    have hAB : (E.bang ((E.bang A).lolli B)).tensor (E.bang A) ≤ E.bang B := by
      have h1 : (E.bang ((E.bang A).lolli B)).tensor (E.bang (E.bang A)) ≤ B :=
        (phaseFact_tensor_mono (E.bang_le _) (E.bang_le _)).trans (phaseFact_tensor_lolli_le _ _)
      have h2 := phaseFact_bang_tensor_bang_le_bang E h1
      rwa [E.bang_bang] at h2
    calc ((E.bang ((E.bang A).lolli ((E.bang B).lolli C))).tensor
            (E.bang ((E.bang A).lolli B))).tensor (E.bang A)
        ≤ ((E.bang ((E.bang A).lolli ((E.bang B).lolli C))).tensor
            (E.bang ((E.bang A).lolli B))).tensor ((E.bang A).tensor (E.bang A)) :=
          phaseFact_tensor_mono le_rfl (E.bang_le_tensor_self A)
      _ = ((E.bang ((E.bang A).lolli ((E.bang B).lolli C))).tensor (E.bang A)).tensor
            ((E.bang ((E.bang A).lolli B)).tensor (E.bang A)) := by
          simp only [← PhaseFact.mul_eq_tensor]; ac_rfl
      _ ≤ (((E.bang A).lolli ((E.bang B).lolli C)).tensor (E.bang A)).tensor (E.bang B) :=
          phaseFact_tensor_mono (phaseFact_tensor_mono (E.bang_le _) le_rfl) hAB
      _ ≤ ((E.bang B).lolli C).tensor (E.bang B) :=
          phaseFact_tensor_mono (phaseFact_tensor_lolli_le _ _) le_rfl
      _ ≤ C := phaseFact_tensor_lolli_le _ _
  | axC1 φ ψ =>
    simp only [girardTrans_imp, girardTrans_and, phaseFact_eval_lolli, evalFormula_bang,
      evalFormula_withConj, phaseFact_one_le_lolli_iff, ← PhaseFact.inf_eq_withConj]
    exact (E.bang_le _).trans inf_le_left
  | axC2 φ ψ =>
    simp only [girardTrans_imp, girardTrans_and, phaseFact_eval_lolli, evalFormula_bang,
      evalFormula_withConj, phaseFact_one_le_lolli_iff, ← PhaseFact.inf_eq_withConj]
    exact (E.bang_le _).trans inf_le_right
  | axC3 φ ψ =>
    simp only [girardTrans_imp, girardTrans_and, phaseFact_eval_lolli, evalFormula_bang,
      evalFormula_withConj, phaseFact_one_le_lolli_iff, ← PhaseFact.inf_eq_withConj]
    rw [← PhaseFact.tensor_le_iff_le_lolli]
    refine le_inf ?_ ?_
    · exact (phaseFact_tensor_mono (E.bang_le _) (E.bang_le_one _)).trans
        (by rw [PhaseFact.tensor_one])
    · exact (phaseFact_tensor_mono (E.bang_le_one _) (E.bang_le _)).trans
        (by rw [PhaseFact.one_tensor])
  | axD1 φ ψ =>
    simp only [girardTrans_imp, girardTrans_or, phaseFact_eval_lolli, evalFormula_bang,
      evalFormula_plusDisj, phaseFact_one_le_lolli_iff, ← PhaseFact.sup_eq_plusDisj]
    exact le_sup_left
  | axD2 φ ψ =>
    simp only [girardTrans_imp, girardTrans_or, phaseFact_eval_lolli, evalFormula_bang,
      evalFormula_plusDisj, phaseFact_one_le_lolli_iff, ← PhaseFact.sup_eq_plusDisj]
    exact le_sup_right
  | axD3 φ ψ χ =>
    simp only [girardTrans_imp, girardTrans_or, phaseFact_eval_lolli, evalFormula_bang,
      evalFormula_plusDisj, phaseFact_one_le_lolli_iff]
    set A := evalFormula P E v (girardTrans φ)
    set B := evalFormula P E v (girardTrans ψ)
    set C := evalFormula P E v (girardTrans χ)
    rw [← PhaseFact.tensor_le_iff_le_lolli, ← PhaseFact.tensor_le_iff_le_lolli]
    refine (phaseFact_tensor_mono le_rfl (E.bang_le _)).trans ?_
    refine phaseFact_tensor_sup_le ?_ ?_
    · calc ((E.bang ((E.bang A).lolli C)).tensor (E.bang ((E.bang B).lolli C))).tensor (E.bang A)
          ≤ (((E.bang A).lolli C).tensor (PhaseFact.one P)).tensor (E.bang A) :=
            phaseFact_tensor_mono (phaseFact_tensor_mono (E.bang_le _) (E.bang_le_one _)) le_rfl
        _ = ((E.bang A).lolli C).tensor (E.bang A) := by rw [PhaseFact.tensor_one]
        _ ≤ C := phaseFact_tensor_lolli_le _ _
    · calc ((E.bang ((E.bang A).lolli C)).tensor (E.bang ((E.bang B).lolli C))).tensor (E.bang B)
          ≤ ((PhaseFact.one P).tensor ((E.bang B).lolli C)).tensor (E.bang B) :=
            phaseFact_tensor_mono (phaseFact_tensor_mono (E.bang_le_one _) (E.bang_le _)) le_rfl
        _ = ((E.bang B).lolli C).tensor (E.bang B) := by rw [PhaseFact.one_tensor]
        _ ≤ C := phaseFact_tensor_lolli_le _ _
  | axEFQ φ =>
    simp only [girardTrans_imp, girardTrans_bot, phaseFact_eval_lolli, evalFormula_bang,
      evalFormula_zero, phaseFact_one_le_lolli_iff, ← PhaseFact.bot_eq_zeroFact]
    exact (E.bang_le _).trans bot_le

/-- **Syntactic Soundness of Girard's `!`-Exponential Translation into Classical $\mathrm{MELL}$**:
every intuitionistic theorem `IntProvable ∅ φ` translates to a derivable $\mathrm{MELL}$ sequent
`SeqProves {girardTrans φ}`. -/
theorem intProvable_empty_girard_seqProves {α : Type u} {φ : IntFormula α}
    (h : IntProvable ∅ φ) : SeqProves {girardTrans φ} :=
  (girardPhase_cmill_sequent_soundComplete (girardTrans φ)).mpr fun _ _ P E v =>
    intProvable_girard_sound P E v h fun _ hmem => False.elim hmem

/-- Every linear formula `A` satisfies `⊢ A ⊸ A` in classical $\mathrm{MELL}$. -/
theorem seqProves_lolli_refl {α : Type u} (A : LinearFormula α) : SeqProves {A.lolli A} := by
  have hax : SeqProves (A.neg ::ₘ A ::ₘ 0) := by
    have h := SeqProves.ax A.neg
    simpa [LinearFormula.neg_neg] using h
  exact SeqProves.par hax

/-- Concrete $\mathrm{IPC}$ theorem transported into $\mathrm{MELL}$: double-negation introduction
`φ → ¬¬φ` translates to a derivable $\mathrm{MELL}$ sequent. -/
theorem intProvable_double_neg_girard_seqProves {α : Type u} (φ : IntFormula α) :
    SeqProves {girardTrans (φ.imp φ.neg.neg)} :=
  intProvable_empty_girard_seqProves (IntProvable.double_neg_intro φ)

/-- Non-trivial Girard phase space on `Multiplicative ℕ` with a `PhaseExpSubmonoid` containing a
non-idempotent monoid element `k` (`k * k ≠ k`) that nonetheless satisfies the phase-space
idempotency axiom `k ∈ P.perpPerp {k * k}`. -/
theorem exists_nonIdempotent_phaseExpSubmonoid :
    ∃ (P : GirardPhaseSpace (Multiplicative ℕ)) (E : PhaseExpSubmonoid P)
      (k : Multiplicative ℕ),
      Nontrivial (PhaseFact P) ∧ (1 : Multiplicative ℕ) ∉ P.pole ∧
      k ∈ E.carrier ∧ k * k ≠ k ∧ k ∈ P.perpPerp {k * k} := by
  let P : GirardPhaseSpace (Multiplicative ℕ) := ⟨{m | 1 ≤ Multiplicative.toAdd m}⟩
  have hpp1 : P.perpPerp {1} = Set.univ := by
    ext m
    simp only [Set.mem_univ, iff_true, GirardPhaseSpace.mem_perpPerp_iff,
      P.perp_singleton_one]
    intro y hy
    change 1 ≤ Multiplicative.toAdd (m * y)
    rw [toAdd_mul]
    have hy' : 1 ≤ Multiplicative.toAdd y := hy
    omega
  let E : PhaseExpSubmonoid P :=
    { carrier := ⊤
      subset_one := by rw [hpp1]; exact Set.subset_univ _
      idempotent := by
        intro k _ y hy
        have hkk : y * (k * k) ∈ P.pole := hy (k * k) rfl
        change 1 ≤ Multiplicative.toAdd (k * y)
        change 1 ≤ Multiplicative.toAdd (y * (k * k)) at hkk
        rw [toAdd_mul] at hkk ⊢
        rw [toAdd_mul] at hkk
        omega }
  refine ⟨P, E, Multiplicative.ofAdd 1, ?_, ?_, trivial, ?_, E.idempotent _ trivial⟩
  · refine ⟨⟨PhaseFact.bottom P, PhaseFact.one P, fun heq => ?_⟩⟩
    have h1 : (1 : Multiplicative ℕ) ∈ PhaseFact.one P := PhaseFact.one_le_iff_one_mem.mp le_rfl
    rw [← heq, PhaseFact.mem_bottom_iff] at h1
    change 1 ≤ Multiplicative.toAdd (1 : Multiplicative ℕ) at h1
    simp at h1
  · change ¬ (1 ≤ Multiplicative.toAdd (1 : Multiplicative ℕ)); simp
  · intro h
    have hval := congrArg Multiplicative.toAdd h
    rw [toAdd_mul] at hval
    simp at hval

/-- **Girard Commutative Phase-Space Soundness, Completeness, Orthogonality, Seely Isomorphism,
and `!`-Exponential Translation of $\mathrm{IPC}$**:
unifies biorthogonal closure and orthocomplemented lattice characterization, full $\mathrm{MELL}$
phase-space soundness and completeness, exponential comonad and Seely isomorphism laws,
phase-space and syntactic soundness of Girard's `!`-exponential translation of $\mathrm{IPC}$,
and non-triviality, consistency, and non-idempotent exponential separation witnesses. -/
theorem girardPhaseSpace_orthogonality_complete {α : Type u} :
    (∀ (M : Type u) [CommMonoid M] (P : GirardPhaseSpace M) (X : Set M),
      X ⊆ P.perpPerp X ∧ P.perp (P.perpPerp X) = P.perp X ∧
      P.perpPerp (P.perpPerp X) = P.perpPerp X) ∧
    (∀ (M : Type u) [CommMonoid M] (P : GirardPhaseSpace M) (X : PhaseFact P),
      X.perp.perp = X) ∧
    (∀ (M : Type u) [CommMonoid M] (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
      (X Y : PhaseFact P),
      E.bang X ≤ X ∧ E.bang X ≤ PhaseFact.one P ∧ E.bang X ≤ (E.bang X).tensor (E.bang X) ∧
      E.bang (E.bang X) = E.bang X ∧ E.bang (X.withConj Y) = (E.bang X).tensor (E.bang Y)) ∧
    (∀ Γ : Multiset (LinearFormula α),
      SeqProves Γ ↔
        ∀ (M : Type u) [CommMonoid M] (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
          (v : α → PhaseFact P), (1 : PhaseFact P) ≤ evalSequent P E v Γ) ∧
    (∀ (M : Type u) [CommMonoid M] (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
      (v : α → PhaseFact P) (Γ : Set (IntFormula α)) (φ : IntFormula α),
      IntProvable Γ φ →
      (∀ ψ ∈ Γ, (1 : PhaseFact P) ≤ evalFormula P E v (girardTrans ψ)) →
      (1 : PhaseFact P) ≤ evalFormula P E v (girardTrans φ)) ∧
    (∀ φ : IntFormula α, IntProvable ∅ φ → SeqProves {girardTrans φ}) ∧
    (¬ SeqProves (α := α) {.bot} ∧ ¬ SeqProves (α := α) 0 ∧ ¬ SeqProves (α := α) {.zero}) ∧
    (∃ (P : GirardPhaseSpace (Multiplicative ℕ)) (E : PhaseExpSubmonoid P)
      (k : Multiplicative ℕ),
      Nontrivial (PhaseFact P) ∧ (1 : Multiplicative ℕ) ∉ P.pole ∧
      k ∈ E.carrier ∧ k * k ≠ k ∧ k ∈ P.perpPerp {k * k}) :=
  ⟨fun _ _ P X => ⟨P.subset_perpPerp X, P.perp_perpPerp_eq X, P.perpPerp_idem X⟩,
   fun _ _ _ X => X.perp_perp,
   fun _ _ _ E X Y =>
     ⟨E.bang_le X, E.bang_le_one X, E.bang_le_tensor_self X, E.bang_bang X, E.seely_iso X Y⟩,
   girardPhase_sequent_soundComplete,
   fun _ _ P E v _ _ h hΓ => intProvable_girard_sound P E v h hΓ,
   fun _ h => intProvable_empty_girard_seqProves h,
   cmill_cutFree_consistency_witness α,
   exists_nonIdempotent_phaseExpSubmonoid⟩

end PaperLib.Logic.Substructural
