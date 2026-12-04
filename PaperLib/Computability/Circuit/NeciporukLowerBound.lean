/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Circuit.BinaryBasisFormula
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Circuit.Boolean.Nechiporuk
import CslibFrontier.Foundations.Data.BitString.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Neciporuk's Lower Bound for $B_2$ Formulas and Branching Programs

This module formalizes Neciporuk's subfunction-counting lower bound for full binary-basis ($B_2$)
Boolean formulas (`B2Formula`) and deterministic branching programs
(`Cslib.BranchingPrograms.BranchingProgram`) over arbitrary finite variable types, together with
near-quadratic $\Omega(n^2 / \log n)$ lower bounds for Element Distinctness and Indirect Storage
Access under standard Lean axioms:

- **Coordinate-block restrictions and subfunctions** (`outsideAssign`, `subfunctions`,
  `subfunctions_eq_cslib_subfunctions`): the finite set of $Y$-subfunctions obtained by fixing all
  coordinates outside $Y \subseteq \alpha$.
- **Neciporuk's bound for $B_2$ formulas** (`B2Formula.leafSizeIn`, `card_subfunctions_b2_le`,
  `prod_card_subfunctions_le_of_b2Formula`, `sum_clog_card_subfunctions_le_of_b2Formula`,
  `sum_clog_card_subfunctions_le_minB2LeafSize`): every $B_2$ formula $\varphi$ with $L_Y(\varphi)$
  leaves in $Y$ has at most $2 \cdot 16^{L_Y(\varphi)}$ subfunctions on $Y$, yielding
  $\sum_{i \in s} \lceil \log_2 |\mathrm{Sub}_{B_i}(f)| \rceil \le 4\,L_{B_2}(f) + |s|$ for
  pairwise disjoint blocks $B_i$.
- **Neciporuk's bound for deterministic branching programs** (`bpNodesInBlock`,
  `card_subfunctions_bp_le`, `sum_clog_card_subfunctions_bp_le`): a branching program of size $S$
  with $q_Y$ query nodes in $Y$ has at most $(q_Y + 2)^{2 q_Y + 1}$ subfunctions on $Y$, yielding
  $\sum_{i \in T} (\lceil \log_2 |\mathrm{Sub}_{B_i}(P.\mathrm{eval})| \rceil - 1) \le
  3\,S\,\lceil \log_2 (S + 2) \rceil$.
- **$\Omega(n^2 / \log n)$ applications** (`b2_leafSize_elementDistinctness`,
  `bp_size_elementDistinctness`, `indirectStorageAccess`, `card_subfunctions_isa_ge`,
  `b2_leafSize_isa`, `bp_size_isa`): near-quadratic lower bounds for both Element Distinctness and
  Indirect Storage Access.

## Main definitions

- `PaperLib.Computability.outsideAssign`, `PaperLib.Computability.subfunctions`: coordinate-block
  restrictions and subfunction finsets.
- `PaperLib.Computability.B2Formula.leafSizeIn`, `PaperLib.Computability.bpNodesInBlock`:
  block-restricted leaf and query-node counts.
- `PaperLib.Computability.indirectStorageAccess`: Indirect Storage Access $\mathrm{ISA}_{k, m}$.

## Main results

- `PaperLib.Computability.card_subfunctions_b2_le`,
  `PaperLib.Computability.sum_clog_card_subfunctions_le_minB2LeafSize`: Neciporuk's theorem for
  $B_2$ formulas.
- `PaperLib.Computability.card_subfunctions_bp_le`,
  `PaperLib.Computability.sum_clog_card_subfunctions_bp_le`: Neciporuk's theorem for branching
  programs.
- `PaperLib.Computability.b2_leafSize_elementDistinctness`,
  `PaperLib.Computability.bp_size_elementDistinctness`,
  `PaperLib.Computability.b2_leafSize_isa`,
  `PaperLib.Computability.bp_size_isa`: $\Omega(n^2 / \log n)$ lower bounds.

## References

- E. I. Neciporuk, *On a Boolean function*, Dokl. Akad. Nauk SSSR **169** (1966), 765–766
  (English transl. Soviet Math. Dokl. **7** (1966), 999–1000).
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  Sections 6.5 and 15.1, doi:10.1007/978-3-642-24508-4.
- I. Wegener, *The Complexity of Boolean Functions*, Wiley-Teubner, 1987, ISBN 0-471-91555-6.
-/

public section

namespace PaperLib.Computability

open Finset Function
open Cslib.BitString
open Cslib.BranchingPrograms

/-! ### Coordinate-Block Restrictions and Subfunctions -/

section Subfunctions

variable {α : Type*} [DecidableEq α]

/-- Assignment reading coordinates in `Y` from `x` and all other coordinates from `z`. -/
@[expose] def outsideAssign (Y : Finset α) (z x : α → Bool) : α → Bool :=
  fun i ↦ if i ∈ Y then x i else z i

/-- Definitional unfolding of `outsideAssign`. -/
lemma outsideAssign_def (Y : Finset α) (z x : α → Bool) :
    outsideAssign Y z x = fun i ↦ if i ∈ Y then x i else z i := rfl

@[simp, grind =] lemma outsideAssign_apply (Y : Finset α) (z x : α → Bool) (i : α) :
    outsideAssign Y z x i = if i ∈ Y then x i else z i := rfl

lemma outsideAssign_eq_piecewise (Y : Finset α) (z x : α → Bool) :
    outsideAssign Y z x = Y.piecewise x z := rfl

/-- Finite set of `Y`-subfunctions of `f : (α → Bool) → Bool`, obtained by varying all
assignments `z : α → Bool` outside `Y`. -/
noncomputable def subfunctions [Finite α] (f : (α → Bool) → Bool) (Y : Finset α) :
    Finset ((α → Bool) → Bool) :=
  let _ : Fintype α := Fintype.ofFinite α
  let _ : DecidableEq ((α → Bool) → Bool) := Classical.decEq ((α → Bool) → Bool)
  Finset.univ.image fun z x ↦ f (outsideAssign Y z x)

/-- Membership in `subfunctions f Y`. -/
@[simp] theorem mem_subfunctions [Finite α] {f g : (α → Bool) → Bool} {Y : Finset α} :
    g ∈ subfunctions f Y ↔ ∃ z, (fun x ↦ f (outsideAssign Y z x)) = g := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  unfold subfunctions
  simp [Finset.mem_image]

/-- Over `Fin n`, `PaperLib.Computability.subfunctions` coincides with
`Cslib.BitString.subfunctions`. -/
theorem subfunctions_eq_cslib_subfunctions {n : ℕ} (f : (Fin n → Bool) → Bool)
    (Y : Finset (Fin n)) :
    subfunctions f Y = Cslib.BitString.subfunctions f Y := by
  ext g
  simp [mem_subfunctions, Cslib.BitString.mem_subfunctions, outsideAssign_eq_piecewise]

end Subfunctions

/-! ### Neciporuk's Bound for $B_2$ Formulas -/

section B2Neciporuk

variable {α : Type*} [DecidableEq α]

/-- Number of input leaves of a `B2Formula` labeled by variables in `Y`. -/
@[expose] def B2Formula.leafSizeIn (Y : Finset α) : B2Formula α → ℕ
  | .bot | .top => 0
  | .var x => if x ∈ Y then 1 else 0
  | .unary _ φ => φ.leafSizeIn Y
  | .gate _ φ₁ φ₂ => φ₁.leafSizeIn Y + φ₂.leafSizeIn Y

@[simp, grind =] lemma B2Formula.leafSizeIn_bot (Y : Finset α) :
    (B2Formula.bot : B2Formula α).leafSizeIn Y = 0 := rfl

@[simp, grind =] lemma B2Formula.leafSizeIn_top (Y : Finset α) :
    (B2Formula.top : B2Formula α).leafSizeIn Y = 0 := rfl

@[simp, grind =] lemma B2Formula.leafSizeIn_var (Y : Finset α) (x : α) :
    (B2Formula.var x).leafSizeIn Y = if x ∈ Y then 1 else 0 := rfl

@[simp, grind =] lemma B2Formula.leafSizeIn_unary (Y : Finset α) (u : Bool → Bool)
    (φ : B2Formula α) : (φ.unary u).leafSizeIn Y = φ.leafSizeIn Y := rfl

@[simp, grind =] lemma B2Formula.leafSizeIn_gate (Y : Finset α) (op : Bool → Bool → Bool)
    (φ₁ φ₂ : B2Formula α) :
    (B2Formula.gate op φ₁ φ₂).leafSizeIn Y = φ₁.leafSizeIn Y + φ₂.leafSizeIn Y := rfl

lemma B2Formula.leafSizeIn_le_leafSize (Y : Finset α) (φ : B2Formula α) :
    φ.leafSizeIn Y ≤ φ.leafSize := by
  induction φ with
  | bot | top => simp
  | var x => by_cases hx : x ∈ Y <;> simp [hx]
  | unary _ φ ih => simpa using ih
  | gate _ φ₁ φ₂ ih₁ ih₂ => simp; omega

/-- Sum of `B2Formula.leafSizeIn` over pairwise disjoint coordinate blocks is at most
`φ.leafSize`. -/
theorem sum_b2_leafSizeIn_le_leafSize {ι : Type*} {s : Finset ι} {B : ι → Finset α}
    (hB : (s : Set ι).PairwiseDisjoint B) (φ : B2Formula α) :
    ∑ i ∈ s, φ.leafSizeIn (B i) ≤ φ.leafSize := by
  induction φ with
  | bot | top => simp
  | var x =>
    have hle : ∑ i ∈ s, (if x ∈ B i then 1 else 0) ≤ 1 := by
      by_cases hmem : ∃ i ∈ s, x ∈ B i
      · obtain ⟨i₀, hi₀, hx₀⟩ := hmem
        rw [Finset.sum_eq_single i₀]
        · simp [hx₀]
        · intro j hj hne
          have hdisj := hB hi₀ hj hne.symm
          have hxnot : x ∉ B j := Finset.disjoint_left.mp hdisj hx₀
          simp [hxnot]
        · intro h
          exact absurd hi₀ h
      · push Not at hmem
        have : ∑ i ∈ s, (if x ∈ B i then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hmem i hi]
        omega
    simpa using hle
  | unary _ φ ih => simpa using ih
  | gate _ φ₁ φ₂ ih₁ ih₂ =>
    simp only [B2Formula.leafSizeIn_gate, B2Formula.leafSize_gate, Finset.sum_add_distrib]
    omega

private lemma b2_eval_outsideAssign_eq_of_leafSizeIn_zero {φ : B2Formula α} {Y : Finset α}
    (hφ : φ.leafSizeIn Y = 0) (z x y : α → Bool) :
    φ.eval (outsideAssign Y z x) = φ.eval (outsideAssign Y z y) := by
  induction φ with
  | bot | top => rfl
  | var v =>
    simp only [B2Formula.leafSizeIn_var] at hφ
    split_ifs at hφ with hv
    simp [outsideAssign, hv]
  | unary u φ ih =>
    simpa using congrArg u (ih hφ)
  | gate op φ₁ φ₂ ih₁ ih₂ =>
    simp only [B2Formula.leafSizeIn_gate] at hφ
    have h1 : φ₁.leafSizeIn Y = 0 := by omega
    have h2 : φ₂.leafSizeIn Y = 0 := by omega
    simp [ih₁ h1, ih₂ h2]

section
private noncomputable def b2UnaryClosure {α : Type*} (U : Finset ((α → Bool) → Bool)) :
    Finset ((α → Bool) → Bool) :=
  @Finset.image₂ (Bool → Bool) ((α → Bool) → Bool) ((α → Bool) → Bool)
    (Classical.decEq ((α → Bool) → Bool))
    (fun (u : Bool → Bool) g x ↦ u (g x)) (Finset.univ : Finset (Bool → Bool)) U

private lemma mem_b2UnaryClosure_iff {α : Type*} {U : Finset ((α → Bool) → Bool)}
    {f : (α → Bool) → Bool} :
    f ∈ b2UnaryClosure U ↔ ∃ u : Bool → Bool, ∃ g ∈ U, (fun x ↦ u (g x)) = f := by
  unfold b2UnaryClosure
  rw [@Finset.mem_image₂ (Bool → Bool) ((α → Bool) → Bool) ((α → Bool) → Bool)
    (Classical.decEq ((α → Bool) → Bool))]
  simp

private lemma mem_b2UnaryClosure_comp {α : Type*} {U : Finset ((α → Bool) → Bool)}
    (u : Bool → Bool) {g : (α → Bool) → Bool} (hg : g ∈ U) :
    (fun x ↦ u (g x)) ∈ b2UnaryClosure U :=
  mem_b2UnaryClosure_iff.2 ⟨u, g, hg, rfl⟩

private lemma subset_b2UnaryClosure {α : Type*} (U : Finset ((α → Bool) → Bool)) :
    U ⊆ b2UnaryClosure U :=
  fun _ hg ↦ mem_b2UnaryClosure_comp id hg

private lemma b2UnaryClosure_subset {α : Type*} {U V : Finset ((α → Bool) → Bool)}
    (h : U ⊆ b2UnaryClosure V) : b2UnaryClosure U ⊆ b2UnaryClosure V := by
  intro g hg
  obtain ⟨u, g₁, hg₁, rfl⟩ := mem_b2UnaryClosure_iff.1 hg
  obtain ⟨v, g₂, hg₂, hg₁eq⟩ := mem_b2UnaryClosure_iff.1 (h hg₁)
  have heq : (fun x ↦ u (g₁ x)) = fun x ↦ (u ∘ v) (g₂ x) := by
    funext x
    simp [← hg₁eq]
  rw [heq]
  exact mem_b2UnaryClosure_comp (u ∘ v) hg₂

private lemma card_b2UnaryClosure_le {α : Type*} (U : Finset ((α → Bool) → Bool)) :
    #(b2UnaryClosure U) ≤ 4 * #U := by
  unfold b2UnaryClosure
  have hc := @Finset.card_image₂_le (Bool → Bool) ((α → Bool) → Bool) ((α → Bool) → Bool)
    (Classical.decEq ((α → Bool) → Bool))
    (fun (u : Bool → Bool) (g : (α → Bool) → Bool) x ↦ u (g x))
    (Finset.univ : Finset (Bool → Bool)) U
  have h4 : #(Finset.univ : Finset (Bool → Bool)) = 4 := by decide
  rw [h4] at hc
  exact hc

private lemma card_b2UnaryClosure_le_two {α : Type*} {U : Finset ((α → Bool) → Bool)}
    (hconst : ∀ g ∈ U, ∀ x y, g x = g y) : #(b2UnaryClosure U) ≤ 2 := by
  classical
  have hsub : b2UnaryClosure U ⊆
      ({fun _ ↦ false, fun _ ↦ true} : Finset ((α → Bool) → Bool)) := by
    intro g hg
    obtain ⟨u, g', hg', rfl⟩ := mem_b2UnaryClosure_iff.1 hg
    by_cases hne : Nonempty α
    · obtain ⟨a⟩ := hne
      have hconst' : (fun x ↦ u (g' x)) = fun _ ↦ u (g' (fun _ ↦ false)) := by
        funext x
        rw [hconst g' hg' x (fun _ ↦ false)]
      rw [hconst']
      cases u (g' (fun _ ↦ false)) <;> simp
    · have : IsEmpty α := not_nonempty_iff.mp hne
      have heq : (fun x : α → Bool ↦ g' x) = fun _ ↦ g' (fun a ↦ (IsEmpty.false a).elim) :=
        funext fun x ↦ congrArg g' (funext fun a ↦ (IsEmpty.false a).elim)
      have hconst' : (fun x ↦ u (g' x)) =
          fun _ ↦ u (g' (fun a ↦ (IsEmpty.false a).elim)) := by
        funext x
        rw [congrFun heq x]
      rw [hconst']
      cases u (g' (fun a ↦ (IsEmpty.false a).elim)) <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma four_mul_card_b2UnaryClosure_le [Finite α] (φ : B2Formula α) (Y : Finset α) :
    4 * #(b2UnaryClosure (subfunctions φ.eval Y)) ≤ max 8 (16 ^ φ.leafSizeIn Y) := by
  classical
  induction φ with
  | bot =>
    have hc : ∀ g ∈ subfunctions (B2Formula.bot : B2Formula α).eval Y, ∀ x y, g x = g y := by
      intro g hg x y
      obtain ⟨z, rfl⟩ := mem_subfunctions.1 hg
      rfl
    have h2 := card_b2UnaryClosure_le_two hc
    simp only [B2Formula.leafSizeIn_bot, pow_zero]
    omega
  | top =>
    have hc : ∀ g ∈ subfunctions (B2Formula.top : B2Formula α).eval Y, ∀ x y, g x = g y := by
      intro g hg x y
      obtain ⟨z, rfl⟩ := mem_subfunctions.1 hg
      rfl
    have h2 := card_b2UnaryClosure_le_two hc
    simp only [B2Formula.leafSizeIn_top, pow_zero]
    omega
  | var v =>
    by_cases hv : v ∈ Y
    · have hsub1 : #(subfunctions (B2Formula.var v).eval Y) ≤ 1 := by
        have hs : subfunctions (B2Formula.var v).eval Y ⊆ {fun x ↦ x v} := by
          intro g hg
          obtain ⟨z, rfl⟩ := mem_subfunctions.1 hg
          simp [outsideAssign, hv]
        exact (Finset.card_le_card hs).trans (by simp)
      have h4 := card_b2UnaryClosure_le (subfunctions (B2Formula.var v).eval Y)
      simp only [B2Formula.leafSizeIn_var, hv, ↓reduceIte, pow_one]
      omega
    · have hc : ∀ g ∈ subfunctions (B2Formula.var v).eval Y, ∀ x y, g x = g y := by
        intro g hg x y
        obtain ⟨z, rfl⟩ := mem_subfunctions.1 hg
        simp [outsideAssign, hv]
      have h2 := card_b2UnaryClosure_le_two hc
      simp only [B2Formula.leafSizeIn_var, hv, ↓reduceIte, pow_zero]
      omega
  | unary u φ ih =>
    have hsub : subfunctions (φ.unary u).eval Y ⊆ b2UnaryClosure (subfunctions φ.eval Y) := by
      intro g hg
      obtain ⟨z, rfl⟩ := mem_subfunctions.1 hg
      exact mem_b2UnaryClosure_comp u (mem_subfunctions.2 ⟨z, rfl⟩)
    have hcard := Finset.card_le_card (b2UnaryClosure_subset hsub)
    simp only [B2Formula.leafSizeIn_unary]
    omega
  | gate op φ₁ φ₂ ih₁ ih₂ =>
    by_cases h1 : φ₁.leafSizeIn Y = 0
    · have hsub :
          subfunctions (B2Formula.gate op φ₁ φ₂).eval Y ⊆
            b2UnaryClosure (subfunctions φ₂.eval Y) := by
        intro g hg
        obtain ⟨z, rfl⟩ := mem_subfunctions.1 hg
        let c := φ₁.eval (outsideAssign Y z (fun _ ↦ false))
        have hc : ∀ x, φ₁.eval (outsideAssign Y z x) = c := fun x ↦
          b2_eval_outsideAssign_eq_of_leafSizeIn_zero h1 z x (fun _ ↦ false)
        have heq : (fun x ↦ (B2Formula.gate op φ₁ φ₂).eval (outsideAssign Y z x)) =
            fun x ↦ (op c) (φ₂.eval (outsideAssign Y z x)) := by
          funext x
          simp [hc x]
        rw [heq]
        exact mem_b2UnaryClosure_comp (op c) (mem_subfunctions.2 ⟨z, rfl⟩)
      have hcard := Finset.card_le_card (b2UnaryClosure_subset hsub)
      simp only [B2Formula.leafSizeIn_gate, h1, zero_add]
      omega
    · by_cases h2 : φ₂.leafSizeIn Y = 0
      · have hsub :
            subfunctions (B2Formula.gate op φ₁ φ₂).eval Y ⊆
              b2UnaryClosure (subfunctions φ₁.eval Y) := by
          intro g hg
          obtain ⟨z, rfl⟩ := mem_subfunctions.1 hg
          let c := φ₂.eval (outsideAssign Y z (fun _ ↦ false))
          have hc : ∀ x, φ₂.eval (outsideAssign Y z x) = c := fun x ↦
            b2_eval_outsideAssign_eq_of_leafSizeIn_zero h2 z x (fun _ ↦ false)
          have heq : (fun x ↦ (B2Formula.gate op φ₁ φ₂).eval (outsideAssign Y z x)) =
              fun x ↦ (fun a ↦ op a c) (φ₁.eval (outsideAssign Y z x)) := by
            funext x
            simp [hc x]
          rw [heq]
          exact mem_b2UnaryClosure_comp (fun a ↦ op a c) (mem_subfunctions.2 ⟨z, rfl⟩)
        have hcard := Finset.card_le_card (b2UnaryClosure_subset hsub)
        simp only [B2Formula.leafSizeIn_gate, h2, add_zero]
        omega
      · have h16 {l : ℕ} (hl : l ≠ 0) : 8 ≤ 16 ^ l := by
          have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 hl
          calc (8 : ℕ) ≤ 16 ^ 1 := by decide
            _ ≤ 16 ^ l := Nat.pow_le_pow_right (by decide) hl1
        rw [max_eq_right (h16 h1)] at ih₁
        rw [max_eq_right (h16 h2)] at ih₂
        have hsub :
            subfunctions (B2Formula.gate op φ₁ φ₂).eval Y ⊆
              Finset.image₂ (fun g₁ g₂ x ↦ op (g₁ x) (g₂ x))
                (subfunctions φ₁.eval Y) (subfunctions φ₂.eval Y) := by
          intro g hg
          obtain ⟨z, rfl⟩ := mem_subfunctions.1 hg
          exact Finset.mem_image₂.2 ⟨_, mem_subfunctions.2 ⟨z, rfl⟩,
            _, mem_subfunctions.2 ⟨z, rfl⟩, rfl⟩
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_image₂_le _ _ _)
        have hxy := Nat.mul_le_mul
          (Finset.card_le_card (subset_b2UnaryClosure (subfunctions φ₁.eval Y)))
          (Finset.card_le_card (subset_b2UnaryClosure (subfunctions φ₂.eval Y)))
        have hU := card_b2UnaryClosure_le (subfunctions (B2Formula.gate op φ₁ φ₂).eval Y)
        refine le_max_of_le_right ?_
        calc 4 * #(b2UnaryClosure (subfunctions (B2Formula.gate op φ₁ φ₂).eval Y))
          _ ≤ 4 * (4 * #(subfunctions (B2Formula.gate op φ₁ φ₂).eval Y)) :=
            Nat.mul_le_mul_left 4 hU
          _ ≤ 16 * (#(subfunctions φ₁.eval Y) * #(subfunctions φ₂.eval Y)) := by
            nlinarith
          _ ≤ 16 * (#(b2UnaryClosure (subfunctions φ₁.eval Y)) *
                #(b2UnaryClosure (subfunctions φ₂.eval Y))) :=
            Nat.mul_le_mul_left 16 hxy
          _ = (4 * #(b2UnaryClosure (subfunctions φ₁.eval Y))) *
                (4 * #(b2UnaryClosure (subfunctions φ₂.eval Y))) := by ring
          _ ≤ 16 ^ φ₁.leafSizeIn Y * 16 ^ φ₂.leafSizeIn Y := Nat.mul_le_mul ih₁ ih₂
          _ = 16 ^ (B2Formula.gate op φ₁ φ₂).leafSizeIn Y := by
            simp [B2Formula.leafSizeIn_gate, pow_add]

/-- **Neciporuk's lemma for $B_2$ formulas** (refined constant when `φ.leafSizeIn Y ≠ 0`):
`4 * #(subfunctions φ.eval Y) ≤ 16 ^ φ.leafSizeIn Y`. -/
theorem four_mul_card_subfunctions_b2_le [Finite α] (φ : B2Formula α) {Y : Finset α}
    (hl : φ.leafSizeIn Y ≠ 0) :
    4 * #(subfunctions φ.eval Y) ≤ 16 ^ φ.leafSizeIn Y := by
  have h16 : 8 ≤ 16 ^ φ.leafSizeIn Y := by
    have hl1 : 1 ≤ φ.leafSizeIn Y := Nat.one_le_iff_ne_zero.2 hl
    calc (8 : ℕ) ≤ 16 ^ 1 := by decide
      _ ≤ 16 ^ φ.leafSizeIn Y := Nat.pow_le_pow_right (by decide) hl1
  have h := four_mul_card_b2UnaryClosure_le φ Y
  rw [max_eq_right h16] at h
  exact (Nat.mul_le_mul_left 4 (Finset.card_le_card (subset_b2UnaryClosure _))).trans h

/-- **Neciporuk's lemma for $B_2$ formulas**:
`#(subfunctions φ.eval Y) ≤ 2 * 16 ^ φ.leafSizeIn Y`. -/
theorem card_subfunctions_b2_le [Finite α] (φ : B2Formula α) (Y : Finset α) :
    #(subfunctions φ.eval Y) ≤ 2 * 16 ^ φ.leafSizeIn Y := by
  have h := (Nat.mul_le_mul_left 4
    (Finset.card_le_card (subset_b2UnaryClosure (subfunctions φ.eval Y)))).trans
    (four_mul_card_b2UnaryClosure_le φ Y)
  rcases max_cases 8 (16 ^ φ.leafSizeIn Y) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax] at h
    have h2 : #(subfunctions φ.eval Y) ≤ 2 := by omega
    exact le_trans h2 (by have : 1 ≤ 16 ^ φ.leafSizeIn Y := Nat.one_le_pow _ _ (by decide); omega)
  · rw [hmax] at h
    omega

end

private lemma subfunctions_congr [Finite α] {f₁ f₂ : (α → Bool) → Bool}
    (hf : ∀ v, f₁ v = f₂ v) (Y : Finset α) :
    subfunctions f₁ Y = subfunctions f₂ Y := by
  ext g
  simp [mem_subfunctions, hf]

private lemma two_mul_sixteen_pow_eq (l : ℕ) : 2 * 16 ^ l = 2 ^ (4 * l + 1) := by
  rw [pow_succ', show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, mul_comm 4 l]

/-- **Neciporuk's bound for $B_2$ formulas** (product form):
`∏ i ∈ s, #(subfunctions f (B i)) ≤ 2 ^ (4 * φ.leafSize + #s)` for pairwise disjoint blocks `B`. -/
theorem prod_card_subfunctions_le_of_b2Formula {ι : Type*} [Finite α]
    {f : (α → Bool) → Bool} {φ : B2Formula α} (hφ : φ.Computes f)
    {s : Finset ι} {B : ι → Finset α} (hB : (s : Set ι).PairwiseDisjoint B) :
    ∏ i ∈ s, #(subfunctions f (B i)) ≤ 2 ^ (4 * φ.leafSize + #s) := by
  simp_rw [← subfunctions_congr hφ]
  have hterm : ∀ i ∈ s, #(subfunctions φ.eval (B i)) ≤ 2 ^ (4 * φ.leafSizeIn (B i) + 1) := by
    intro i _
    rw [← two_mul_sixteen_pow_eq]
    exact card_subfunctions_b2_le φ (B i)
  calc ∏ i ∈ s, #(subfunctions φ.eval (B i))
    _ ≤ ∏ i ∈ s, 2 ^ (4 * φ.leafSizeIn (B i) + 1) := Finset.prod_le_prod hterm
    _ = 2 ^ (∑ i ∈ s, (4 * φ.leafSizeIn (B i) + 1)) := by
      rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ (4 * φ.leafSize + #s) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      have hsum := sum_b2_leafSizeIn_le_leafSize hB φ
      omega

/-- **Neciporuk's bound for $B_2$ formulas** (logarithmic form):
`∑ i ∈ s, Nat.clog 2 #(subfunctions f (B i)) ≤ 4 * φ.leafSize + #s`. -/
theorem sum_clog_card_subfunctions_le_of_b2Formula {ι : Type*} [Finite α]
    {f : (α → Bool) → Bool} {φ : B2Formula α} (hφ : φ.Computes f)
    {s : Finset ι} {B : ι → Finset α} (hB : (s : Set ι).PairwiseDisjoint B) :
    ∑ i ∈ s, Nat.clog 2 #(subfunctions f (B i)) ≤ 4 * φ.leafSize + #s := by
  have hterm : ∀ i ∈ s, Nat.clog 2 #(subfunctions f (B i)) ≤ 4 * φ.leafSizeIn (B i) + 1 := by
    intro i _
    have hcard : #(subfunctions f (B i)) ≤ 2 ^ (4 * φ.leafSizeIn (B i) + 1) := by
      rw [← subfunctions_congr hφ, ← two_mul_sixteen_pow_eq]
      exact card_subfunctions_b2_le φ (B i)
    exact Nat.clog_le_of_le_pow hcard
  calc ∑ i ∈ s, Nat.clog 2 #(subfunctions f (B i))
    _ ≤ ∑ i ∈ s, (4 * φ.leafSizeIn (B i) + 1) := Finset.sum_le_sum hterm
    _ = 4 * (∑ i ∈ s, φ.leafSizeIn (B i)) + #s := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ 4 * φ.leafSize + #s := by
      have hsum := sum_b2_leafSizeIn_le_leafSize hB φ
      omega

/-- **Neciporuk's bound for minimum $B_2$ formula leaf size**:
`∑ i ∈ s, Nat.clog 2 #(subfunctions f (B i)) ≤ 4 * minB2LeafSize f + #s`. -/
theorem sum_clog_card_subfunctions_le_minB2LeafSize {ι : Type*} [Finite α]
    {f : (α → Bool) → Bool} {s : Finset ι} {B : ι → Finset α}
    (hB : (s : Set ι).PairwiseDisjoint B) :
    ∑ i ∈ s, Nat.clog 2 #(subfunctions f (B i)) ≤ 4 * minB2LeafSize f + #s := by
  obtain ⟨φ, hφ, hL⟩ := exists_minB2LeafSize_eq f
  rw [← hL]
  exact sum_clog_card_subfunctions_le_of_b2Formula hφ hB

end B2Neciporuk

/-! ### Neciporuk's Bound for Deterministic Branching Programs -/

section BranchingProgramNeciporuk

variable {α : Type*} [DecidableEq α]

/-- Number of query nodes in a `BranchingProgram.Nodes` sequence reading variables in `Y`. -/
@[expose] def nodesBlockCount (Y : Finset α) :
    {n : ℕ} → BranchingProgram.Nodes α Bool n → ℕ
  | _, .empty => 0
  | _, .node P (.sink _) => nodesBlockCount Y P
  | _, .node P (.branch i _) => nodesBlockCount Y P + if i ∈ Y then 1 else 0

/-- Number of query nodes of a deterministic branching program `P` reading variables in `Y`. -/
@[expose] def bpNodesInBlock (P : BranchingProgram α Bool) (Y : Finset α) : ℕ :=
  nodesBlockCount Y P.nodes

private lemma nodesBlockCount_le {n : ℕ} (Y : Finset α)
    (P : BranchingProgram.Nodes α Bool n) : nodesBlockCount Y P ≤ n := by
  induction P with
  | empty => simp [nodesBlockCount]
  | node P step ih =>
    cases step with
    | sink _ => simp [nodesBlockCount]; omega
    | branch i _ => simp [nodesBlockCount]; split_ifs <;> omega

lemma bpNodesInBlock_le_size (P : BranchingProgram α Bool) (Y : Finset α) :
    bpNodesInBlock P Y ≤ P.size :=
  nodesBlockCount_le Y P.nodes

private lemma sum_nodesBlockCount_le {ι : Type*} {n : ℕ}
    (P : BranchingProgram.Nodes α Bool n) {s : Finset ι} {B : ι → Finset α}
    (hB : (s : Set ι).PairwiseDisjoint B) :
    ∑ j ∈ s, nodesBlockCount (B j) P ≤ n := by
  induction P with
  | empty => simp [nodesBlockCount]
  | @node n P step ih =>
    cases step with
    | sink _ =>
      simp only [nodesBlockCount]
      exact le_trans ih (Nat.le_succ _)
    | branch i _ =>
      simp only [nodesBlockCount, Finset.sum_add_distrib]
      have hdisj : ∑ j ∈ s, (if i ∈ B j then 1 else 0) ≤ 1 := by
        by_cases hmem : ∃ j₀ ∈ s, i ∈ B j₀
        · obtain ⟨j₀, hj₀, hij₀⟩ := hmem
          rw [Finset.sum_eq_single j₀]
          · simp [hij₀]
          · intro j hj hne
            have hdisj := hB hj₀ hj hne.symm
            have hnot : i ∉ B j := Finset.disjoint_left.mp hdisj hij₀
            simp [hnot]
          · intro h
            exact absurd hj₀ h
        · push Not at hmem
          have hz : ∑ j ∈ s, (if i ∈ B j then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [hmem j hj]
          omega
      omega

/-- Sum of query-node counts over pairwise disjoint blocks is at most `P.size`. -/
theorem sum_bpNodesInBlock_le_size {ι : Type*} (P : BranchingProgram α Bool)
    {s : Finset ι} {B : ι → Finset α} (hB : (s : Set ι).PairwiseDisjoint B) :
    ∑ j ∈ s, bpNodesInBlock P (B j) ≤ P.size :=
  sum_nodesBlockCount_le P.nodes hB

private def nodesQueryIndices (Y : Finset α) :
    {n : ℕ} → BranchingProgram.Nodes α Bool n → Finset (Fin n)
  | _, .empty => ∅
  | _, .node P (.sink _) => (nodesQueryIndices Y P).map Fin.castSuccEmb
  | n + 1, .node P (.branch i _) =>
    if i ∈ Y then
      insert (Fin.last n) ((nodesQueryIndices Y P).map Fin.castSuccEmb)
    else
      (nodesQueryIndices Y P).map Fin.castSuccEmb

private lemma card_nodesQueryIndices (Y : Finset α) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes α Bool n),
      #(nodesQueryIndices Y P) = nodesBlockCount Y P
  | _, .empty => rfl
  | _, .node P (.sink _) => by
    simp [nodesQueryIndices, nodesBlockCount, card_nodesQueryIndices Y P]
  | n + 1, .node P (.branch i _) => by
    simp only [nodesQueryIndices, nodesBlockCount]
    by_cases hi : i ∈ Y
    · simp only [hi, ↓reduceIte]
      have hnot : Fin.last n ∉ (nodesQueryIndices Y P).map Fin.castSuccEmb := by
        simp
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, card_nodesQueryIndices Y P]
    · simp only [hi, ↓reduceIte, Finset.card_map, card_nodesQueryIndices Y P, add_zero]

private def nodesTarget (Y : Finset α) (z : α → Bool) :
    {n : ℕ} → BranchingProgram.Nodes α Bool n → Fin n → Fin n ⊕ Bool
  | _, .empty, v => v.elim0
  | _, .node P (.sink b), v =>
    Fin.lastCases (.inr b) (fun u ↦ (nodesTarget Y z P u).map Fin.castSucc id) v
  | n + 1, .node P (.branch i next), v =>
    Fin.lastCases
      (if i ∈ Y then .inl (Fin.last n)
       else (nodesTarget Y z P (next (z i))).map Fin.castSucc id)
      (fun u ↦ (nodesTarget Y z P u).map Fin.castSucc id)
      v

private lemma nodesTarget_mem (Y : Finset α) (z : α → Bool) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes α Bool n) (v : Fin n) {q : Fin n},
      nodesTarget Y z P v = .inl q → q ∈ nodesQueryIndices Y P
  | _, .empty, v, _, _ => v.elim0
  | _, .node P (.sink b), v, q, hq => by
    refine Fin.lastCases ?_ ?_ v hq
    · intro h
      simp [nodesTarget] at h
    · intro u h
      simp only [nodesTarget, Fin.lastCases_castSucc] at h
      cases ht : nodesTarget Y z P u with
      | inl q₀ =>
        rw [ht] at h
        simp only [Sum.map_inl, Sum.inl.injEq] at h
        subst h
        simp only [nodesQueryIndices, Finset.mem_map, Fin.castSuccEmb_apply]
        exact ⟨q₀, nodesTarget_mem Y z P u ht, rfl⟩
      | inr c =>
        rw [ht] at h
        simp at h
  | n + 1, .node P (.branch i next), v, q, hq => by
    refine Fin.lastCases ?_ ?_ v hq
    · intro h
      simp only [nodesTarget, Fin.lastCases_last] at h
      by_cases hi : i ∈ Y
      · simp only [hi, ↓reduceIte, Sum.inl.injEq] at h
        subst h
        simp [nodesQueryIndices, hi]
      · simp only [hi, ↓reduceIte] at h
        cases ht : nodesTarget Y z P (next (z i)) with
        | inl q₀ =>
          rw [ht] at h
          simp only [Sum.map_inl, Sum.inl.injEq] at h
          subst h
          have hmem : q₀ ∈ nodesQueryIndices Y P :=
            nodesTarget_mem Y z P (next (z i)) ht
          simp only [nodesQueryIndices, hi, ↓reduceIte, Finset.mem_map, Fin.castSuccEmb_apply]
          exact ⟨q₀, hmem, rfl⟩
        | inr c =>
          rw [ht] at h
          simp at h
    · intro u h
      simp only [nodesTarget, Fin.lastCases_castSucc] at h
      cases ht : nodesTarget Y z P u with
      | inl q₀ =>
        rw [ht] at h
        simp only [Sum.map_inl, Sum.inl.injEq] at h
        subst h
        have hmem : q₀ ∈ nodesQueryIndices Y P := nodesTarget_mem Y z P u ht
        simp only [nodesQueryIndices]
        split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨q₀, hmem, rfl⟩)
        · exact Finset.mem_map.2 ⟨q₀, hmem, rfl⟩
      | inr c =>
        rw [ht] at h
        simp at h

private def nodesEdgeSig (Y : Finset α) (z : α → Bool) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes α Bool n) (q : Fin n),
      q ∈ nodesQueryIndices Y P → (Fin n ⊕ Bool) × (Fin n ⊕ Bool)
  | _, .empty, q, hq => absurd hq (by simp [nodesQueryIndices])
  | _, .node P (.sink _), q, hq =>
    Fin.lastCases
      (fun h ↦ by simp [nodesQueryIndices] at h)
      (fun u hu ↦
        have hu' : u ∈ nodesQueryIndices Y P := by
          simpa [nodesQueryIndices] using hu
        let p := nodesEdgeSig Y z P u hu'
        (p.1.map Fin.castSucc id, p.2.map Fin.castSucc id))
      q hq
  | n + 1, .node P (.branch i next), q, hq =>
    Fin.lastCases
      (fun _ ↦
        ((nodesTarget Y z P (next false)).map Fin.castSucc id,
         (nodesTarget Y z P (next true)).map Fin.castSucc id))
      (fun u hu ↦
        have hu' : u ∈ nodesQueryIndices Y P := by
          simp only [nodesQueryIndices] at hu
          split_ifs at hu
          · rcases Finset.mem_insert.1 hu with heq | hmap
            · exact absurd heq (Fin.castSucc_lt_last u).ne
            · simpa using hmap
          · simpa using hu
        let p := nodesEdgeSig Y z P u hu'
        (p.1.map Fin.castSucc id, p.2.map Fin.castSucc id))
      q hq

private lemma eval_eq_of_nodesTarget_eq_inr (Y : Finset α) (z : α → Bool) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes α Bool n) (v : Fin n) {b : Bool},
      nodesTarget Y z P v = .inr b → ∀ x, P.eval (outsideAssign Y z x) v = b
  | _, .empty, v, _, _, _ => v.elim0
  | _, .node P (.sink c), v, b, h, x => by
    refine Fin.lastCases ?_ ?_ v h
    · intro h0
      simp only [nodesTarget, Fin.lastCases_last, Sum.inr.injEq] at h0
      simpa using h0
    · intro u h0
      simp only [nodesTarget, Fin.lastCases_castSucc] at h0
      cases ht : nodesTarget Y z P u with
      | inl _ => rw [ht] at h0; simp at h0
      | inr c' =>
        rw [ht] at h0
        simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at h0
        subst h0
        simpa using eval_eq_of_nodesTarget_eq_inr Y z P u ht x
  | n + 1, .node P (.branch i next), v, b, h, x => by
    refine Fin.lastCases ?_ ?_ v h
    · intro h0
      simp only [nodesTarget, Fin.lastCases_last] at h0
      by_cases hi : i ∈ Y
      · simp only [hi, ↓reduceIte] at h0
        simp at h0
      · simp only [hi, ↓reduceIte] at h0
        cases ht : nodesTarget Y z P (next (z i)) with
        | inl _ => rw [ht] at h0; simp at h0
        | inr c' =>
          rw [ht] at h0
          simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at h0
          subst h0
          simp only [BranchingProgram.Nodes.eval_node_last_branch, outsideAssign_apply, hi,
            ↓reduceIte]
          exact eval_eq_of_nodesTarget_eq_inr Y z P (next (z i)) ht x
    · intro u h0
      simp only [nodesTarget, Fin.lastCases_castSucc] at h0
      cases ht : nodesTarget Y z P u with
      | inl _ => rw [ht] at h0; simp at h0
      | inr c' =>
        rw [ht] at h0
        simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at h0
        subst h0
        simpa using eval_eq_of_nodesTarget_eq_inr Y z P u ht x

private lemma sum_map_castSucc_inj {n : ℕ} {a b : Fin n ⊕ Bool}
    (h : a.map Fin.castSucc id = b.map Fin.castSucc id) : a = b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Fin.castSucc_injective n (by simpa using h))
    | inr b => simp at h
  | inr a =>
    cases b with
    | inl b => simp at h
    | inr b => simpa using h

private lemma eval_eq_of_nodesTarget_and_edgeSig (Y : Finset α) (z₁ z₂ : α → Bool) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes α Bool n),
      (∀ q (hq : q ∈ nodesQueryIndices Y P),
        nodesEdgeSig Y z₁ P q hq = nodesEdgeSig Y z₂ P q hq) →
      ∀ v₁ v₂ : Fin n,
        nodesTarget Y z₁ P v₁ = nodesTarget Y z₂ P v₂ →
        ∀ x, P.eval (outsideAssign Y z₁ x) v₁ = P.eval (outsideAssign Y z₂ x) v₂
  | _, .empty, _, v₁, _, _, _ => v₁.elim0
  | n + 1, .node P (.sink b), hsig, v₁, v₂, ht, x => by
    have hsigP : ∀ q (hq : q ∈ nodesQueryIndices Y P),
        nodesEdgeSig Y z₁ P q hq = nodesEdgeSig Y z₂ P q hq := by
      intro q hq
      have hq' : q.castSucc ∈ nodesQueryIndices Y (P.node (.sink b)) := by
        simpa [nodesQueryIndices] using hq
      have h := hsig q.castSucc hq'
      simp only [nodesEdgeSig, Fin.lastCases_castSucc, Prod.mk.injEq] at h
      exact Prod.ext (sum_map_castSucc_inj h.1) (sum_map_castSucc_inj h.2)
    refine Fin.lastCases ?_ ?_ v₁ ht
    · intro ht1
      simp only [nodesTarget, Fin.lastCases_last] at ht1
      refine Fin.lastCases ?_ ?_ v₂ ht1
      · intro _
        simp
      · intro u₂ ht2
        simp only [Fin.lastCases_castSucc] at ht2
        cases h2 : nodesTarget Y z₂ P u₂ with
        | inl _ => rw [h2] at ht2; simp at ht2
        | inr c =>
          rw [h2] at ht2
          simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at ht2
          subst ht2
          simp [eval_eq_of_nodesTarget_eq_inr Y z₂ P u₂ h2 x]
    · intro u₁ ht1
      simp only [nodesTarget, Fin.lastCases_castSucc] at ht1
      refine Fin.lastCases ?_ ?_ v₂ ht1
      · intro ht2
        simp only [Fin.lastCases_last] at ht2
        cases h1 : nodesTarget Y z₁ P u₁ with
        | inl _ => rw [h1] at ht2; simp at ht2
        | inr c =>
          rw [h1] at ht2
          simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at ht2
          subst ht2
          simp [eval_eq_of_nodesTarget_eq_inr Y z₁ P u₁ h1 x]
      · intro u₂ ht2
        simp only [Fin.lastCases_castSucc] at ht2
        simpa using eval_eq_of_nodesTarget_and_edgeSig Y z₁ z₂ P hsigP u₁ u₂
          (sum_map_castSucc_inj ht2) x
  | n + 1, .node P (.branch i next), hsig, v₁, v₂, ht, x => by
    have hsigP : ∀ q (hq : q ∈ nodesQueryIndices Y P),
        nodesEdgeSig Y z₁ P q hq = nodesEdgeSig Y z₂ P q hq := by
      intro q hq
      have hq' : q.castSucc ∈ nodesQueryIndices Y (P.node (.branch i next)) := by
        simp only [nodesQueryIndices]
        split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨q, hq, rfl⟩)
        · exact Finset.mem_map.2 ⟨q, hq, rfl⟩
      have h := hsig q.castSucc hq'
      simp only [nodesEdgeSig, Fin.lastCases_castSucc, Prod.mk.injEq] at h
      exact Prod.ext (sum_map_castSucc_inj h.1) (sum_map_castSucc_inj h.2)
    by_cases hi : i ∈ Y
    · have hqLast : Fin.last n ∈ nodesQueryIndices Y (P.node (.branch i next)) := by
        simp [nodesQueryIndices, hi]
      have hlastSig := hsig (Fin.last n) hqLast
      simp only [nodesEdgeSig, Fin.lastCases_last, Prod.mk.injEq] at hlastSig
      have hnextFalse :
          nodesTarget Y z₁ P (next false) = nodesTarget Y z₂ P (next false) :=
        sum_map_castSucc_inj hlastSig.1
      have hnextTrue :
          nodesTarget Y z₁ P (next true) = nodesTarget Y z₂ P (next true) :=
        sum_map_castSucc_inj hlastSig.2
      refine Fin.lastCases ?_ ?_ v₁ ht
      · intro ht1
        simp only [nodesTarget, Fin.lastCases_last, hi, ↓reduceIte] at ht1
        refine Fin.lastCases ?_ ?_ v₂ ht1
        · intro _
          simp only [BranchingProgram.Nodes.eval_node_last_branch, outsideAssign_apply, hi,
            ↓reduceIte]
          cases hx : x i
          · exact eval_eq_of_nodesTarget_and_edgeSig Y z₁ z₂ P hsigP
              (next false) (next false) hnextFalse x
          · exact eval_eq_of_nodesTarget_and_edgeSig Y z₁ z₂ P hsigP
              (next true) (next true) hnextTrue x
        · intro u₂ ht2
          simp only [Fin.lastCases_castSucc] at ht2
          cases h2 : nodesTarget Y z₂ P u₂ with
          | inl q₂ =>
            rw [h2] at ht2
            simp only [Sum.map_inl, Sum.inl.injEq] at ht2
            exact absurd ht2.symm (Fin.castSucc_lt_last q₂).ne
          | inr c =>
            rw [h2] at ht2
            simp at ht2
      · intro u₁ ht1
        simp only [nodesTarget, Fin.lastCases_castSucc] at ht1
        refine Fin.lastCases ?_ ?_ v₂ ht1
        · intro ht2
          simp only [Fin.lastCases_last, hi, ↓reduceIte] at ht2
          cases h1 : nodesTarget Y z₁ P u₁ with
          | inl q₁ =>
            rw [h1] at ht2
            simp only [Sum.map_inl, Sum.inl.injEq] at ht2
            exact absurd ht2 (Fin.castSucc_lt_last q₁).ne
          | inr c =>
            rw [h1] at ht2
            simp at ht2
        · intro u₂ ht2
          simp only [Fin.lastCases_castSucc] at ht2
          simpa using eval_eq_of_nodesTarget_and_edgeSig Y z₁ z₂ P hsigP u₁ u₂
            (sum_map_castSucc_inj ht2) x
    · refine Fin.lastCases ?_ ?_ v₁ ht
      · intro ht1
        simp only [nodesTarget, Fin.lastCases_last, hi, ↓reduceIte] at ht1
        refine Fin.lastCases ?_ ?_ v₂ ht1
        · intro ht2
          simp only [Fin.lastCases_last] at ht2
          simp only [BranchingProgram.Nodes.eval_node_last_branch, outsideAssign_apply, hi,
            ↓reduceIte]
          exact eval_eq_of_nodesTarget_and_edgeSig Y z₁ z₂ P hsigP
            (next (z₁ i)) (next (z₂ i)) (sum_map_castSucc_inj ht2) x
        · intro u₂ ht2
          simp only [Fin.lastCases_castSucc] at ht2
          simp only [BranchingProgram.Nodes.eval_node_last_branch,
            BranchingProgram.Nodes.eval_node_castSucc, outsideAssign_apply, hi, ↓reduceIte]
          exact eval_eq_of_nodesTarget_and_edgeSig Y z₁ z₂ P hsigP
            (next (z₁ i)) u₂ (sum_map_castSucc_inj ht2) x
      · intro u₁ ht1
        simp only [nodesTarget, Fin.lastCases_castSucc] at ht1
        refine Fin.lastCases ?_ ?_ v₂ ht1
        · intro ht2
          simp only [Fin.lastCases_last, hi, ↓reduceIte] at ht2
          simp only [BranchingProgram.Nodes.eval_node_castSucc,
            BranchingProgram.Nodes.eval_node_last_branch, outsideAssign_apply, hi, ↓reduceIte]
          exact eval_eq_of_nodesTarget_and_edgeSig Y z₁ z₂ P hsigP
            u₁ (next (z₂ i)) (sum_map_castSucc_inj ht2) x
        · intro u₂ ht2
          simp only [Fin.lastCases_castSucc] at ht2
          simpa using eval_eq_of_nodesTarget_and_edgeSig Y z₁ z₂ P hsigP u₁ u₂
            (sum_map_castSucc_inj ht2) x

private lemma nodesEdgeSig_mem (Y : Finset α) (z : α → Bool) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes α Bool n) (q : Fin n)
      (hq : q ∈ nodesQueryIndices Y P),
      (∀ q₁, (nodesEdgeSig Y z P q hq).1 = .inl q₁ → q₁ ∈ nodesQueryIndices Y P) ∧
        (∀ q₂, (nodesEdgeSig Y z P q hq).2 = .inl q₂ → q₂ ∈ nodesQueryIndices Y P)
  | _, .empty, q, hq => absurd hq (by simp [nodesQueryIndices])
  | _, .node P (.sink _), q, hq => by
    refine Fin.lastCases (fun h ↦ absurd h (by simp [nodesQueryIndices])) ?_ q hq
    intro u hu
    have hu' : u ∈ nodesQueryIndices Y P := by simpa [nodesQueryIndices] using hu
    have ih := nodesEdgeSig_mem Y z P u hu'
    simp only [nodesEdgeSig, Fin.lastCases_castSucc]
    constructor
    · intro q₁ h1
      cases hfst : (nodesEdgeSig Y z P u hu').1 with
      | inl q₀ =>
        rw [hfst] at h1
        simp only [Sum.map_inl, Sum.inl.injEq] at h1
        subst h1
        simpa [nodesQueryIndices] using ih.1 q₀ hfst
      | inr c => rw [hfst] at h1; simp at h1
    · intro q₂ h2
      cases hsnd : (nodesEdgeSig Y z P u hu').2 with
      | inl q₀ =>
        rw [hsnd] at h2
        simp only [Sum.map_inl, Sum.inl.injEq] at h2
        subst h2
        simpa [nodesQueryIndices] using ih.2 q₀ hsnd
      | inr c => rw [hsnd] at h2; simp at h2
  | n + 1, .node P (.branch i next), q, hq => by
    refine Fin.lastCases ?_ ?_ q hq
    · intro h
      have hi : i ∈ Y := by
        by_contra hni
        simp [nodesQueryIndices, hni] at h
      simp only [nodesEdgeSig, Fin.lastCases_last]
      constructor
      · intro q₁ h1
        cases ht : nodesTarget Y z P (next false) with
        | inl q₀ =>
          rw [ht] at h1
          simp only [Sum.map_inl, Sum.inl.injEq] at h1
          subst h1
          have hmem := nodesTarget_mem Y z P (next false) ht
          simp only [nodesQueryIndices, hi, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨q₀, hmem, rfl⟩)
        | inr c => rw [ht] at h1; simp at h1
      · intro q₂ h2
        cases ht : nodesTarget Y z P (next true) with
        | inl q₀ =>
          rw [ht] at h2
          simp only [Sum.map_inl, Sum.inl.injEq] at h2
          subst h2
          have hmem := nodesTarget_mem Y z P (next true) ht
          simp only [nodesQueryIndices, hi, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨q₀, hmem, rfl⟩)
        | inr c => rw [ht] at h2; simp at h2
    · intro u hu
      have hu' : u ∈ nodesQueryIndices Y P := by
        simp only [nodesQueryIndices] at hu
        split_ifs at hu
        · rcases Finset.mem_insert.1 hu with heq | hmap
          · exact absurd heq (Fin.castSucc_lt_last u).ne
          · simpa using hmap
        · simpa using hu
      have ih := nodesEdgeSig_mem Y z P u hu'
      simp only [nodesEdgeSig, Fin.lastCases_castSucc]
      constructor
      · intro q₁ h1
        cases hfst : (nodesEdgeSig Y z P u hu').1 with
        | inl q₀ =>
          rw [hfst] at h1
          simp only [Sum.map_inl, Sum.inl.injEq] at h1
          subst h1
          have hmem := ih.1 q₀ hfst
          simp only [nodesQueryIndices]
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨q₀, hmem, rfl⟩)
          · exact Finset.mem_map.2 ⟨q₀, hmem, rfl⟩
        | inr c => rw [hfst] at h1; simp at h1
      · intro q₂ h2
        cases hsnd : (nodesEdgeSig Y z P u hu').2 with
        | inl q₀ =>
          rw [hsnd] at h2
          simp only [Sum.map_inl, Sum.inl.injEq] at h2
          subst h2
          have hmem := ih.2 q₀ hsnd
          simp only [nodesQueryIndices]
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨q₀, hmem, rfl⟩)
          · exact Finset.mem_map.2 ⟨q₀, hmem, rfl⟩
        | inr c => rw [hsnd] at h2; simp at h2

private def packTarget {n : ℕ} {Q : Finset (Fin n)} :
    ∀ t : Fin n ⊕ Bool, (∀ q, t = .inl q → q ∈ Q) → { q : Fin n // q ∈ Q } ⊕ Bool
  | .inl q, h => .inl ⟨q, h q rfl⟩
  | .inr b, _ => .inr b

private lemma packTarget_inj {n : ℕ} {Q : Finset (Fin n)}
    {t₁ t₂ : Fin n ⊕ Bool} {h₁ : ∀ q, t₁ = .inl q → q ∈ Q}
    {h₂ : ∀ q, t₂ = .inl q → q ∈ Q}
    (hp : packTarget t₁ h₁ = packTarget t₂ h₂) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;> simp only [packTarget, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq]
    at hp <;> simp_all

/-- **Neciporuk's lemma for deterministic branching programs**:
a branching program `P` with `q = bpNodesInBlock P Y` query nodes reading coordinates in `Y`
has at most `(q + 2) ^ (2 * q + 1)` subfunctions on `Y` (and at most `2` when `q = 0`). -/
theorem card_subfunctions_bp_le [Finite α] (P : BranchingProgram α Bool) (Y : Finset α) :
    #(subfunctions P.eval Y) ≤ (bpNodesInBlock P Y + 2) ^ (2 * bpNodesInBlock P Y + 1) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let Q := nodesQueryIndices Y P.nodes
  let Target := { q : Fin P.size // q ∈ Q } ⊕ Bool
  let Summary := Target × ({ q : Fin P.size // q ∈ Q } → Target × Target)
  let summarize : (α → Bool) → Summary := fun z ↦
    (packTarget (nodesTarget Y z P.nodes P.start)
      (fun q hq ↦ nodesTarget_mem Y z P.nodes P.start hq),
     fun q ↦
      (packTarget (nodesEdgeSig Y z P.nodes q.1 q.2).1
        (nodesEdgeSig_mem Y z P.nodes q.1 q.2).1,
       packTarget (nodesEdgeSig Y z P.nodes q.1 q.2).2
        (nodesEdgeSig_mem Y z P.nodes q.1 q.2).2))
  have hsummary_inj : ∀ z₁ z₂ : α → Bool,
      summarize z₁ = summarize z₂ →
      (fun x ↦ P.eval (outsideAssign Y z₁ x)) = (fun x ↦ P.eval (outsideAssign Y z₂ x)) := by
    intro z₁ z₂ hsum
    have hpair := Prod.ext_iff.1 hsum
    have hstart : nodesTarget Y z₁ P.nodes P.start = nodesTarget Y z₂ P.nodes P.start :=
      packTarget_inj hpair.1
    have hsig : ∀ q (hq : q ∈ nodesQueryIndices Y P.nodes),
        nodesEdgeSig Y z₁ P.nodes q hq = nodesEdgeSig Y z₂ P.nodes q hq := by
      intro q hq
      have hqfn := congrFun hpair.2 ⟨q, hq⟩
      have hqpair := Prod.ext_iff.1 hqfn
      exact Prod.ext (packTarget_inj hqpair.1) (packTarget_inj hqpair.2)
    funext x
    exact eval_eq_of_nodesTarget_and_edgeSig Y z₁ z₂ P.nodes hsig P.start P.start hstart x
  have hcard : #(subfunctions P.eval Y) ≤ Fintype.card Summary := by
    let subf : Summary → (α → Bool) → Bool := fun s ↦
      if hs : ∃ z, summarize z = s then
        fun x ↦ P.eval (outsideAssign Y hs.choose x)
      else fun _ ↦ false
    have hsub : subfunctions P.eval Y ⊆ Finset.univ.image subf := by
      intro g hg
      obtain ⟨z, rfl⟩ := mem_subfunctions.1 hg
      refine Finset.mem_image.2 ⟨summarize z, Finset.mem_univ _, ?_⟩
      have hex : ∃ z', summarize z' = summarize z := ⟨z, rfl⟩
      simp only [subf, hex, ↓reduceDIte]
      exact hsummary_inj hex.choose z hex.choose_spec
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_image_le).trans (by simp [Finset.card_univ]))
  have hQcard : Fintype.card { q : Fin P.size // q ∈ Q } = bpNodesInBlock P Y := by
    rw [Fintype.card_coe]
    exact card_nodesQueryIndices Y P.nodes
  have hTargetCard : Fintype.card Target = bpNodesInBlock P Y + 2 := by
    simp [Target, Fintype.card_sum, hQcard]
  have hSummaryCard :
      Fintype.card Summary = (bpNodesInBlock P Y + 2) ^ (2 * bpNodesInBlock P Y + 1) := by
    calc Fintype.card Summary
      _ = Fintype.card Target * (Fintype.card Target * Fintype.card Target) ^
            Fintype.card { q : Fin P.size // q ∈ Q } := by
          simp [Summary, Fintype.card_prod]
      _ = (bpNodesInBlock P Y + 2) *
            ((bpNodesInBlock P Y + 2) ^ 2) ^ bpNodesInBlock P Y := by
          rw [hTargetCard, hQcard, sq]
      _ = (bpNodesInBlock P Y + 2) ^ (2 * bpNodesInBlock P Y + 1) := by
          rw [← pow_mul, mul_comm 2, ← pow_succ']
  rw [← hSummaryCard]
  exact hcard

/-- **Neciporuk's bound for deterministic branching programs** (logarithmic form):
`∑ i ∈ T, (Nat.clog 2 #(subfunctions P.eval (B i)) - 1) ≤ 3 * P.size * Nat.clog 2 (P.size + 2)`. -/
theorem sum_clog_card_subfunctions_bp_le {ι : Type*} [Finite α]
    (P : BranchingProgram α Bool) {T : Finset ι} {B : ι → Finset α}
    (hB : (T : Set ι).PairwiseDisjoint B) :
    ∑ i ∈ T, (Nat.clog 2 #(subfunctions P.eval (B i)) - 1) ≤
      3 * P.size * Nat.clog 2 (P.size + 2) := by
  have hterm : ∀ i ∈ T,
      Nat.clog 2 #(subfunctions P.eval (B i)) - 1 ≤
        3 * bpNodesInBlock P (B i) * Nat.clog 2 (P.size + 2) := by
    intro i _
    set q := bpNodesInBlock P (B i)
    by_cases hq0 : q = 0
    · have hc : #(subfunctions P.eval (B i)) ≤ 2 := by
        simpa [q, hq0] using card_subfunctions_bp_le P (B i)
      have hlog : Nat.clog 2 #(subfunctions P.eval (B i)) ≤ 1 :=
        Nat.clog_le_of_le_pow (by simpa using hc)
      omega
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq0
      have hqle : q ≤ P.size := bpNodesInBlock_le_size P (B i)
      have hpowS : q + 2 ≤ 2 ^ Nat.clog 2 (P.size + 2) :=
        le_trans (Nat.add_le_add_right hqle 2) (Nat.le_pow_clog (by decide) (P.size + 2))
      have hc : #(subfunctions P.eval (B i)) ≤
          2 ^ ((2 * q + 1) * Nat.clog 2 (P.size + 2)) := by
        calc #(subfunctions P.eval (B i))
          _ ≤ (q + 2) ^ (2 * q + 1) := card_subfunctions_bp_le P (B i)
          _ ≤ (2 ^ Nat.clog 2 (P.size + 2)) ^ (2 * q + 1) := Nat.pow_le_pow_left hpowS _
          _ = 2 ^ ((2 * q + 1) * Nat.clog 2 (P.size + 2)) := by
            rw [← pow_mul, mul_comm]
      have hlog : Nat.clog 2 #(subfunctions P.eval (B i)) ≤
          (2 * q + 1) * Nat.clog 2 (P.size + 2) :=
        Nat.clog_le_of_le_pow hc
      have h2q : 2 * q + 1 ≤ 3 * q := by omega
      exact le_trans (Nat.sub_le _ 1)
        (le_trans hlog (Nat.mul_le_mul_right _ h2q))
  calc ∑ i ∈ T, (Nat.clog 2 #(subfunctions P.eval (B i)) - 1)
    _ ≤ ∑ i ∈ T, 3 * bpNodesInBlock P (B i) * Nat.clog 2 (P.size + 2) :=
      Finset.sum_le_sum hterm
    _ = 3 * (∑ i ∈ T, bpNodesInBlock P (B i)) * Nat.clog 2 (P.size + 2) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 3 * P.size * Nat.clog 2 (P.size + 2) := by
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul_left 3 (sum_bpNodesInBlock_le_size P hB)

end BranchingProgramNeciporuk

/-! ### Element Distinctness and Indirect Storage Access Lower Bounds -/

section Applications

open Cslib.Circuits.Boolean

/-- **Neciporuk's bound for Element Distinctness on $B_2$ formulas**:
if `m ≤ 2 ^ t` and `φ : B2Formula (Fin (m * (t + t)))` computes `elementDistinctness m (t + t)`,
then `m * (m - 1) * t ≤ 4 * φ.leafSize + m` (and hence also for `minB2LeafSize`). -/
theorem b2_leafSize_elementDistinctness {m t : ℕ} (hm : m ≤ 2 ^ t)
    {φ : B2Formula (Fin (m * (t + t)))} (hφ : φ.Computes (elementDistinctness m (t + t))) :
    m * (m - 1) * t ≤ 4 * φ.leafSize + m := by
  have hsub : ∀ i : Fin m,
      t * (m - 1) ≤ Nat.clog 2 #(subfunctions (elementDistinctness m (t + t))
        (blockBits (t + t) i)) := by
    intro i
    rw [subfunctions_eq_cslib_subfunctions, ← Nat.clog_pow 2 (t * (m - 1)) (by decide)]
    exact Nat.clog_mono_right 2 (two_pow_le_card_subfunctions_elementDistinctness hm i)
  have hsum := sum_clog_card_subfunctions_le_of_b2Formula hφ
    (s := (Finset.univ : Finset (Fin m))) (pairwiseDisjoint_blockBits (t + t))
  have hcard : #(Finset.univ : Finset (Fin m)) = m := by simp
  rw [hcard] at hsum
  have hlb : m * (m - 1) * t ≤
      ∑ i : Fin m, Nat.clog 2 #(subfunctions (elementDistinctness m (t + t))
        (blockBits (t + t) i)) := by
    calc m * (m - 1) * t
      _ = ∑ _i : Fin m, t * (m - 1) := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
      _ ≤ ∑ i : Fin m, Nat.clog 2 #(subfunctions (elementDistinctness m (t + t))
          (blockBits (t + t) i)) := Finset.sum_le_sum fun i _ ↦ hsub i
  exact le_trans hlb hsum

/-- **Neciporuk's bound for Element Distinctness on deterministic branching programs**:
if `m ≤ 2 ^ t` and `P` computes `elementDistinctness m (t + t)`, then
`m * (m - 1) * t - m ≤ 3 * P.size * Nat.clog 2 (P.size + 2)`. -/
theorem bp_size_elementDistinctness {m t : ℕ} (hm : m ≤ 2 ^ t)
    {P : BranchingProgram (Fin (m * (t + t))) Bool}
    (hP : ∀ x, P.eval x = elementDistinctness m (t + t) x) :
    m * (m - 1) * t - m ≤ 3 * P.size * Nat.clog 2 (P.size + 2) := by
  have hsub : ∀ i : Fin m,
      t * (m - 1) - 1 ≤ Nat.clog 2 #(subfunctions P.eval (blockBits (t + t) i)) - 1 := by
    intro i
    have hcongr : subfunctions P.eval (blockBits (t + t) i) =
        subfunctions (elementDistinctness m (t + t)) (blockBits (t + t) i) := by
      ext g
      simp [mem_subfunctions, hP]
    rw [hcongr, subfunctions_eq_cslib_subfunctions]
    refine Nat.sub_le_sub_right ?_ 1
    rw [← Nat.clog_pow 2 (t * (m - 1)) (by decide)]
    exact Nat.clog_mono_right 2 (two_pow_le_card_subfunctions_elementDistinctness hm i)
  have hsum := sum_clog_card_subfunctions_bp_le P
    (T := (Finset.univ : Finset (Fin m))) (pairwiseDisjoint_blockBits (t + t))
  by_cases h0 : t * (m - 1) = 0
  · have hmul0 : m * (m - 1) * t = 0 := by
      calc m * (m - 1) * t = m * (t * (m - 1)) := by ring
        _ = m * 0 := by rw [h0]
        _ = 0 := mul_zero m
    rw [hmul0, Nat.zero_sub]
    exact Nat.zero_le _
  · have hge1 : 1 ≤ t * (m - 1) := Nat.one_le_iff_ne_zero.2 h0
    have hlb : m * (m - 1) * t - m ≤
        ∑ i : Fin m, (Nat.clog 2 #(subfunctions P.eval (blockBits (t + t) i)) - 1) := by
      calc m * (m - 1) * t - m
        _ = m * (t * (m - 1)) - m * 1 := by rw [mul_one, mul_assoc, mul_comm (m - 1) t]
        _ = m * (t * (m - 1) - 1) := (Nat.mul_sub_left_distrib m _ 1).symm
        _ = ∑ _i : Fin m, (t * (m - 1) - 1) := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin m, (Nat.clog 2 #(subfunctions P.eval (blockBits (t + t) i)) - 1) :=
          Finset.sum_le_sum fun i _ ↦ hsub i
    exact le_trans hlb hsum

/-- Selector coordinate index `s < Nat.clog 2 m` in the input to `indirectStorageAccess k m`. -/
@[expose] def isaSelVar (k m : ℕ) (s : Fin (Nat.clog 2 m)) :
    Fin (Nat.clog 2 m + m * k + 2 ^ k) :=
  Fin.castAdd (2 ^ k) (Fin.castAdd (m * k) s)

/-- Coordinate index of bit `b` in address block `i` of `indirectStorageAccess k m`. -/
@[expose] def isaBlockVar (k m : ℕ) (i : Fin m) (b : Fin k) :
    Fin (Nat.clog 2 m + m * k + 2 ^ k) :=
  Fin.castAdd (2 ^ k) (Fin.natAdd (Nat.clog 2 m) (finProdFinEquiv (i, b)))

/-- Memory table coordinate index `idx < 2 ^ k` in the input to `indirectStorageAccess k m`. -/
@[expose] def isaTableVar (k m : ℕ) (idx : Fin (2 ^ k)) :
    Fin (Nat.clog 2 m + m * k + 2 ^ k) :=
  Fin.natAdd (Nat.clog 2 m + m * k) idx

/-- Finset of all coordinate indices in address block `i` of `indirectStorageAccess k m`. -/
@[expose] def isaBlock (k m : ℕ) (i : Fin m) :
    Finset (Fin (Nat.clog 2 m + m * k + 2 ^ k)) :=
  Finset.univ.image (isaBlockVar k m i)

private lemma isaBlockVar_injective (k m : ℕ) {i₁ i₂ : Fin m} {b₁ b₂ : Fin k}
    (h : isaBlockVar k m i₁ b₁ = isaBlockVar k m i₂ b₂) : (i₁, b₁) = (i₂, b₂) := by
  have hv : (finProdFinEquiv (i₁, b₁)).val = (finProdFinEquiv (i₂, b₂)).val := by
    have hval := congrArg Fin.val h
    simp only [isaBlockVar, Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  exact finProdFinEquiv.injective (Fin.ext hv)

private lemma pairwiseDisjoint_isaBlock (k m : ℕ) :
    ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (isaBlock k m) := by
  intro i₁ _ i₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨b₂, _, heq⟩ := Finset.mem_image.1 hp₂
  have hp := isaBlockVar_injective k m heq
  exact hne (congrArg Prod.fst hp).symm

private lemma isaSelVar_notMem_isaBlock (k m : ℕ) (i : Fin m) (s : Fin (Nat.clog 2 m)) :
    isaSelVar k m s ∉ isaBlock k m i := by
  intro h
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 h
  have hval := congrArg Fin.val hb
  simp only [isaSelVar, isaBlockVar, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma isaTableVar_notMem_isaBlock (k m : ℕ) (i : Fin m) (idx : Fin (2 ^ k)) :
    isaTableVar k m idx ∉ isaBlock k m i := by
  intro h
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 h
  have hval := congrArg Fin.val hb
  simp only [isaTableVar, isaBlockVar, Fin.val_natAdd, Fin.val_castAdd] at hval
  have hlt := (finProdFinEquiv (i, b)).isLt
  omega

/-- **Indirect Storage Access** $\mathrm{ISA}_{k, m}$ on `Nat.clog 2 m + m * k + 2 ^ k` bits:
reads a `Nat.clog 2 m`-bit selector `p`, `m` address blocks `x_0, ..., x_{m-1}` of `k` bits, and a
`2 ^ k`-bit table `T`, returning `T[int(x_{p mod m})]` (or `false` if `m = 0`). -/
@[expose] def indirectStorageAccess (k m : ℕ) :
    (Fin (Nat.clog 2 m + m * k + 2 ^ k) → Bool) → Bool :=
  fun w ↦
    if hm : m = 0 then
      false
    else
      let selBits : Fin (Nat.clog 2 m) → Bool := fun s ↦ w (isaSelVar k m s)
      let selVal : ℕ := (equivFin (Nat.clog 2 m) selBits).val % m
      let i : Fin m := ⟨selVal, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩
      let addrBits : Fin k → Bool := fun b ↦ w (isaBlockVar k m i b)
      let idx : Fin (2 ^ k) := equivFin k addrBits
      w (isaTableVar k m idx)

/-- Each address block of `indirectStorageAccess k m` (`i : Fin m`) has at least `2 ^ (2 ^ k)`
subfunctions. -/
theorem card_subfunctions_isa_ge (k m : ℕ) (i : Fin m) :
    2 ^ (2 ^ k) ≤ #(subfunctions (indirectStorageAccess k m) (isaBlock k m i)) := by
  have hm : m ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  let zOf : (Fin (2 ^ k) → Bool) → Fin (Nat.clog 2 m + m * k + 2 ^ k) → Bool :=
    fun T p ↦
      if hsel : p.val < Nat.clog 2 m then
        (equivFin (Nat.clog 2 m)).symm
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by decide) m)⟩ ⟨p.val, hsel⟩
      else if htab : Nat.clog 2 m + m * k ≤ p.val then
        T ⟨p.val - (Nat.clog 2 m + m * k), by omega⟩
      else
        false
  let fOf : (Fin (2 ^ k) → Bool) → (Fin (Nat.clog 2 m + m * k + 2 ^ k) → Bool) → Bool :=
    fun T x ↦ indirectStorageAccess k m (outsideAssign (isaBlock k m i) (zOf T) x)
  have heval_table : ∀ T (u : Fin k → Bool),
      fOf T (fun p ↦ if h : ∃ b, isaBlockVar k m i b = p then u h.choose else false) =
        T (equivFin k u) := by
    intro T u
    set x : Fin (Nat.clog 2 m + m * k + 2 ^ k) → Bool :=
      fun p ↦ if h : ∃ b, isaBlockVar k m i b = p then u h.choose else false
    set w := outsideAssign (isaBlock k m i) (zOf T) x
    have hsel : (fun s ↦ w (isaSelVar k m s)) =
        (equivFin (Nat.clog 2 m)).symm
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by decide) m)⟩ := by
      funext s
      have hnot := isaSelVar_notMem_isaBlock k m i s
      dsimp only [w]
      rw [outsideAssign_apply, ite_eq_right fun h ↦ absurd h hnot]
      simp only [zOf, isaSelVar, Fin.val_castAdd, s.isLt, ↓reduceDIte]
    have hselVal :
        (equivFin (Nat.clog 2 m) (fun s ↦ w (isaSelVar k m s))).val % m = i.val := by
      rw [hsel, Equiv.apply_symm_apply]
      exact Nat.mod_eq_of_lt i.isLt
    have haddr : (fun b ↦ w (isaBlockVar k m i b)) = u := by
      funext b
      have hmem : isaBlockVar k m i b ∈ isaBlock k m i :=
        Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩
      have hex : ∃ b', isaBlockVar k m i b' = isaBlockVar k m i b := ⟨b, rfl⟩
      have hb' : hex.choose = b :=
        congrArg Prod.snd (isaBlockVar_injective k m hex.choose_spec)
      simp [w, outsideAssign_apply, hmem, x, hex, hb']
    have htab : ∀ idx : Fin (2 ^ k), w (isaTableVar k m idx) = T idx := by
      intro idx
      have hnot := isaTableVar_notMem_isaBlock k m i idx
      have hlt : ¬ (isaTableVar k m idx).val < Nat.clog 2 m := by
        simp only [isaTableVar, Fin.val_natAdd]; omega
      have hge : Nat.clog 2 m + m * k ≤ (isaTableVar k m idx).val := by
        simp only [isaTableVar, Fin.val_natAdd]; omega
      dsimp only [w]
      rw [outsideAssign_apply, ite_eq_right fun h ↦ absurd h hnot]
      simp only [zOf, hlt, ↓reduceDIte, hge]
      congr 1
      ext
      simp [isaTableVar]
    simp only [fOf, indirectStorageAccess, hm, ↓reduceDIte]
    have hi_eq : (⟨(equivFin (Nat.clog 2 m) (fun s ↦ w (isaSelVar k m s))).val % m,
        Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩ : Fin m) = i :=
      Fin.ext hselVal
    change w (isaTableVar k m (equivFin k (fun b ↦ w (isaBlockVar k m
      ⟨(equivFin (Nat.clog 2 m) (fun s ↦ w (isaSelVar k m s))).val % m,
        Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩ b)))) = T (equivFin k u)
    rw [hi_eq, haddr, htab]
  have hinj : Function.Injective fOf := by
    intro T₁ T₂ hT
    funext idx
    have hu := congrFun hT
      (fun p ↦ if h : ∃ b, isaBlockVar k m i b = p then
        ((equivFin k).symm idx) h.choose else false)
    rw [heval_table T₁, heval_table T₂, Equiv.apply_symm_apply] at hu
    exact hu
  have hsub : Finset.univ.image fOf ⊆
      subfunctions (indirectStorageAccess k m) (isaBlock k m i) := by
    intro g hg
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hg
    exact mem_subfunctions.2 ⟨zOf T, rfl⟩
  calc 2 ^ (2 ^ k)
    _ = Fintype.card (Fin (2 ^ k) → Bool) := by simp
    _ = #(Finset.univ.image fOf) := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ #(subfunctions (indirectStorageAccess k m) (isaBlock k m i)) :=
      Finset.card_le_card hsub

/-- **Neciporuk's bound for Indirect Storage Access on $B_2$ formulas**: every `B2Formula`
computing `indirectStorageAccess k m` satisfies `m * 2 ^ k ≤ 4 * φ.leafSize + m`. -/
theorem b2_leafSize_isa {k m : ℕ}
    {φ : B2Formula (Fin (Nat.clog 2 m + m * k + 2 ^ k))}
    (hφ : φ.Computes (indirectStorageAccess k m)) :
    m * 2 ^ k ≤ 4 * φ.leafSize + m := by
  have hsub : ∀ i : Fin m,
      2 ^ k ≤ Nat.clog 2 #(subfunctions (indirectStorageAccess k m) (isaBlock k m i)) := by
    intro i
    have hpow : 2 ^ k = Nat.clog 2 (2 ^ (2 ^ k)) := (Nat.clog_pow 2 (2 ^ k) (by decide)).symm
    exact le_trans hpow.le (Nat.clog_mono_right 2 (card_subfunctions_isa_ge k m i))
  have hsum := sum_clog_card_subfunctions_le_of_b2Formula hφ
    (s := (Finset.univ : Finset (Fin m))) (pairwiseDisjoint_isaBlock k m)
  have hcard : #(Finset.univ : Finset (Fin m)) = m := by simp
  rw [hcard] at hsum
  have hlb : m * 2 ^ k ≤
      ∑ i : Fin m, Nat.clog 2 #(subfunctions (indirectStorageAccess k m) (isaBlock k m i)) := by
    calc m * 2 ^ k
      _ = ∑ _i : Fin m, 2 ^ k := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin m, Nat.clog 2 #(subfunctions (indirectStorageAccess k m) (isaBlock k m i)) :=
        Finset.sum_le_sum fun i _ ↦ hsub i
  exact le_trans hlb hsum

/-- **Neciporuk's bound for Indirect Storage Access on deterministic branching programs**:
every branching program `P` computing `indirectStorageAccess k m` satisfies
`m * 2 ^ k - m ≤ 3 * P.size * Nat.clog 2 (P.size + 2)`. -/
theorem bp_size_isa {k m : ℕ}
    {P : BranchingProgram (Fin (Nat.clog 2 m + m * k + 2 ^ k)) Bool}
    (hP : ∀ x, P.eval x = indirectStorageAccess k m x) :
    m * 2 ^ k - m ≤ 3 * P.size * Nat.clog 2 (P.size + 2) := by
  have hsub : ∀ i : Fin m,
      2 ^ k - 1 ≤ Nat.clog 2 #(subfunctions P.eval (isaBlock k m i)) - 1 := by
    intro i
    have hcongr : subfunctions P.eval (isaBlock k m i) =
        subfunctions (indirectStorageAccess k m) (isaBlock k m i) := by
      ext g
      simp [mem_subfunctions, hP]
    rw [hcongr]
    refine Nat.sub_le_sub_right ?_ 1
    have hpow : 2 ^ k = Nat.clog 2 (2 ^ (2 ^ k)) := (Nat.clog_pow 2 (2 ^ k) (by decide)).symm
    exact le_trans hpow.le (Nat.clog_mono_right 2 (card_subfunctions_isa_ge k m i))
  have hsum := sum_clog_card_subfunctions_bp_le P
    (T := (Finset.univ : Finset (Fin m))) (pairwiseDisjoint_isaBlock k m)
  have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have hlb : m * 2 ^ k - m ≤
      ∑ i : Fin m, (Nat.clog 2 #(subfunctions P.eval (isaBlock k m i)) - 1) := by
    calc m * 2 ^ k - m
      _ = m * 2 ^ k - m * 1 := by rw [mul_one]
      _ = m * (2 ^ k - 1) := (Nat.mul_sub_left_distrib m (2 ^ k) 1).symm
      _ = ∑ _i : Fin m, (2 ^ k - 1) := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin m, (Nat.clog 2 #(subfunctions P.eval (isaBlock k m i)) - 1) :=
        Finset.sum_le_sum fun i _ ↦ hsub i
  exact le_trans hlb hsum

end Applications

end PaperLib.Computability
