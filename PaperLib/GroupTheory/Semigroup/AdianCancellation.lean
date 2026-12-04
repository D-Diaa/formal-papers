/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.Presentation

/-!
# Adian's Cancellation Theorems for Cycle-Free Semigroup Presentations

This module proves Adian's (1966, Theorem II.2.1) left, right, and two-sided cancellation
theorems for positive semigroup presentations whose left or right presentation multigraph is
cycle-free. All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.PresentedSemigroup.mul_left_cancel_of_isLeftCycleFree`,
  `PaperLib.PresentedSemigroup.isLeftCancelMul_of_isLeftCycleFree`: left cycle-freeness implies
  left cancellation (`IsLeftCancelMul`).
* `PaperLib.PresentedSemigroup.mul_right_cancel_of_isRightCycleFree`,
  `PaperLib.PresentedSemigroup.isRightCancelMul_of_isRightCycleFree`: right cycle-freeness implies
  right cancellation (`IsRightCancelMul`) via reversal `opMulEquivReverse`.
* `PaperLib.PresentedSemigroup.isCancelMul_of_isCycleFree`: two-sided cycle-freeness implies
  two-sided cancellation (`IsCancelMul`).

## References

* S. I. Adian, *Defining relations and algorithmic problems for groups and semigroups* (1966),
  Proc. Steklov Inst. Math. **85**, Theorem II.2.1.

## Tags

semigroup presentation, Adian cancellation theorem, cycle-free presentation, left cancellation,
right cancellation
-/

public section

universe u

open PresentedSemigroup (mk_eq_mk_iff opMulEquivReverse inductionOn)

namespace PaperLib.PresentedSemigroup

section Cancellation

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}

/-! ### 1. Positive `R`-Derivations and Elementary First-Letter Analysis -/

/-- Symmetric closure of `R` on `FreeSemigroup X`. -/
private def SymRel (R : Set (FreeSemigroup X × FreeSemigroup X)) (p q : FreeSemigroup X) : Prop :=
  (p, q) ∈ R ∨ (q, p) ∈ R

private lemma symRel_symm {p q : FreeSemigroup X} (h : SymRel R p q) : SymRel R q p :=
  h.elim Or.inr Or.inl

/-- One elementary positive `R`-step on `FreeSemigroup X`. -/
private inductive PosStep (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    FreeSemigroup X → FreeSemigroup X → Prop
  | exact {p q} : SymRel R p q → PosStep R p q
  | left {p q v} : SymRel R p q → PosStep R (p * v) (q * v)
  | right {u p q} : SymRel R p q → PosStep R (u * p) (u * q)
  | mid {u p q v} : SymRel R p q → PosStep R (u * p * v) (u * q * v)

private lemma posStep_symm {w₁ w₂ : FreeSemigroup X} (h : PosStep R w₁ w₂) : PosStep R w₂ w₁ := by
  cases h with
  | exact h => exact .exact (symRel_symm h)
  | left h => exact .left (symRel_symm h)
  | right h => exact .right (symRel_symm h)
  | mid h => exact .mid (symRel_symm h)

private lemma posStep_mul_left (u : FreeSemigroup X) {w₁ w₂ : FreeSemigroup X}
    (h : PosStep R w₁ w₂) : PosStep R (u * w₁) (u * w₂) := by
  cases h with
  | exact h => exact .right h
  | left h => rw [← mul_assoc, ← mul_assoc]; exact .mid h
  | right h => rw [← mul_assoc, ← mul_assoc]; exact .right h
  | mid h => rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]; exact .mid h

private lemma posStep_mul_right {w₁ w₂ : FreeSemigroup X} (v : FreeSemigroup X)
    (h : PosStep R w₁ w₂) : PosStep R (w₁ * v) (w₂ * v) := by
  cases h with
  | exact h => exact .left h
  | left h => rw [mul_assoc, mul_assoc]; exact .left h
  | right h => exact .mid h
  | mid h =>
    rename_i u p q w
    rw [mul_assoc (u * p), mul_assoc (u * q)]; exact .mid h

private lemma posStep_sound {w₁ w₂ : FreeSemigroup X} (h : PosStep R w₁ w₂) :
    SemigroupPresentation.con R w₁ w₂ := by
  have hsym : ∀ {p q}, SymRel R p q → SemigroupPresentation.con R p q := fun hs ↦
    hs.elim SemigroupPresentation.con_of_mem fun h' ↦
      (SemigroupPresentation.con R).symm (SemigroupPresentation.con_of_mem h')
  cases h with
  | exact h => exact hsym h
  | left h =>
    exact (SemigroupPresentation.con R).mul (hsym h) ((SemigroupPresentation.con R).refl _)
  | right h =>
    exact (SemigroupPresentation.con R).mul ((SemigroupPresentation.con R).refl _) (hsym h)
  | mid h =>
    exact (SemigroupPresentation.con R).mul
      ((SemigroupPresentation.con R).mul ((SemigroupPresentation.con R).refl _) (hsym h))
      ((SemigroupPresentation.con R).refl _)

/-- A positive `R`-derivation of exact length `n` between two words in `FreeSemigroup X`. -/
private inductive PosDeriv (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    ℕ → FreeSemigroup X → FreeSemigroup X → Prop
  | refl (w : FreeSemigroup X) : PosDeriv R 0 w w
  | step {n w₁ w₂ w₃} : PosStep R w₁ w₂ → PosDeriv R n w₂ w₃ → PosDeriv R (n + 1) w₁ w₃

private lemma posDeriv_trans {m n : ℕ} {w₁ w₂ w₃ : FreeSemigroup X}
    (h₁ : PosDeriv R m w₁ w₂) (h₂ : PosDeriv R n w₂ w₃) : PosDeriv R (m + n) w₁ w₃ := by
  induction h₁ with
  | refl => simpa only [Nat.zero_add] using h₂
  | step hs _ ih => rw [Nat.succ_add]; exact .step hs (ih h₂)

private lemma posDeriv_symm {n : ℕ} {w₁ w₂ : FreeSemigroup X}
    (h : PosDeriv R n w₁ w₂) : PosDeriv R n w₂ w₁ := by
  induction h with
  | refl w => exact .refl w
  | step hs _ ih => exact posDeriv_trans ih (.step (posStep_symm hs) (.refl _))

private lemma posDeriv_mul_left (u : FreeSemigroup X) {n : ℕ} {w₁ w₂ : FreeSemigroup X}
    (h : PosDeriv R n w₁ w₂) : PosDeriv R n (u * w₁) (u * w₂) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (posStep_mul_left u hs) ih

private lemma posDeriv_mul_right {n : ℕ} {w₁ w₂ : FreeSemigroup X} (v : FreeSemigroup X)
    (h : PosDeriv R n w₁ w₂) : PosDeriv R n (w₁ * v) (w₂ * v) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (posStep_mul_right v hs) ih

private lemma con_iff_exists_posDeriv {w₁ w₂ : FreeSemigroup X} :
    SemigroupPresentation.con R w₁ w₂ ↔ ∃ n, PosDeriv R n w₁ w₂ := by
  constructor
  · intro h
    rw [SemigroupPresentation.con_def] at h
    induction h with
    | of u v huv => exact ⟨1, .step (.exact (Or.inl huv)) (.refl v)⟩
    | refl w => exact ⟨0, .refl w⟩
    | symm _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n, posDeriv_symm hn⟩
    | trans _ _ ih₁ ih₂ =>
      obtain ⟨m, hm⟩ := ih₁; obtain ⟨n, hn⟩ := ih₂; exact ⟨m + n, posDeriv_trans hm hn⟩
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨m, hm⟩ := ih₁; obtain ⟨n, hn⟩ := ih₂
      exact ⟨m + n, posDeriv_trans (posDeriv_mul_right _ hm) (posDeriv_mul_left _ hn)⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | refl w => exact (SemigroupPresentation.con R).refl w
    | step hs _ ih => exact (SemigroupPresentation.con R).trans (posStep_sound hs) ih

/-- Representation of a positive `R`-derivation as a sequence of `n + 1` words `w 0, ..., w n`
with consecutive `PosStep R` transitions. -/
private lemma posDeriv_iff_seq {n : ℕ} {u v : FreeSemigroup X} :
    PosDeriv R n u v ↔
      ∃ f : Fin (n + 1) → FreeSemigroup X,
        f 0 = u ∧ f (Fin.last n) = v ∧ ∀ i : Fin n, PosStep R (f i.castSucc) (f i.succ) := by
  constructor
  · intro h
    induction h with
    | refl w =>
      refine ⟨fun _ ↦ w, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @step m w₁ w₂ w₃ hs _ ih =>
      obtain ⟨f, hf0, hflast, hstep⟩ := ih
      refine ⟨Fin.cons w₁ f, rfl, by simpa only [Fin.cons_last] using hflast, fun i ↦ ?_⟩
      refine Fin.cases ?_ ?_ i
      · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hf0]; exact hs
      · intro j
        simpa only [Fin.castSucc_succ, Fin.cons_succ] using hstep j
  · rintro ⟨f, hf0, hflast, hstep⟩
    induction n generalizing u with
    | zero =>
      have : u = v := hf0.symm.trans hflast
      subst this; exact .refl u
    | succ m ih =>
      have h0 : PosStep R u (f 1) := by
        have := hstep 0
        simpa only [Fin.castSucc_zero, hf0, Fin.succ_zero_eq_one] using this
      refine .step h0 (ih (f := fun j ↦ f j.succ) rfl ?_ fun j ↦ ?_)
      · simpa only [Fin.succ_last] using hflast
      · simpa only [Fin.castSucc_succ] using hstep j.succ

private lemma posDeriv_slice {n : ℕ} (f : Fin (n + 1) → FreeSemigroup X)
    (hstep : ∀ i : Fin n, PosStep R (f i.castSucc) (f i.succ))
    (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    PosDeriv R (b - a) (f ⟨a, by omega⟩) (f ⟨b, by omega⟩) := by
  rw [posDeriv_iff_seq]
  refine ⟨fun j ↦ f ⟨a + j.1, by omega⟩, ?_, ?_, fun j ↦ ?_⟩
  · congr 1
  · dsimp; congr 1; apply Fin.ext; dsimp; omega
  · convert hstep ⟨a + j.1, by omega⟩ using 2
    · apply Fin.ext; simp only [Fin.val_castSucc]
    · apply Fin.ext; simp only [Fin.val_succ]; omega

private lemma freeSemigroup_of_mul_cancel {x : X} {a b : FreeSemigroup X}
    (heq : FreeSemigroup.of x * a = FreeSemigroup.of x * b) : a = b := by
  have hl := congrArg FreeSemigroup.toList heq
  simp only [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
    List.cons.injEq] at hl
  exact FreeSemigroup.toList_injective hl.2

private lemma freeSemigroup_length_pos (w : FreeSemigroup X) : 0 < w.length := by
  cases w; exact Nat.succ_pos _

private lemma posStep_from_of_ne_firstLetter (hnl : SemigroupPresentation.IsLeftNoLoops R)
    {z : X} {w : FreeSemigroup X} (hs : PosStep R (FreeSemigroup.of z) w)
    (hfl : (FreeSemigroup.of z).firstLetter = w.firstLetter) : False := by
  have hno_eq : ∀ a b : FreeSemigroup X, FreeSemigroup.of z ≠ a * b := fun a b heq ↦ by
    have hlen := congrArg FreeSemigroup.length heq
    simp only [FreeSemigroup.length_of, FreeSemigroup.length_mul] at hlen
    have := freeSemigroup_length_pos a
    have := freeSemigroup_length_pos b
    omega
  have hgen : ∀ w₁ w₂, PosStep R w₁ w₂ → w₁ = FreeSemigroup.of z →
      w₁.firstLetter = w₂.firstLetter → False := by
    intro w₁ w₂ hst hw₁ hfl'
    cases hst with
    | exact hsym =>
      rcases hsym with h | h
      · exact hnl _ h hfl'
      · exact (hnl _ h).symm hfl'
    | left _ => exact hno_eq _ _ hw₁.symm
    | right _ => exact hno_eq _ _ hw₁.symm
    | mid _ => exact hno_eq _ _ hw₁.symm
  exact hgen _ _ hs rfl hfl

/-- Uniqueness of the relation witnessing an edge in `leftSimpleGraph R` under `IsLeftCycleFree`. -/
private lemma symRel_unique_of_firstLetter (hR : SemigroupPresentation.IsLeftCycleFree R)
    {p₁ q₁ p₂ q₂ : FreeSemigroup X}
    (h₁ : SymRel R p₁ q₁) (h₂ : SymRel R p₂ q₂)
    (hp : p₁.firstLetter = p₂.firstLetter) (hq : q₁.firstLetter = q₂.firstLetter) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hnl := hR.1
  have hnm := hR.2.1
  have hne : p₁.firstLetter ≠ q₁.firstLetter :=
    h₁.elim (fun h ↦ hnl _ h) (fun h ↦ (hnl _ h).symm)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · have heq := hnm (p₁, q₁) h₁ (p₂, q₂) h₂ (by rw [hp, hq])
    exact Prod.mk.inj heq
  · have heq := hnm (p₁, q₁) h₁ (q₂, p₂) h₂ (by rw [hp, hq, Sym2.eq_swap])
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact False.elim (hne hp)
  · have heq := hnm (q₁, p₁) h₁ (p₂, q₂) h₂ (by rw [hp, hq, Sym2.eq_swap])
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact False.elim (hne hp)
  · have heq := hnm (q₁, p₁) h₁ (q₂, p₂) h₂ (by rw [hp, hq])
    rcases Prod.mk.inj heq with ⟨hq', hp'⟩
    exact ⟨hp', hq'⟩

/-- Every `PosStep R` either preserves the first letter (an interior step strictly after the first
letter) or is a head step `p * α → q * α` (or `p → q`) for a unique `SymRel R p q` whose first
letters are adjacent in `leftSimpleGraph R`. -/
private lemma posStep_firstLetter_cases (hR : SemigroupPresentation.IsLeftCycleFree R)
    {w₁ w₂ : FreeSemigroup X} (h : PosStep R w₁ w₂) :
    (w₁.firstLetter = w₂.firstLetter ∧
      ∀ (x : X) (u₁ u₂ : FreeSemigroup X),
        w₁ = FreeSemigroup.of x * u₁ → w₂ = FreeSemigroup.of x * u₂ → PosStep R u₁ u₂) ∨
    (∃ p q : FreeSemigroup X, SymRel R p q ∧
      (SemigroupPresentation.leftSimpleGraph R).Adj w₁.firstLetter w₂.firstLetter ∧
      w₁.firstLetter = p.firstLetter ∧ w₂.firstLetter = q.firstLetter ∧
      ((w₁ = p ∧ w₂ = q) ∨ ∃ α : FreeSemigroup X, w₁ = p * α ∧ w₂ = q * α)) := by
  have head_case : ∀ {p q : FreeSemigroup X}, SymRel R p q →
      (SemigroupPresentation.leftSimpleGraph R).Adj p.firstLetter q.firstLetter := fun {p q} hs ↦ by
    rw [SemigroupPresentation.leftSimpleGraph_adj]
    rcases hs with h | h
    · exact ⟨hR.1 _ h, (p, q), h, rfl⟩
    · exact ⟨(hR.1 _ h).symm, (q, p), h, Sym2.eq_swap⟩
  cases h with
  | exact hs =>
    exact Or.inr ⟨w₁, w₂, hs, head_case hs, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | left hs =>
    rename_i p q v
    refine Or.inr ⟨p, q, hs, ?_, rfl, rfl, Or.inr ⟨v, rfl, rfl⟩⟩
    simpa only [FreeSemigroup.firstLetter_mul] using head_case hs
  | right hs =>
    rename_i u p q
    left
    refine ⟨rfl, fun x u₁ u₂ h₁ h₂ ↦ ?_⟩
    cases u with
    | mk hd tl =>
      have hx : hd = x := congrArg FreeSemigroup.firstLetter h₁
      subst hx
      cases tl with
      | nil =>
        have h1' : p = u₁ := freeSemigroup_of_mul_cancel h₁
        have h2' : q = u₂ := freeSemigroup_of_mul_cancel h₂
        subst h1' h2'; exact .exact hs
      | cons a as =>
        have hsplit : FreeSemigroup.mk hd (a :: as) = FreeSemigroup.of hd * FreeSemigroup.mk a as :=
          rfl
        rw [hsplit, mul_assoc] at h₁ h₂
        have h1' : FreeSemigroup.mk a as * p = u₁ := freeSemigroup_of_mul_cancel h₁
        have h2' : FreeSemigroup.mk a as * q = u₂ := freeSemigroup_of_mul_cancel h₂
        subst h1' h2'; exact .right hs
  | mid hs =>
    rename_i u p q v
    left
    refine ⟨rfl, fun x u₁ u₂ h₁ h₂ ↦ ?_⟩
    cases u with
    | mk hd tl =>
      have hx : hd = x := congrArg FreeSemigroup.firstLetter h₁
      subst hx
      cases tl with
      | nil =>
        rw [mul_assoc] at h₁ h₂
        have h1' : p * v = u₁ := freeSemigroup_of_mul_cancel h₁
        have h2' : q * v = u₂ := freeSemigroup_of_mul_cancel h₂
        subst h1' h2'; exact .left hs
      | cons a as =>
        have hsplit : FreeSemigroup.mk hd (a :: as) = FreeSemigroup.of hd * FreeSemigroup.mk a as :=
          rfl
        rw [hsplit, mul_assoc, mul_assoc] at h₁ h₂
        have h1' : FreeSemigroup.mk a as * (p * v) = u₁ := freeSemigroup_of_mul_cancel h₁
        have h2' : FreeSemigroup.mk a as * (q * v) = u₂ := freeSemigroup_of_mul_cancel h₂
        rw [← mul_assoc] at h1' h2'
        subst h1' h2'; exact .mid hs

/-! ### 2. Acyclic Closed-Walk Backtracking and Shortening -/

/-- Build a walk along the suffix `m - d, ..., m` of an adjacent vertex sequence `v`. -/
private lemma walk_suffix_of_seq {G : SimpleGraph X} {m : ℕ} (v : Fin (m + 1) → X)
    (hadj : ∀ i : Fin m, G.Adj (v i.castSucc) (v i.succ)) :
    ∀ (d : ℕ) (hd : d ≤ m),
      ∃ p : G.Walk (v ⟨m - d, by omega⟩) (v (Fin.last m)),
        p.length = d ∧ p.support = List.ofFn (fun j : Fin (d + 1) ↦ v ⟨m - d + j.1, by omega⟩) := by
  intro d
  induction d with
  | zero =>
    intro _
    have hfin : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
    refine ⟨SimpleGraph.Walk.nil.copy (congrArg v hfin.symm) rfl, by simp, ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil]
    apply List.ext_getElem <;> simp [Fin.last]
  | succ d' ihd =>
    intro hd'
    obtain ⟨p, hlen, hp⟩ := ihd (by omega)
    have hadjk : G.Adj (v ⟨m - (d' + 1), by omega⟩) (v ⟨m - d', by omega⟩) := by
      convert hadj ⟨m - (d' + 1), by omega⟩ using 2
      · apply Fin.ext; simp only [Fin.val_castSucc]
      · apply Fin.ext; simp only [Fin.val_succ]; omega
    refine ⟨.cons hadjk p, by simp [hlen], ?_⟩
    rw [SimpleGraph.Walk.support_cons, hp]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        congr 1; ext; dsimp; omega

/-- In an acyclic simple graph `G`, any non-trivial closed sequence of vertices `v 0, ..., v m`
with `v 0 = v m` and consecutive vertices adjacent contains an immediate backtrack
`v i = v (i + 2)` (i.e., `∃ i, i + 2 ≤ m ∧ v i = v (i + 2)`). -/
private lemma acyclic_closed_seq_has_backtrack {G : SimpleGraph X} (hG : G.IsAcyclic) :
    ∀ {m : ℕ} (v : Fin (m + 1) → X), 0 < m → v 0 = v (Fin.last m) →
      (∀ i : Fin m, G.Adj (v i.castSucc) (v i.succ)) →
      ∃ i : Fin (m - 1), v ⟨i.1, by omega⟩ = v ⟨i.1 + 2, by omega⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hm hclosed hadj
    by_contra hnoback
    push Not at hnoback
    by_cases hnodup : ∀ a b : Fin (m + 1), a.1 < b.1 → ¬(a.1 = 0 ∧ b.1 = m) → v a ≠ v b
    · -- Step 1: Rule out `m = 1` (by looplessness) and `m = 2` (immediate backtrack).
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        subst hm1
        exact (hadj 0).ne hclosed
      have hm3 : 3 ≤ m := by
        by_contra hlt
        have hm2' : m = 2 := by omega
        subst hm2'
        exact hnoback ⟨0, by omega⟩ hclosed
      -- Step 2: Assemble a closed walk `v 0 → v 1 → ... → v m = v 0` and verify `IsCycle`.
      obtain ⟨q, hqlen, hqsup⟩ := walk_suffix_of_seq v hadj (m - 1) (by omega)
      have h1eq : m - (m - 1) = 1 := by omega
      have hadj0 : G.Adj (v 0) (v ⟨m - (m - 1), by omega⟩) := by
        convert hadj ⟨0, by omega⟩ using 2
        · exact Fin.ext rfl
        · exact Fin.ext (by simp only [Fin.val_succ]; omega)
      let q' : G.Walk (v ⟨m - (m - 1), by omega⟩) (v 0) := q.copy rfl hclosed.symm
      let p' : G.Walk (v 0) (v 0) := .cons hadj0 q'
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, hqsup, List.nodup_iff_injective_getElem]
        intro i j hij
        have hi : i.1 < m := by
          have hi' := i.2; simp only [List.length_ofFn] at hi'; omega
        have hj : j.1 < m := by
          have hj' := j.2; simp only [List.length_ofFn] at hj'; omega
        simp only [List.getElem_ofFn] at hij
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact hnodup ⟨m - (m - 1) + i.1, by omega⟩ ⟨m - (m - 1) + j.1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) hij
        · exact hnodup ⟨m - (m - 1) + j.1, by omega⟩ ⟨m - (m - 1) + i.1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) hij.symm
      have hcyc : p'.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
        refine ⟨?_, ?_⟩
        · dsimp only [p']
          rw [SimpleGraph.Walk.tail_cons]
          exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr
            ((SimpleGraph.Walk.isPath_copy q rfl hclosed.symm).mpr hq_path)
        · simp only [p', SimpleGraph.Walk.length_cons, q', SimpleGraph.Walk.length_copy, hqlen]
          omega
      exact hG p' hcyc
    · -- Step 3: On any non-endpoint repeat `v a = v b`, shorten to the closed subwalk `a..b`.
      push Not at hnodup
      obtain ⟨a, b, hab, hnotends, hvab⟩ := hnodup
      have hlen_lt : b.1 - a.1 < m := by omega
      have hlen_pos : 0 < b.1 - a.1 := by omega
      let w : Fin (b.1 - a.1 + 1) → X := fun j ↦ v ⟨a.1 + j.1, by omega⟩
      have hwclosed : w 0 = w (Fin.last (b.1 - a.1)) := by
        dsimp [w, Fin.last]
        convert hvab using 2
        ext; dsimp; omega
      have hwadj : ∀ j : Fin (b.1 - a.1), G.Adj (w j.castSucc) (w j.succ) := fun j ↦ by
        dsimp [w]
        convert hadj ⟨a.1 + j.1, by omega⟩ using 2
        · apply Fin.ext; simp only [Fin.val_castSucc]
        · apply Fin.ext; simp only [Fin.val_succ]; omega
      obtain ⟨k, hk⟩ := ih (b.1 - a.1) hlen_lt w hlen_pos hwclosed hwadj
      exact hnoback ⟨a.1 + k.1, by omega⟩ (by convert hk using 2)

/-- No index in the strictly increasing filtered list `heads` lies outside all listed positions. -/
private lemma isHead_false_of_pairwise_lt {n : ℕ} (isHead : Fin n → Bool)
    (heads : List (Fin n)) (hmem : ∀ j : Fin n, isHead j = true → j ∈ heads)
    {j : Fin n} (houtside : ∀ r (hr : r < heads.length), heads[r] ≠ j) :
    isHead j = false := by
  by_contra hne
  have htrue : isHead j = true := by cases h : isHead j <;> simp_all
  obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem (hmem j htrue)
  exact houtside r hr hreq

/-- Between any two derivation indices with no intervening head step, `firstLetter` is constant. -/
private lemma firstLetter_const_of_no_head {n : ℕ} (f : Fin (n + 1) → FreeSemigroup X)
    (isHead : Fin n → Bool)
    (hchar : ∀ j : Fin n, isHead j = false → (f j.castSucc).firstLetter = (f j.succ).firstLetter)
    {a b : Fin (n + 1)} (hab : a.1 ≤ b.1)
    (hno : ∀ j : Fin n, a.1 ≤ j.1 → j.1 < b.1 → isHead j = false) :
    (f a).firstLetter = (f b).firstLetter := by
  induction hdiff : b.1 - a.1 generalizing a with
  | zero => rw [show a = b from Fin.ext (by omega)]
  | succ d ihd =>
    have ha1 : a.1 < n := by omega
    have hstep_eq : (f a).firstLetter = (f ⟨a.1 + 1, by omega⟩).firstLetter :=
      hchar ⟨a.1, ha1⟩ (hno ⟨a.1, ha1⟩ le_rfl (by dsimp; omega))
    exact hstep_eq.trans (ihd (a := ⟨a.1 + 1, by omega⟩) (by dsimp; omega)
      (fun j hj1 hj2 ↦ hno j (by dsimp at hj1; omega) hj2) (by dsimp; omega))

/-- Core shortening lemma: under `IsLeftCycleFree R`, any length-`n` positive derivation with
equal endpoint first letters and at least one head step can be strictly shortened to length
`< n`. -/
private lemma posDeriv_shorten_of_head (hR : SemigroupPresentation.IsLeftCycleFree R)
    {n : ℕ}
    (cancel_word : ∀ (w a b : FreeSemigroup X) (m : ℕ), m < n →
      PosDeriv R m (w * a) (w * b) → ∃ r ≤ m, PosDeriv R r a b)
    (no_word_mul : ∀ (w a : FreeSemigroup X) (m : ℕ), m < n → ¬ PosDeriv R m w (w * a))
    {w₁ w₂ : FreeSemigroup X} (hfl : w₁.firstLetter = w₂.firstLetter)
    (f : Fin (n + 1) → FreeSemigroup X) (hf0 : f 0 = w₁) (hflast : f (Fin.last n) = w₂)
    (hstep : ∀ i : Fin n, PosStep R (f i.castSucc) (f i.succ))
    (i₀ : Fin n) (hi₀ : (f i₀.castSucc).firstLetter ≠ (f i₀.succ).firstLetter) :
    ∃ k < n, PosDeriv R k w₁ w₂ := by
  classical
  -- Step 1: Collect the strictly increasing sequence of head-step indices.
  let isHead (i : Fin n) : Bool :=
    decide ((f i.castSucc).firstLetter ≠ (f i.succ).firstLetter)
  let heads : List (Fin n) := (List.finRange n).filter isHead
  have hheads_ne : heads ≠ [] := by
    intro hemp
    have hmem : i₀ ∈ heads := List.mem_filter.mpr
      ⟨List.mem_finRange i₀, by simpa [isHead] using hi₀⟩
    rw [hemp] at hmem; exact List.not_mem_nil hmem
  have hheads_pos : 0 < heads.length := List.length_pos_of_ne_nil hheads_ne
  have hheads_sorted : heads.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter isHead
  have hheads_mem : ∀ k : Fin heads.length,
      (f (heads[k].castSucc)).firstLetter ≠ (f (heads[k].succ)).firstLetter := fun k ↦ by
    have hk : heads[k] ∈ heads := List.getElem_mem k.2
    simpa [isHead] using (List.mem_filter.mp hk).2
  have hno_head : ∀ j : Fin n, isHead j = true → j ∈ heads := fun j hj ↦
    List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩
  have hchar : ∀ j : Fin n, isHead j = false →
      (f j.castSucc).firstLetter = (f j.succ).firstLetter := fun j hj ↦ by
    simpa [isHead] using hj
  -- Step 2: Form the closed walk of head-step first letters in `leftSimpleGraph R`.
  let vseq : Fin (heads.length + 1) → X := fun k ↦
    if hk : k.1 < heads.length then (f (heads[k.1]'hk).castSucc).firstLetter
    else (f (Fin.last n)).firstLetter
  have hvseq_lt : ∀ (k : Fin (heads.length + 1)) (hk : k.1 < heads.length),
      vseq k = (f (heads[k.1]'hk).castSucc).firstLetter := fun k hk ↦ by
    dsimp [vseq]; exact dite_eq_left hk
  have hvseq_last : vseq (Fin.last heads.length) = (f (Fin.last n)).firstLetter := by
    dsimp [vseq]; exact dite_eq_right (Nat.lt_irrefl _)
  have hvseq_closed : vseq 0 = vseq (Fin.last heads.length) := by
    rw [hvseq_lt 0 hheads_pos, hvseq_last]
    have h1 : (f 0).firstLetter = (f (heads[0]'hheads_pos).castSucc).firstLetter := by
      refine firstLetter_const_of_no_head f isHead hchar (Nat.zero_le _) fun j _ hj ↦ ?_
      refine isHead_false_of_pairwise_lt isHead heads hno_head fun r hr hreq ↦ ?_
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · rw [hreq] at hj; exact Nat.lt_irrefl _ hj
      · have hlt := List.pairwise_iff_getElem.mp hheads_sorted 0 r hheads_pos hr hrpos
        rw [hreq] at hlt; exact Nat.lt_asymm hj hlt
    change (f (heads[0]'hheads_pos).castSucc).firstLetter = _
    rw [← h1, hf0, hflast, hfl]
  have hvseq_succ : ∀ k : Fin heads.length,
      vseq k.succ = (f (heads[k.1]'k.2).succ).firstLetter := fun k ↦ by
    by_cases hk1 : k.1 + 1 < heads.length
    · rw [show vseq k.succ = (f (heads[k.1 + 1]'hk1).castSucc).firstLetter from hvseq_lt k.succ hk1]
      have hlt := List.pairwise_iff_getElem.mp hheads_sorted k.1 (k.1 + 1) k.2 hk1
        (Nat.lt_succ_self _)
      symm
      refine firstLetter_const_of_no_head f isHead hchar (by dsimp; omega) fun j hj1 hj2 ↦ ?_
      refine isHead_false_of_pairwise_lt isHead heads hno_head fun r hr hreq ↦ ?_
      have h1 : k.1 < r := by
        by_contra hle
        rcases Nat.eq_or_lt_of_le (show r ≤ k.1 by omega) with rfl | hlt'
        · rw [hreq] at hj1; dsimp at hj1; omega
        · have := List.pairwise_iff_getElem.mp hheads_sorted r k.1 hr k.2 hlt'
          rw [hreq] at this; dsimp at hj1; omega
      have h2 : r < k.1 + 1 := by
        by_contra hle
        rcases Nat.eq_or_lt_of_le (show k.1 + 1 ≤ r by omega) with hEq | hlt'
        · subst hEq; rw [hreq] at hj2; dsimp at hj2; omega
        · have := List.pairwise_iff_getElem.mp hheads_sorted (k.1 + 1) r hk1 hr hlt'
          rw [hreq] at this; dsimp at hj2; omega
      omega
    · have hklast : k.succ = Fin.last heads.length := Fin.ext (by dsimp; omega)
      rw [hklast, hvseq_last]
      symm
      refine firstLetter_const_of_no_head f isHead hchar (by dsimp; omega) fun j hj1 _ ↦ ?_
      refine isHead_false_of_pairwise_lt isHead heads hno_head fun r hr hreq ↦ ?_
      rcases Nat.eq_or_lt_of_le (show r ≤ k.1 by omega) with rfl | hlt'
      · rw [hreq] at hj1; dsimp at hj1; omega
      · have := List.pairwise_iff_getElem.mp hheads_sorted r k.1 hr k.2 hlt'
        rw [hreq] at this; dsimp at hj1; omega
  have hvseq_adj : ∀ k : Fin heads.length,
      (SemigroupPresentation.leftSimpleGraph R).Adj (vseq k.castSucc) (vseq k.succ) := fun k ↦ by
    rw [hvseq_succ k, hvseq_lt k.castSucc k.2]
    rcases posStep_firstLetter_cases hR (hstep (heads[k.1]'k.2)) with
      ⟨heq, _⟩ | ⟨_, _, _, hadj, _, _, _⟩
    · exact False.elim (hheads_mem k heq)
    · exact hadj
  -- Step 3: Extract two consecutive inverse head steps `i₁ < i₂` from graph acyclicity.
  obtain ⟨k, hkback⟩ :=
    acyclic_closed_seq_has_backtrack hR.2.2 vseq hheads_pos hvseq_closed hvseq_adj
  have hk1_lt : k.1 < heads.length := by omega
  have hk2_lt : k.1 + 1 < heads.length := by omega
  let i₁ : Fin n := heads[k.1]'hk1_lt
  let i₂ : Fin n := heads[k.1 + 1]'hk2_lt
  have hi12 : i₁.1 < i₂.1 :=
    List.pairwise_iff_getElem.mp hheads_sorted k.1 (k.1 + 1) hk1_lt hk2_lt (Nat.lt_succ_self _)
  rcases posStep_firstLetter_cases hR (hstep i₁) with
    ⟨heq, _⟩ | ⟨p₁, q₁, hsym₁, _, hp₁f, hq₁f, hcases₁⟩
  · exact False.elim (hheads_mem ⟨k.1, hk1_lt⟩ heq)
  rcases posStep_firstLetter_cases hR (hstep i₂) with
    ⟨heq, _⟩ | ⟨p₂, q₂, hsym₂, _, hp₂f, hq₂f, hcases₂⟩
  · exact False.elim (hheads_mem ⟨k.1 + 1, hk2_lt⟩ heq)
  have hq1_eq_p2 : q₁.firstLetter = p₂.firstLetter := by
    have hv1 : vseq ⟨k.1 + 1, by omega⟩ = (f i₁.succ).firstLetter := hvseq_succ ⟨k.1, hk1_lt⟩
    have hv2 : vseq ⟨k.1 + 1, by omega⟩ = (f i₂.castSucc).firstLetter :=
      hvseq_lt ⟨k.1 + 1, by omega⟩ hk2_lt
    rw [← hq₁f, ← hp₂f, ← hv1, hv2]
  have hp1_eq_q2 : p₁.firstLetter = q₂.firstLetter := by
    have hv0 : vseq ⟨k.1, by omega⟩ = (f i₁.castSucc).firstLetter := hvseq_lt ⟨k.1, by omega⟩ hk1_lt
    have hv2 : vseq ⟨k.1 + 2, by omega⟩ = (f i₂.succ).firstLetter :=
      hvseq_succ ⟨k.1 + 1, hk2_lt⟩
    rw [← hp₁f, ← hq₂f, ← hv0, ← hv2]; exact hkback
  obtain ⟨rfl, rfl⟩ :=
    symRel_unique_of_firstLetter hR hsym₁ (symRel_symm hsym₂) hp1_eq_q2 hq1_eq_p2
  -- Step 4: Bridge `f i₁.castSucc` to `f i₂.succ` by IH and splice with prefix and suffix.
  have hi2n : i₂.1 < n := i₂.2
  have hpre : PosDeriv R i₁.1 w₁ (f i₁.castSucc) := by
    have h := posDeriv_slice f hstep 0 i₁.1 (Nat.zero_le _) (by omega)
    simpa only [Nat.sub_zero, ← hf0] using
      (show PosDeriv R (i₁.1 - 0) (f 0) (f i₁.castSucc) from h)
  have hmid_len : i₂.1 - (i₁.1 + 1) < n := by omega
  have hmid : PosDeriv R (i₂.1 - (i₁.1 + 1)) (f i₁.succ) (f i₂.castSucc) :=
    posDeriv_slice f hstep (i₁.1 + 1) i₂.1 (by omega) (by omega)
  have hsuf : PosDeriv R (n - (i₂.1 + 1)) (f i₂.succ) w₂ := by
    have h := posDeriv_slice f hstep (i₂.1 + 1) n (by omega) le_rfl
    simpa only [← hflast] using
      (show PosDeriv R (n - (i₂.1 + 1)) (f i₂.succ) (f (Fin.last n)) from h)
  have hbridge : ∃ r ≤ i₂.1 - (i₁.1 + 1), PosDeriv R r (f i₁.castSucc) (f i₂.succ) := by
    rcases hcases₁ with ⟨hp1, hq1⟩ | ⟨α₁, hp1, hq1⟩ <;>
      rcases hcases₂ with ⟨hq2, hp2⟩ | ⟨α₂, hq2, hp2⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [hp1, hp2]; exact .refl p₁
    · rw [hq1, hq2] at hmid
      exact False.elim (no_word_mul q₁ α₂ _ hmid_len hmid)
    · rw [hq1, hq2] at hmid
      exact False.elim (no_word_mul q₁ α₁ _ hmid_len (posDeriv_symm hmid))
    · rw [hq1, hq2] at hmid
      obtain ⟨r, hr, hα⟩ := cancel_word q₁ α₁ α₂ _ hmid_len hmid
      refine ⟨r, hr, ?_⟩
      rw [hp1, hp2]; exact posDeriv_mul_left p₁ hα
  obtain ⟨r, hr, hbr⟩ := hbridge
  have hlt_n : i₁.1 + r + (n - (i₂.1 + 1)) < n := by
    have hi2n : i₂.1 < n := i₂.2
    omega
  exact ⟨i₁.1 + r + (n - (i₂.1 + 1)), hlt_n, posDeriv_trans (posDeriv_trans hpre hbr) hsuf⟩

/-! ### 3. Main Cancellation Theorems -/

/-- Simultaneous core induction for Adian's left cancellation theorem: in a left-cycle-free
presentation, any positive derivation of length `n` with equal starting and ending first letters
either has no head steps or can be strictly shortened to length `≤ n - 2`. From this we deduce
simultaneously:
1. `PosDeriv R n (of x * u) (of x * v) → ∃ k ≤ n, PosDeriv R k u v`, and
2. `¬ PosDeriv R n (of x) (of x * v)`. -/
private lemma left_cancel_and_no_right_id (hR : SemigroupPresentation.IsLeftCycleFree R) :
    ∀ n : ℕ,
      (∀ (x : X) (u v : FreeSemigroup X),
        PosDeriv R n (FreeSemigroup.of x * u) (FreeSemigroup.of x * v) →
        ∃ k ≤ n, PosDeriv R k u v) ∧
      (∀ (x : X) (v : FreeSemigroup X),
        ¬ PosDeriv R n (FreeSemigroup.of x) (FreeSemigroup.of x * v)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    -- Step 1: Lift the `< n` induction hypotheses from single letters to arbitrary words `w`.
    have cancel_word : ∀ (w a b : FreeSemigroup X) (m : ℕ), m < n →
        PosDeriv R m (w * a) (w * b) → ∃ r ≤ m, PosDeriv R r a b := by
      intro w
      induction w using FreeSemigroup.recOnMul with
      | ih1 z => intro a b m hm h; exact (ih m hm).1 z a b h
      | ih2 z w' _ ihw' =>
        intro a b m hm h
        rw [mul_assoc, mul_assoc] at h
        obtain ⟨r₁, hr₁, h₁⟩ := (ih m hm).1 z (w' * a) (w' * b) h
        obtain ⟨r₂, hr₂, h₂⟩ := ihw' a b r₁ (by omega) h₁
        exact ⟨r₂, le_trans hr₂ hr₁, h₂⟩
    have no_word_mul : ∀ (w a : FreeSemigroup X) (m : ℕ), m < n → ¬ PosDeriv R m w (w * a) := by
      intro w
      induction w using FreeSemigroup.recOnMul with
      | ih1 z => intro a m hm h; exact (ih m hm).2 z a h
      | ih2 z w' _ ihw' =>
        intro a m hm h
        rw [mul_assoc] at h
        obtain ⟨r, hr, h'⟩ := (ih m hm).1 z w' (w' * a) h
        exact ihw' a r (by omega) h'
    constructor
    · -- Step 2: Prove cancellation of leading `FreeSemigroup.of x` in length-`n` derivations.
      intro x u v hderiv
      obtain ⟨f, hf0, hflast, hstep⟩ := posDeriv_iff_seq.mp hderiv
      by_cases hall : ∀ i : Fin n, (f i.castSucc).firstLetter = (f i.succ).firstLetter
      · have hfirst : ∀ i : Fin (n + 1), (f i).firstLetter = x := by
          intro i
          induction i using Fin.induction with
          | zero => rw [hf0, FreeSemigroup.firstLetter_mul, FreeSemigroup.firstLetter_of]
          | succ j ihj => rw [← hall j, ihj]
        have hlen2 : ∀ i : Fin (n + 1), ∃ t : FreeSemigroup X, f i = FreeSemigroup.of x * t := by
          intro i
          induction i using Fin.induction with
          | zero => exact ⟨u, hf0⟩
          | succ j _ =>
            cases hj1 : f j.succ with
            | mk hd tl =>
              have hhd : hd = x := by have := hfirst j.succ; rw [hj1] at this; exact this
              subst hhd
              cases tl with
              | nil =>
                exfalso
                have hj1' : f j.succ = FreeSemigroup.of hd := hj1
                have hst_sym : PosStep R (FreeSemigroup.of hd) (f j.castSucc) := by
                  have h := posStep_symm (hstep j)
                  rwa [hj1'] at h
                exact posStep_from_of_ne_firstLetter hR.1 hst_sym
                  (by rw [← hj1']; exact (hall j).symm)
              | cons a as => exact ⟨FreeSemigroup.mk a as, rfl⟩
        choose g hg using hlen2
        have hg0 : g 0 = u := freeSemigroup_of_mul_cancel ((hg 0).symm.trans hf0)
        have hglast : g (Fin.last n) = v :=
          freeSemigroup_of_mul_cancel ((hg (Fin.last n)).symm.trans hflast)
        have hgstep : ∀ i : Fin n, PosStep R (g i.castSucc) (g i.succ) := fun i ↦ by
          rcases posStep_firstLetter_cases hR (hstep i) with ⟨_, hpeel⟩ | ⟨_, _, _, hadj, _, _, _⟩
          · exact hpeel x (g i.castSucc) (g i.succ) (hg i.castSucc) (hg i.succ)
          · exact False.elim (hadj.ne (hall i))
        exact ⟨n, le_rfl, posDeriv_iff_seq.mpr ⟨g, hg0, hglast, hgstep⟩⟩
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hfl : (FreeSemigroup.of x * u).firstLetter = (FreeSemigroup.of x * v).firstLetter :=
          rfl
        obtain ⟨k, hkn, hkderiv⟩ :=
          posDeriv_shorten_of_head hR cancel_word no_word_mul hfl f hf0 hflast hstep i₀ hi₀
        obtain ⟨r, hrk, hruv⟩ := (ih k hkn).1 x u v hkderiv
        exact ⟨r, by omega, hruv⟩
    · -- Step 3: Rule out `PosDeriv R n (of x) (of x * v)`.
      intro x v hderiv
      obtain ⟨f, hf0, hflast, hstep⟩ := posDeriv_iff_seq.mp hderiv
      by_cases hall : ∀ i : Fin n, (f i.castSucc).firstLetter = (f i.succ).firstLetter
      · cases n with
        | zero =>
          have heq : FreeSemigroup.of x = FreeSemigroup.of x * v := hf0.symm.trans hflast
          have hlen := congrArg FreeSemigroup.length heq
          simp only [FreeSemigroup.length_of, FreeSemigroup.length_mul] at hlen
          have := freeSemigroup_length_pos v; omega
        | succ m =>
          have h0 : PosStep R (FreeSemigroup.of x) (f 1) := by
            have := hstep 0; rwa [Fin.castSucc_zero, hf0, Fin.succ_zero_eq_one] at this
          exact posStep_from_of_ne_firstLetter hR.1 h0
            (by rw [← hf0]; simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one] using hall 0)
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hfl : (FreeSemigroup.of x).firstLetter = (FreeSemigroup.of x * v).firstLetter := rfl
        obtain ⟨k, hkn, hkderiv⟩ :=
          posDeriv_shorten_of_head hR cancel_word no_word_mul hfl f hf0 hflast hstep i₀ hi₀
        exact (ih k hkn).2 x v hkderiv

/-- **Adian's Left Cancellation Theorem (1966, Theorem II.2.1)**: if a positive semigroup
presentation `R` is left cycle-free, then `PresentedSemigroup R` is left cancellative. -/
theorem mul_left_cancel_of_isLeftCycleFree (hR : SemigroupPresentation.IsLeftCycleFree R)
    {a b c : PresentedSemigroup R} (h : a * b = a * c) : b = c := by
  induction a using inductionOn with | h wa =>
  induction b using inductionOn with | h wb =>
  induction c using inductionOn with | h wc =>
  rw [← map_mul, ← map_mul, mk_eq_mk_iff, con_iff_exists_posDeriv] at h
  rw [mk_eq_mk_iff, con_iff_exists_posDeriv]
  obtain ⟨n, hn⟩ := h
  induction wa using FreeSemigroup.recOnMul generalizing n with
  | ih1 x =>
    obtain ⟨k, _, hk⟩ := (left_cancel_and_no_right_id hR n).1 x wb wc hn
    exact ⟨k, hk⟩
  | ih2 x wa' _ ihwa =>
    rw [mul_assoc, mul_assoc] at hn
    obtain ⟨k, _, hk⟩ := (left_cancel_and_no_right_id hR n).1 x (wa' * wb) (wa' * wc) hn
    exact ihwa k hk

/-- If a positive semigroup presentation `R` is left cycle-free, then `PresentedSemigroup R`
satisfies `IsLeftCancelMul`. -/
theorem isLeftCancelMul_of_isLeftCycleFree (hR : SemigroupPresentation.IsLeftCycleFree R) :
    IsLeftCancelMul (PresentedSemigroup R) :=
  ⟨fun _ _ _ h ↦ mul_left_cancel_of_isLeftCycleFree hR h⟩

/-- **Adian's Right Cancellation Theorem (1966, Theorem II.2.1, dual)**: if a positive semigroup
presentation `R` is right cycle-free, then `PresentedSemigroup R` is right cancellative. -/
theorem mul_right_cancel_of_isRightCycleFree (hR : SemigroupPresentation.IsRightCycleFree R)
    {a b c : PresentedSemigroup R} (h : a * b = c * b) : a = c := by
  have hrev : SemigroupPresentation.IsLeftCycleFree (SemigroupPresentation.reverseRels R) :=
    (SemigroupPresentation.isRightCycleFree_iff_left_reverse R).mp hR
  have hop :
      opMulEquivReverse R (MulOpposite.op b) * opMulEquivReverse R (MulOpposite.op a) =
      opMulEquivReverse R (MulOpposite.op b) * opMulEquivReverse R (MulOpposite.op c) := by
    rw [← map_mul, ← map_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, h]
  have heq := mul_left_cancel_of_isLeftCycleFree hrev hop
  exact MulOpposite.op_injective ((opMulEquivReverse R).injective heq)

/-- If a positive semigroup presentation `R` is right cycle-free, then `PresentedSemigroup R`
satisfies `IsRightCancelMul`. -/
theorem isRightCancelMul_of_isRightCycleFree (hR : SemigroupPresentation.IsRightCycleFree R) :
    IsRightCancelMul (PresentedSemigroup R) :=
  ⟨fun _ _ _ h ↦ mul_right_cancel_of_isRightCycleFree hR h⟩

/-- If a positive semigroup presentation `R` is cycle-free, then `PresentedSemigroup R` is
two-sided cancellative (`IsCancelMul`). -/
theorem isCancelMul_of_isCycleFree (hR : SemigroupPresentation.IsCycleFree R) :
    IsCancelMul (PresentedSemigroup R) :=
  have := isLeftCancelMul_of_isLeftCycleFree hR.1
  have := isRightCancelMul_of_isRightCycleFree hR.2
  ⟨⟩

example :
    let R : Set (FreeSemigroup (Fin 3) × FreeSemigroup (Fin 3)) :=
      {(FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 1 * FreeSemigroup.of 2,
        FreeSemigroup.of 1)}
    IsCancelMul (PresentedSemigroup R) :=
  isCancelMul_of_isCycleFree SemigroupPresentation.isCycleFree_fin3_witness

end Cancellation

end PaperLib.PresentedSemigroup
