/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.KarpReduction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Closure of NP Under Fixed-Arity Monotone Combiners

This module establishes closure of `Computability.InNP` under fixed-arity monotone Boolean
combiners (`combineLang`) over arbitrary finite-alphabet list encodings (`encodeFinVec`),
together with self-delimiting bitstring framing (`frameBits`, `encodeBitsList`, `extractSlot`,
`dropSlot`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Complexity.combineLang`, `PaperLib.Complexity.encodeFinVec`: fixed-arity combined
  language and tagged finite-vector encoding.
- `PaperLib.Complexity.frameBits`, `PaperLib.Complexity.encodeBitsList`,
  `PaperLib.Complexity.extractSlot`, `PaperLib.Complexity.dropSlot`: self-delimiting bitstring
  framing and total slot extraction.

## Main results

- `PaperLib.Complexity.InNP.combineLang`: closure of `Computability.InNP` under fixed-arity
  monotone combiners.

## References

- R. O'Donnell, "Hardness amplification within NP", *Journal of Computer and System Sciences* 69
  (2004), 68--94, DOI `10.1016/j.jcss.2004.04.001`.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  DOI `10.1017/cbo9781139814782`.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Chapter 19, DOI `10.1017/CBO9780511804090`, ISBN 978-0-521-42426-4,
  Zbl 1193.68112.
-/

public section

namespace PaperLib.Complexity

open scoped BigOperators
open Computability

/-! ### 1. NP Closure Under Monotone Polynomial-Time Combiners -/

section NPClosure

/-- Fixed-arity combined language $C(L, \dots, L) \subseteq (\mathrm{Fin}\,k \to \alpha)$. -/
noncomputable def combineLang {α : Type*} {k : ℕ} (C : (Fin k → Bool) → Bool) (L : Set α) :
    Set (Fin k → α) :=
  {xs | C (fun i ↦ @decide (xs i ∈ L) (Classical.propDecidable _)) = true}

/-- Membership characterization for `combineLang`. -/
@[simp, grind =]
lemma mem_combineLang_iff {α : Type*} {k : ℕ} (C : (Fin k → Bool) → Bool) (L : Set α)
    [∀ x, Decidable (x ∈ L)] (xs : Fin k → α) :
    xs ∈ combineLang C L ↔ C (fun i ↦ decide (xs i ∈ L)) = true := by
  simp only [combineLang, Set.mem_ofPred_eq]
  have hfun : (fun i ↦ @decide (xs i ∈ L) (Classical.propDecidable _)) =
      fun i ↦ decide (xs i ∈ L) := by
    ext i; by_cases h : xs i ∈ L <;> simp [h]
  rw [hfun]

/-- Tagged finite-vector list encoding of `xs : Fin k → α` over an arbitrary alphabet `αΓ`. -/
def encodeFinVec {α αΓ : Type*} (ea : α → List αΓ) {k : ℕ} (xs : Fin k → α) :
    List (Fin k × αΓ) :=
  (List.finRange k).flatMap fun i ↦ (ea (xs i)).map (i, ·)

/-- Exact length of `encodeFinVec ea xs` equals the sum of component encoding lengths. -/
lemma length_encodeFinVec {α αΓ : Type*} (ea : α → List αΓ) {k : ℕ} (xs : Fin k → α) :
    (encodeFinVec ea xs).length = ∑ i : Fin k, (ea (xs i)).length := by
  simp only [encodeFinVec, List.length_flatMap, List.length_map]
  have hsum : ((List.finRange k).map fun i ↦ (ea (xs i)).length).sum =
      (List.ofFn fun i : Fin k ↦ (ea (xs i)).length).sum := by
    congr 1
    exact List.ofFn_eq_map.symm
  rw [hsum, List.sum_ofFn]

/-- Framed self-delimiting bitstring encoding of a single `w : List Bool`, escaping each bit
`b` as `[true, b]` and terminating with `[false]`. -/
def frameBits (w : List Bool) : List Bool :=
  w.flatMap (fun b ↦ [true, b]) ++ [false]

/-- Length of `frameBits w` equals `2 * w.length + 1`. -/
@[simp, grind =]
lemma length_frameBits (w : List Bool) : (frameBits w).length = 2 * w.length + 1 := by
  simp only [frameBits, List.length_append, List.length_flatMap, List.length_cons, List.length_nil]
  have hmap : ∀ u : List Bool, (u.map fun _ : Bool ↦ 0 + 1 + 1).sum = 2 * u.length := fun u ↦ by
    induction u with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  rw [hmap w]

/-- Framed bitstring list encoding `encodeBitsList ls` concatenating `frameBits w` over `ls`. -/
def encodeBitsList (ls : List (List Bool)) : List Bool :=
  ls.flatMap frameBits

/-- Length of `encodeBitsList ls` equals `2 * (ls.map List.length).sum + ls.length`. -/
lemma length_encodeBitsList (ls : List (List Bool)) :
    (encodeBitsList ls).length = 2 * (ls.map List.length).sum + ls.length := by
  induction ls with
  | nil => simp [encodeBitsList]
  | cons l ls ih =>
    simp only [encodeBitsList, List.flatMap_cons, List.length_append, length_frameBits,
      List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- Total slot extractor recovering the `rem`-th framed bitstring from an arbitrary bitstring
`w : List Bool` under `frameBits` framing. -/
def extractSlot : ℕ → List Bool → List Bool
  | 0, true :: b :: rest => b :: extractSlot 0 rest
  | r + 1, true :: _ :: rest => extractSlot (r + 1) rest
  | 0, false :: _ => []
  | r + 1, false :: rest => extractSlot r rest
  | _, _ => []

/-- Dropping the first `rem + 1` framed slots from `w : List Bool`. -/
def dropSlot : ℕ → List Bool → List Bool
  | 0, true :: _ :: rest => dropSlot 0 rest
  | r + 1, true :: _ :: rest => dropSlot (r + 1) rest
  | 0, false :: rest => rest
  | r + 1, false :: rest => dropSlot r rest
  | _, _ => []

@[simp]
lemma extractSlot_zero_frameBits (w rest : List Bool) :
    extractSlot 0 (frameBits w ++ rest) = w := by
  induction w with
  | nil => simp [frameBits, extractSlot]
  | cons b ws ih =>
    simpa [frameBits, extractSlot, List.append_assoc] using congrArg (b :: ·) ih

@[simp]
lemma dropSlot_zero_frameBits (w rest : List Bool) :
    dropSlot 0 (frameBits w ++ rest) = rest := by
  induction w with
  | nil => simp [frameBits, dropSlot]
  | cons b ws ih =>
    simpa [frameBits, dropSlot, List.append_assoc] using ih

lemma extractSlot_succ_frameBits (r : ℕ) (w rest : List Bool) :
    extractSlot (r + 1) (frameBits w ++ rest) = extractSlot r rest := by
  induction w with
  | nil => simp [frameBits, extractSlot]
  | cons b ws ih =>
    simpa [frameBits, extractSlot, List.append_assoc] using ih

/-- On `encodeBitsList ls`, `extractSlot i` recovers `ls.getD i []`. -/
@[simp]
lemma extractSlot_encodeBitsList (ls : List (List Bool)) (i : ℕ) :
    extractSlot i (encodeBitsList ls) = ls.getD i [] := by
  induction ls generalizing i with
  | nil => cases i <;> simp [encodeBitsList, extractSlot]
  | cons l ls ih =>
    cases i with
    | zero =>
      simp [encodeBitsList]
    | succ i =>
      simpa [encodeBitsList, extractSlot_succ_frameBits] using ih i

lemma extractSlot_succ_eq_drop (r : ℕ) (w : List Bool) :
    extractSlot (r + 1) w = extractSlot r (dropSlot 0 w) := by
  match w with
  | [] => simp [extractSlot, dropSlot]
  | [true] => simp [extractSlot, dropSlot]
  | false :: rest => simp [extractSlot, dropSlot]
  | true :: b :: rest =>
    simp only [extractSlot, dropSlot]
    exact extractSlot_succ_eq_drop r rest
termination_by w.length

lemma length_extractSlot_le (r : ℕ) (w : List Bool) :
    (extractSlot r w).length ≤ w.length := by
  match r, w with
  | _, [] => simp [extractSlot]
  | _, [true] => simp [extractSlot]
  | 0, false :: _ => simp [extractSlot]
  | r + 1, false :: rest =>
    simp only [extractSlot, List.length_cons]
    exact (length_extractSlot_le r rest).trans (Nat.le_succ _)
  | 0, true :: b :: rest =>
    simp only [extractSlot, List.length_cons]
    have := length_extractSlot_le 0 rest
    omega
  | r + 1, true :: _ :: rest =>
    simp only [extractSlot, List.length_cons]
    have := length_extractSlot_le (r + 1) rest
    omega
termination_by w.length

@[simp]
lemma encodeBitsList_nil : encodeBitsList [] = [] := by rfl

@[simp]
lemma encodeBitsList_cons (l : List Bool) (ls : List (List Bool)) :
    encodeBitsList (l :: ls) = frameBits l ++ encodeBitsList ls := by rfl

@[simp]
lemma extractSlot_zero_nil : extractSlot 0 [] = [] := by rfl

@[simp]
lemma extractSlot_zero_singleton_true : extractSlot 0 [true] = [] := by rfl

@[simp]
lemma extractSlot_zero_cons_false (rest : List Bool) :
    extractSlot 0 (false :: rest) = [] := by rfl

@[simp]
lemma extractSlot_zero_cons_true_cons (b : Bool) (rest : List Bool) :
    extractSlot 0 (true :: b :: rest) = b :: extractSlot 0 rest := by rfl

@[simp]
lemma dropSlot_zero_nil : dropSlot 0 [] = [] := by rfl

@[simp]
lemma dropSlot_zero_singleton_true : dropSlot 0 [true] = [] := by rfl

@[simp]
lemma dropSlot_zero_cons_false (rest : List Bool) :
    dropSlot 0 (false :: rest) = rest := by rfl

@[simp]
lemma dropSlot_zero_cons_true_cons (b : Bool) (rest : List Bool) :
    dropSlot 0 (true :: b :: rest) = dropSlot 0 rest := by rfl

lemma length_dropSlot_zero_le (w : List Bool) : (dropSlot 0 w).length ≤ w.length := by
  match w with
  | [] => simp [dropSlot]
  | [true] => simp [dropSlot]
  | false :: _ => simp [dropSlot]
  | true :: _ :: rest =>
    simp only [dropSlot, List.length_cons]
    have := length_dropSlot_zero_le rest
    omega

/-! #### Polynomial-Time Slot Extraction Machine -/

private lemma tm2_cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : Turing.TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [Turing.TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma tm2_cfg_ext7 {K₁ Λ σ : Type*} {Γ : K₁ ⊕ Fin 7 → Type*}
    {c₁ c₂ : Turing.TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs₁ : ∀ k, c₁.stk (.inl k) = c₂.stk (.inl k))
    (hs₂ : ∀ j : Fin 7, c₁.stk (.inr j) = c₂.stk (.inr j)) : some c₁ = some c₂ :=
  congrArg some (tm2_cfg_ext hl hv fun | .inl k => hs₁ k | .inr j => hs₂ j)

private lemma tm2_exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, h⟩
  refine ⟨s + 1, Nat.succ_le_succ hs, ?_⟩
  rw [Function.iterate_succ_apply]; change (flip bind f)^[s] (f c) = _; rwa [hstep]

private lemma tm2_exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, h₁⟩; rcases h₂ with ⟨s₂, hs₂, h₂⟩
  exact ⟨s₁ + s₂, Nat.add_le_add hs₁ hs₂, by
    rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂⟩

private noncomputable def tm2_outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → Turing.TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : Turing.TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (Turing.TM2.step m))^[s] (some c₀) = some c₁) :
    Turing.TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : Turing.FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : Turing.initList tm L = c₀ := tm2_cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : Turing.haltList tm L' = c₁ := tm2_cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (Turing.TM2.step m))^[Classical.choose h] (some (Turing.initList tm L)) =
    some (Turing.haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

private def slotProg (i : ℕ) :
    (Fin (i + 1) × Bool) ⊕ Bool →
      Turing.TM2.Stmt (fun _ : Fin 3 ↦ Bool) ((Fin (i + 1) × Bool) ⊕ Bool) (Option Bool)
  | .inl (r, false) =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun s ↦ s.getD false)
        (.load (fun _ ↦ none) (.goto fun _ ↦ .inl (r, true)))
        (if hr : r.val = 0 then .load (fun _ ↦ none) (.goto fun _ ↦ .inr true)
         else .load (fun _ ↦ none) (.goto fun _ ↦ .inl (⟨r.val - 1, by omega⟩, false))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ .inr false)))
  | .inl (r, true) =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (if r.val = 0 then
        .push 1 (fun s ↦ s.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ .inl (r, false)))
       else .load (fun _ ↦ none) (.goto fun _ ↦ .inl (r, false)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ .inr false)))
  | .inr true =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ .inr true))
      (.load (fun _ ↦ none) (.goto fun _ ↦ .inr false)))
  | .inr false =>
    .pop 1 (fun _ o ↦ o) (.branch Option.isSome
      (.push 2 (fun s ↦ s.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ .inr false)))
      (.load (fun _ ↦ none) .halt))

private def slotCfg (i : ℕ) (l : Option ((Fin (i + 1) × Bool) ⊕ Bool))
    (u₀ u₁ u₂ : List Bool) :
    Turing.TM2.Cfg (fun _ : Fin 3 ↦ Bool) ((Fin (i + 1) × Bool) ⊕ Bool) (Option Bool) :=
  ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

private noncomputable def extractSlotComputableInPolyTime (i : ℕ) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (extractSlot i) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ ↦ Bool, Λ := (Fin (i + 1) × Bool) ⊕ Bool,
      main := .inl (⟨i, Nat.lt_succ_self i⟩, false), σ := Option Bool, initialState := none,
      m := slotProg i }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun w := by
    have hrev : ∀ (u₁ u₂ : List Bool), ∃ s ≤ u₁.length + 1,
        (flip bind (Turing.TM2.step (slotProg i)))^[s]
          (some (slotCfg i (some (.inr false)) [] u₁ u₂)) =
          some (slotCfg i none [] [] (u₁.reverse ++ u₂)) := fun u₁ ↦ by
      induction u₁ with
      | nil =>
        intro u₂; refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
      | cons b bs ih =>
        intro u₂; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        refine tm2_exists_iterate_step ?_ (ih (b :: u₂))
        exact congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by
          fin_cases k <;> simp [slotProg, Turing.TM2.stepAux, slotCfg])
    have hdrain : ∀ (u₀ u₁ : List Bool), ∃ s ≤ u₀.length + 1,
        (flip bind (Turing.TM2.step (slotProg i)))^[s]
          (some (slotCfg i (some (.inr true)) u₀ u₁ [])) =
          some (slotCfg i (some (.inr false)) [] u₁ []) := fun u₀ u₁ ↦ by
      induction u₀ with
      | nil =>
        refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
      | cons b bs ih =>
        rw [List.length_cons, Nat.add_right_comm]
        refine tm2_exists_iterate_step ?_ ih
        exact congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by
          fin_cases k <;> simp [slotProg, Turing.TM2.stepAux, slotCfg])
    have hscan : ∀ (n : ℕ) (u₀ : List Bool) (_hn : u₀.length ≤ n)
        (r : Fin (i + 1)) (u₁ : List Bool),
        ∃ s ≤ u₀.length + u₁.length + (extractSlot r.val u₀).length + 2,
          (flip bind (Turing.TM2.step (slotProg i)))^[s]
            (some (slotCfg i (some (.inl (r, false))) u₀ u₁ [])) =
            some (slotCfg i none [] [] (u₁.reverse ++ extractSlot r.val u₀)) := by
      intro n
      induction n with
      | zero =>
        intro u₀ hu₀ r u₁
        have hnil : u₀ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hu₀)
        subst hnil
        have hstep : Turing.TM2.step (slotProg i)
            (slotCfg i (some (.inl (r, false))) [] u₁ []) =
            some (slotCfg i (some (.inr false)) [] u₁ []) :=
          congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
        rcases tm2_exists_iterate_step hstep (hrev u₁ []) with ⟨s, hs, hev⟩
        refine ⟨s, hs.trans (by simp [extractSlot]), ?_⟩
        simpa [extractSlot] using hev
      | succ n ih =>
        intro u₀ hu₀ r u₁
        cases u₀ with
        | nil =>
          have hstep : Turing.TM2.step (slotProg i)
              (slotCfg i (some (.inl (r, false))) [] u₁ []) =
              some (slotCfg i (some (.inr false)) [] u₁ []) :=
            congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
          rcases tm2_exists_iterate_step hstep (hrev u₁ []) with ⟨s, hs, hev⟩
          refine ⟨s, hs.trans (by simp [extractSlot]), ?_⟩
          simpa [extractSlot] using hev
        | cons b₀ rest₀ =>
          cases b₀
          · by_cases hr : r.val = 0
            · have hext : extractSlot r.val (false :: rest₀) = [] := by rw [hr]; rfl
              have hstep : Turing.TM2.step (slotProg i)
                  (slotCfg i (some (.inl (r, false))) (false :: rest₀) u₁ []) =
                  some (slotCfg i (some (.inr true)) rest₀ u₁ []) :=
                congrArg some (tm2_cfg_ext (by simp [slotProg, Turing.TM2.stepAux, slotCfg, hr])
                  (by simp [slotProg, Turing.TM2.stepAux, slotCfg, hr]) fun k ↦ by
                  fin_cases k <;> simp [slotProg, Turing.TM2.stepAux, slotCfg, hr])
              rcases tm2_exists_iterate_step hstep
                (tm2_exists_iterate_trans (hdrain rest₀ u₁) (hrev u₁ [])) with ⟨s, hs, hev⟩
              refine ⟨s, hs.trans (by simp [hext]; omega), ?_⟩
              simpa [hext] using hev
            · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr
              let rPrev : Fin (i + 1) := ⟨r.val - 1, by omega⟩
              have hext : extractSlot r.val (false :: rest₀) = extractSlot rPrev.val rest₀ := by
                have hreq : r' = r.val - 1 := by omega
                rw [hr']; simp [extractSlot, rPrev, hreq]
              have hstep : Turing.TM2.step (slotProg i)
                  (slotCfg i (some (.inl (r, false))) (false :: rest₀) u₁ []) =
                  some (slotCfg i (some (.inl (rPrev, false))) rest₀ u₁ []) :=
                congrArg some (tm2_cfg_ext
                  (by simp [slotProg, Turing.TM2.stepAux, slotCfg, hr, rPrev])
                  (by simp [slotProg, Turing.TM2.stepAux, slotCfg, hr]) fun k ↦ by
                  fin_cases k <;> simp [slotProg, Turing.TM2.stepAux, slotCfg, hr])
              have hrec := ih rest₀ (by simp at hu₀; omega) rPrev u₁
              rcases tm2_exists_iterate_step hstep hrec with ⟨s, hs, hev⟩
              refine ⟨s, hs.trans (by simp [hext]; omega), ?_⟩
              simpa [hext] using hev
          · cases rest₀ with
            | nil =>
              have hstep1 : Turing.TM2.step (slotProg i)
                  (slotCfg i (some (.inl (r, false))) [true] u₁ []) =
                  some (slotCfg i (some (.inl (r, true))) [] u₁ []) :=
                congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by
                  fin_cases k <;> simp [slotProg, Turing.TM2.stepAux, slotCfg])
              have hstep2 : Turing.TM2.step (slotProg i)
                  (slotCfg i (some (.inl (r, true))) [] u₁ []) =
                  some (slotCfg i (some (.inr false)) [] u₁ []) :=
                congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by
                  fin_cases k <;> simp [slotProg, Turing.TM2.stepAux, slotCfg])
              rcases tm2_exists_iterate_step hstep1
                (tm2_exists_iterate_step hstep2 (hrev u₁ [])) with ⟨s, hs, hev⟩
              have hext : extractSlot r.val [true] = [] := by cases r.val <;> rfl
              refine ⟨s, hs.trans (by simp [hext]; omega), ?_⟩
              simpa [hext] using hev
            | cons b₁ rest₁ =>
              have hstep1 : Turing.TM2.step (slotProg i)
                  (slotCfg i (some (.inl (r, false))) (true :: b₁ :: rest₁) u₁ []) =
                  some (slotCfg i (some (.inl (r, true))) (b₁ :: rest₁) u₁ []) :=
                congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by
                  fin_cases k <;> simp [slotProg, Turing.TM2.stepAux, slotCfg])
              by_cases hr : r.val = 0
              · have hstep2 : Turing.TM2.step (slotProg i)
                    (slotCfg i (some (.inl (r, true))) (b₁ :: rest₁) u₁ []) =
                    some (slotCfg i (some (.inl (r, false))) rest₁ (b₁ :: u₁) []) :=
                  congrArg some (tm2_cfg_ext (by simp [slotProg, Turing.TM2.stepAux, slotCfg, hr])
                    (by simp [slotProg, Turing.TM2.stepAux, slotCfg, hr]) fun k ↦ by
                    fin_cases k <;> simp [slotProg, Turing.TM2.stepAux, slotCfg, hr])
                have hrec := ih rest₁ (by simp at hu₀; omega) r (b₁ :: u₁)
                rcases tm2_exists_iterate_step hstep1
                  (tm2_exists_iterate_step hstep2 hrec) with ⟨s, hs, hev⟩
                have hext : extractSlot r.val (true :: b₁ :: rest₁) =
                    b₁ :: extractSlot r.val rest₁ := by
                  rw [hr]; rfl
                refine ⟨s, hs.trans (by simp [hext]; omega), ?_⟩
                simpa [hext, List.reverse_cons, List.append_assoc] using hev
              · have hstep2 : Turing.TM2.step (slotProg i)
                    (slotCfg i (some (.inl (r, true))) (b₁ :: rest₁) u₁ []) =
                    some (slotCfg i (some (.inl (r, false))) rest₁ u₁ []) :=
                  congrArg some (tm2_cfg_ext (by simp [slotProg, Turing.TM2.stepAux, slotCfg, hr])
                    (by simp [slotProg, Turing.TM2.stepAux, slotCfg, hr]) fun k ↦ by
                    fin_cases k <;> simp [slotProg, Turing.TM2.stepAux, slotCfg, hr])
                have hrec := ih rest₁ (by simp at hu₀; omega) r u₁
                rcases tm2_exists_iterate_step hstep1
                  (tm2_exists_iterate_step hstep2 hrec) with ⟨s, hs, hev⟩
                obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr
                have hext : extractSlot r.val (true :: b₁ :: rest₁) =
                    extractSlot r.val rest₁ := by
                  rw [hr']; rfl
                refine ⟨s, hs.trans (by simp [hext]; omega), ?_⟩
                simpa [hext] using hev
    have hmain := hscan w.length w le_rfl ⟨i, Nat.lt_succ_self i⟩ []
    have hlen := length_extractSlot_le i w
    have hmi : List.map (Equiv.refl Bool).invFun w = w := List.map_id w
    have hmo : List.map (Equiv.refl Bool).invFun (extractSlot i w) = extractSlot i w :=
      List.map_id _
    dsimp only [id_eq]; rw [hmi, hmo]
    refine Turing.TM2OutputsInTime.mono
      (tm2_outputsInTimeOfExists (0 : Fin 3) 2 (fun _ ↦ Bool) ((Fin (i + 1) × Bool) ⊕ Bool)
        (.inl (⟨i, Nat.lt_succ_self i⟩, false)) (Option Bool) none (slotProg i) w (extractSlot i w)
        (w.length + 0 + (extractSlot i w).length + 2)
        (slotCfg i (some (.inl (⟨i, Nat.lt_succ_self i⟩, false))) w [] [])
        (slotCfg i none [] [] (extractSlot i w))
        ⟨rfl, rfl, rfl, fun k hk ↦ by fin_cases k <;> [exact (hk rfl).elim; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by fin_cases k <;> [rfl; rfl; exact (hk rfl).elim]⟩
        (by simpa using hmain)) ?_
    simp; omega

private lemma computableInPolyTime_extractSlot (i : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (extractSlot i) :=
  computableInPolyTime_iff.mpr ⟨extractSlotComputableInPolyTime i⟩

private lemma computableInPolyTime_encodeFinVec_proj {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) {k : ℕ} (i : Fin k) :
    ComputableInPolyTime (encodeFinVec ea) ea (fun xs ↦ xs i) := by
  let _ : Fintype αΓ := Fintype.ofFinite αΓ
  let M := Turing.filterMapListComputableInPolyTime (Fin k × αΓ) αΓ
    (fun q ↦ if q.1 = i then some q.2 else none)
  refine computableInPolyTime_iff.mpr ⟨{
    tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
    time := M.time, outputsFun := fun xs ↦ ?_ }⟩
  have heq : (encodeFinVec ea xs).filterMap (fun q ↦ if q.1 = i then some q.2 else none) =
      ea (xs i) := by
    rw [encodeFinVec, List.filterMap_flatMap]
    have hinner : ∀ j : Fin k,
        ((ea (xs j)).map (j, ·)).filterMap (fun q ↦ if q.1 = i then some q.2 else none) =
          if j = i then ea (xs j) else [] := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [List.filterMap_map]
      · simp only [hj, ↓reduceIte, List.filterMap_map, Function.comp_def]
        induction ea (xs j) with
        | nil => rfl
        | cons _ _ ih => simp [ih]
    have hmap : (List.finRange k).flatMap (fun j ↦
        ((ea (xs j)).map (j, ·)).filterMap (fun q ↦ if q.1 = i then some q.2 else none)) =
        (List.finRange k).flatMap (fun j ↦ if j = i then ea (xs j) else []) := by
      congr 1; funext j; exact hinner j
    rw [hmap]
    have hmem : i ∈ List.finRange k := List.mem_finRange i
    have hnd : (List.finRange k).Nodup := List.nodup_finRange k
    generalize List.finRange k = L at hmem hnd
    induction L with
    | nil => simp at hmem
    | cons j js ih =>
      simp only [List.flatMap_cons]
      rcases List.nodup_cons.mp hnd with ⟨hj_not, hjs_nd⟩
      rcases List.mem_cons.mp hmem with rfl | hmem_js
      · simp only [↓reduceIte]
        have hrest : js.flatMap (fun m ↦ if m = i then ea (xs m) else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro m hm
          have hne : m ≠ i := fun h ↦ hj_not (h ▸ hm)
          simp [hne]
        rw [hrest, List.append_nil]
      · have hne : j ≠ i := fun h ↦ hj_not (h ▸ hmem_js)
        simp only [hne, ↓reduceIte, List.nil_append]
        exact ih hmem_js hjs_nd
  simpa only [id_eq, heq] using M.outputsFun (encodeFinVec ea xs)

private lemma length_ea_le_encodeFinVec {α αΓ : Type} (ea : α → List αΓ) {k : ℕ}
    (xs : Fin k → α) (i : Fin k) :
    (ea (xs i)).length ≤ (encodeFinVec ea xs).length := by
  rw [length_encodeFinVec]
  exact Finset.single_le_sum (f := fun j : Fin k ↦ (ea (xs j)).length)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma computableInPolyTime_bool_ite {β βΓ : Type}
    {eb : β → List βΓ} {c t f : β → Bool}
    (hc : ComputableInPolyTime eb encodeBool c)
    (ht : ComputableInPolyTime eb encodeBool t)
    (hf : ComputableInPolyTime eb encodeBool f) :
    ComputableInPolyTime eb encodeBool (fun x ↦ if c x = true then t x else f x) := by
  have hand := computableInPolyTime_iff.mpr ⟨Turing.andComputableInPolyTime⟩
  have hor := computableInPolyTime_iff.mpr ⟨Turing.orComputableInPolyTime⟩
  have hnot := computableInPolyTime_iff.mpr ⟨Turing.notComputableInPolyTime⟩
  have h1 := (hc.prodMk ht).comp hand
  have h2 := ((hc.comp hnot).prodMk hf).comp hand
  have h3 := (h1.prodMk h2).comp hor
  have heq : (fun x ↦ ((c x && t x) || ((!c x) && f x))) =
      fun x ↦ if c x = true then t x else f x := by
    ext x; cases c x <;> simp
  rwa [← heq]

private lemma computableInPolyTime_evalFinBool {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} :
    ∀ (k : ℕ) (C : (Fin k → Bool) → Bool) (g : Fin k → β → Bool),
      (∀ i, ComputableInPolyTime eb encodeBool (g i)) →
      ComputableInPolyTime eb encodeBool (fun x ↦ C (fun i ↦ g i x))
  | 0, C, g, _ =>
    have heq : (fun x ↦ C (fun i ↦ g i x)) = fun _ ↦ C Fin.elim0 := by
      ext x; congr 1; ext i; exact Fin.elim0 i
    heq ▸ computableInPolyTime_const eb encodeBool (C Fin.elim0)
  | k + 1, C, g, hg => by
    let Ctrue : (Fin k → Bool) → Bool := fun u ↦ C (Fin.cons true u)
    let Cfalse : (Fin k → Bool) → Bool := fun u ↦ C (Fin.cons false u)
    have hT := computableInPolyTime_evalFinBool k Ctrue (fun j ↦ g j.succ) (fun j ↦ hg j.succ)
    have hF := computableInPolyTime_evalFinBool k Cfalse (fun j ↦ g j.succ) (fun j ↦ hg j.succ)
    have hite := computableInPolyTime_bool_ite (hg 0) hT hF
    have heq : (fun x ↦ if g 0 x = true then Ctrue (fun j ↦ g j.succ x) else
        Cfalse (fun j ↦ g j.succ x)) = fun x ↦ C (fun i ↦ g i x) := by
      ext x
      have hcons : Fin.cons (g 0 x) (fun j : Fin k ↦ g j.succ x) = fun i ↦ g i x := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      cases hg0 : g 0 x <;> simp [Ctrue, Cfalse, ← hg0, hcons]
    rwa [← heq]

private lemma finite_alphaGamma_of_inNP {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : InNP ea L) : Finite αΓ := by
  rcases inNP_iff.mp hL with ⟨_, _, hV_poly, _⟩
  rcases computableInPolyTime_iff.mp hV_poly with ⟨M⟩
  let _ : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin
  let instSum : Fintype (αΓ ⊕ Bool) := Fintype.ofEquiv _ M.inputAlphabet
  let _ : Fintype αΓ := @Fintype.ofInjective αΓ (αΓ ⊕ Bool) instSum Sum.inl Sum.inl_injective
  infer_instance

/-- **NP closure under fixed-arity monotone combiners**: if `L ∈ InNP ea` and
`C : (Fin k → Bool) → Bool` is monotone, then `combineLang C L ∈ InNP (encodeFinVec ea)`. -/
theorem InNP.combineLang {α αΓ : Type} {ea : α → List αΓ} {k : ℕ}
    {C : (Fin k → Bool) → Bool} (hC : Monotone C) {L : Set α} (hL : InNP ea L) :
    InNP (encodeFinVec ea (k := k)) (combineLang C L) := by
  have hFin : Finite αΓ := finite_alphaGamma_of_inNP hL
  let _ : Fintype αΓ := Fintype.ofFinite αΓ
  rcases inNP_iff.mp hL with ⟨q, V, hV_poly, hV_spec⟩
  let wSlot : (Fin k → α) × List Bool → Fin k → List Bool :=
    fun p i ↦ extractSlot i.val p.2
  let bCoord : Fin k → (Fin k → α) × List Bool → Bool :=
    fun i p ↦ decide ((wSlot p i).length ≤ q.eval (ea (p.1 i)).length) && V (p.1 i, wSlot p i)
  let Vc : (Fin k → α) × List Bool → Bool := fun p ↦ C (fun i ↦ bCoord i p)
  let enc := encodeProdList (encodeFinVec ea (k := k)) (id : List Bool → List Bool)
  have hand : ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 && p.2) :=
    computableInPolyTime_iff.mpr ⟨Turing.andComputableInPolyTime⟩
  have hb_poly : ∀ i : Fin k, ComputableInPolyTime enc encodeBool (bCoord i) := fun i ↦ by
    have hxs : ComputableInPolyTime enc ea (fun p : (Fin k → α) × List Bool ↦ p.1 i) :=
      (computableInPolyTime_fst (encodeFinVec ea (k := k)) id).comp
        (computableInPolyTime_encodeFinVec_proj ea i)
    have hw : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ wSlot p i) :=
      (computableInPolyTime_snd (encodeFinVec ea (k := k)) id).comp
        (computableInPolyTime_extractSlot i.val)
    have hbd : ComputableInPolyTime enc encodeBool
        (fun p ↦ decide ((wSlot p i).length ≤ q.eval (ea (p.1 i)).length)) :=
      (hxs.prodMk hw).comp
        (computableInPolyTime_iff.mpr ⟨Turing.witnessBoundComputableInPolyTime ea q⟩)
    have hV_i : ComputableInPolyTime enc encodeBool (fun p ↦ V (p.1 i, wSlot p i)) :=
      (hxs.prodMk hw).comp hV_poly
    exact (hbd.prodMk hV_i).comp hand
  refine inNP_iff.mpr ⟨Polynomial.C (2 * k) * q + Polynomial.C k, Vc,
    computableInPolyTime_evalFinBool k C bCoord hb_poly, fun xs ↦ ?_⟩
  classical
  constructor
  · intro hxs
    rw [mem_combineLang_iff] at hxs
    have hex : ∀ i : Fin k, ∃ u : List Bool, u.length ≤ q.eval (ea (xs i)).length ∧
        (decide (u.length ≤ q.eval (ea (xs i)).length) && V (xs i, u)) = decide (xs i ∈ L) :=
      fun i ↦ by
        by_cases hi : xs i ∈ L
        · rcases (hV_spec (xs i)).mp hi with ⟨u, hu_len, hu_V⟩
          exact ⟨u, hu_len, by simp [hi, hu_len, hu_V]⟩
        · refine ⟨[], Nat.zero_le _, ?_⟩
          have hfalse : V (xs i, []) = false := by
            by_contra hne
            have ht : V (xs i, []) = true := Bool.eq_true_of_not_eq_false hne
            exact hi ((hV_spec (xs i)).mpr ⟨[], Nat.zero_le _, ht⟩)
          simp [hi, hfalse]
    choose u hu_len hu_eq using hex
    let ls : List (List Bool) := (List.finRange k).map u
    let w : List Bool := encodeBitsList ls
    have hw_slot : ∀ i : Fin k, wSlot (xs, w) i = u i := fun i ↦ by
      simp only [wSlot, w, extractSlot_encodeBitsList, ls]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [i.isLt]), List.getElem_finRange]
      simp
    have hw_len : w.length ≤
        (Polynomial.C (2 * k) * q + Polynomial.C k).eval (encodeFinVec ea xs).length := by
      have hsum_map : (ls.map List.length).sum = ∑ i : Fin k, (u i).length := by
        simp only [ls, List.map_map, Function.comp_def]
        have hsum : ((List.finRange k).map fun i ↦ (u i).length).sum =
            (List.ofFn fun i : Fin k ↦ (u i).length).sum := by
          congr 1; exact List.ofFn_eq_map.symm
        rw [hsum, List.sum_ofFn]
      have hle_sum : ∑ i : Fin k, (u i).length ≤ k * q.eval (encodeFinVec ea xs).length := by
        calc ∑ i : Fin k, (u i).length
            ≤ ∑ _i : Fin k, q.eval (encodeFinVec ea xs).length :=
              Finset.sum_le_sum fun i _ ↦
                (hu_len i).trans (q.monotone_eval_nat (length_ea_le_encodeFinVec ea xs i))
          _ = k * q.eval (encodeFinVec ea xs).length := by simp
      have hls_len : ls.length = k := by simp [ls]
      rw [show w = encodeBitsList ls from rfl, length_encodeBitsList, hsum_map, hls_len]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
      omega
    refine ⟨w, hw_len, ?_⟩
    simp only [Vc, bCoord]
    have hfun : (fun i ↦ decide ((wSlot (xs, w) i).length ≤ q.eval (ea (xs i)).length) &&
        V (xs i, wSlot (xs, w) i)) = fun i ↦ decide (xs i ∈ L) := by
      ext i; rw [hw_slot i, hu_eq i]
    rw [hfun, hxs]
  · rintro ⟨w, _, hVc⟩
    rw [mem_combineLang_iff]
    have hle : (fun i ↦ bCoord i (xs, w)) ≤ fun i ↦ decide (xs i ∈ L) := fun i ↦ by
      by_cases hb : bCoord i (xs, w) = true
      · simp only [bCoord, Bool.and_eq_true, decide_eq_true_eq] at hb
        have hin : xs i ∈ L := (hV_spec (xs i)).mpr ⟨wSlot (xs, w) i, hb.1, hb.2⟩
        simp [hin]
      · simp only [Bool.not_eq_true] at hb
        dsimp only
        rw [hb]
        exact Bool.false_le _
    have hmono := hC hle
    change C (fun i ↦ bCoord i (xs, w)) = true at hVc
    rw [hVc] at hmono
    cases hC_val : C (fun i ↦ decide (xs i ∈ L))
    · simp only [hC_val] at hmono; exact absurd hmono (by decide)
    · rfl

-- Non-vacuity witness for `InNP.combineLang` on monotone 3-majority over `{true}`:
example :
    InNP (encodeFinVec encodeBool (k := 3))
      (combineLang (fun x : Fin 3 → Bool ↦ (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2))
        ({true} : Set Bool)) := by
  have hmono : Monotone (fun x : Fin 3 → Bool ↦
      (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) := fun x y hxy ↦ by
    have h0 := hxy 0; have h1 := hxy 1; have h2 := hxy 2
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> simp_all
  have hL : InNP encodeBool ({true} : Set Bool) :=
    InP.inNP (inP_iff.mpr ⟨id, fun x ↦ by cases x <;> simp, computableInPolyTime_id encodeBool⟩)
  exact InNP.combineLang hmono hL

end NPClosure

end PaperLib.Complexity
