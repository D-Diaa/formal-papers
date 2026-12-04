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
import PaperLib.Computability.Complexity.NoiseAmplification.FixedCombiners
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Closure of NP Under Monotone Polynomial-Time Combiners

This module establishes closure of `Computability.InNP` under variable-arity coordinatewise
monotone polynomial-time bitstring combiners (`IsCoordMonotone`, `combineListLang`,
`encodeFramedList`, `InNP.combineListLang`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Complexity.IsCoordMonotone`, `PaperLib.Complexity.combineListLang`,
  `PaperLib.Complexity.encodeFramedList`: coordinatewise monotonicity on equal-length bitstrings,
  variable-arity combined language, and framed list encoding.

## Main results

- `PaperLib.Complexity.InNP.combineListLang`: closure of `Computability.InNP` under variable-arity
  coordinatewise monotone polynomial-time combiners.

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

section NPClosure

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

private lemma finite_alphaGamma_of_inNP {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : InNP ea L) : Finite αΓ := by
  rcases inNP_iff.mp hL with ⟨_, _, hV_poly, _⟩
  rcases computableInPolyTime_iff.mp hV_poly with ⟨M⟩
  let _ : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin
  let instSum : Fintype (αΓ ⊕ Bool) := Fintype.ofEquiv _ M.inputAlphabet
  let _ : Fintype αΓ := @Fintype.ofInjective αΓ (αΓ ⊕ Bool) instSum Sum.inl Sum.inl_injective
  infer_instance


/-- Coordinatewise monotonicity on equal-length bitstrings (`List Bool`):
`u.length = v.length` and `u[i] ≤ v[i]` implies `C u ≤ C v`. -/
def IsCoordMonotone (C : List Bool → Bool) : Prop :=
  ∀ ⦃u v : List Bool⦄, List.Forall₂ (· ≤ ·) u v → C u ≤ C v

/-- Length-and-index characterization of `IsCoordMonotone`. -/
lemma isCoordMonotone_iff {C : List Bool → Bool} :
    IsCoordMonotone C ↔
      ∀ u v : List Bool, u.length = v.length →
        (∀ i < u.length, u.getD i false ≤ v.getD i false) → C u ≤ C v := by
  constructor
  · intro h u v hlen hget
    refine h (List.forall₂_iff_get.mpr ⟨hlen, fun i hi₁ _ ↦ ?_⟩)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem (hlen ▸ hi₁)] using hget i hi₁
  · intro h u v hfa
    rcases List.forall₂_iff_get.mp hfa with ⟨hlen, hget⟩
    refine h u v hlen fun i hi ↦ ?_
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (hlen ▸ hi)] using hget i hi (hlen ▸ hi)

/-- Variable-arity combined language over `List α`. -/
noncomputable def combineListLang {α : Type*} (C : List Bool → Bool) (L : Set α) : Set (List α) :=
  {xs | C (xs.map fun x ↦ @decide (x ∈ L) (Classical.propDecidable _)) = true}

/-- Membership characterization for `combineListLang`. -/
@[simp, grind =]
lemma mem_combineListLang_iff {α : Type*} (C : List Bool → Bool) (L : Set α)
    [∀ x, Decidable (x ∈ L)] (xs : List α) :
    xs ∈ combineListLang C L ↔ C (xs.map fun x ↦ decide (x ∈ L)) = true := by
  simp only [combineListLang, Set.mem_ofPred_eq]
  have hfun : (xs.map fun x ↦ @decide (x ∈ L) (Classical.propDecidable _)) =
      xs.map fun x ↦ decide (x ∈ L) :=
    List.map_congr_left fun x _ ↦ by by_cases hx : x ∈ L <;> simp [hx]
  rw [hfun]

/-- Self-delimiting framed list encoding of `List α` over `Option αΓ`. -/
def encodeFramedList {α αΓ : Type} (ea : α → List αΓ) (xs : List α) : List (Option αΓ) :=
  xs.flatMap fun x ↦ (ea x).map some ++ [none]

lemma length_encodeFramedList {α αΓ : Type} (ea : α → List αΓ) (xs : List α) :
    (encodeFramedList ea xs).length = (xs.map fun x ↦ (ea x).length).sum + xs.length := by
  induction xs with
  | nil => simp [encodeFramedList]
  | cons x xs ih =>
    simp only [encodeFramedList, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, List.length_nil, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma length_le_encodeFramedList {α αΓ : Type} (ea : α → List αΓ) (xs : List α) :
    xs.length ≤ (encodeFramedList ea xs).length := by
  rw [length_encodeFramedList]; omega

private lemma length_elem_le_encodeFramedList {α αΓ : Type} (ea : α → List αΓ) (xs : List α)
    {x : α} (hx : x ∈ xs) : (ea x).length ≤ (encodeFramedList ea xs).length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [encodeFramedList, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, List.length_nil]
    rcases List.mem_cons.mp hx with rfl | hys
    · omega
    · have := ih hys
      simp only [encodeFramedList] at this
      omega

private def tm2_liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    Turing.TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → Turing.TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s))
      (tm2_liftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q => .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o))
      (tm2_liftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q => .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o))
      (tm2_liftStmt injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s)))
      (tm2_liftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ => .branch (fun s ↦ c (getσ s))
      (tm2_liftStmt injK injΛ onHalt getσ setσ q₁)
      (tm2_liftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

private def tm2_liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : Turing.TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : Turing.TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

private lemma tm2_stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : Turing.TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    Turing.TM2.stepAux (tm2_liftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      tm2_liftCfg injK injΛ onHalt mkσ mkStk (Turing.TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [tm2_liftStmt, Turing.TM2.stepAux, hget, hgetStk, hupdStk]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simpa [tm2_liftStmt, Turing.TM2.stepAux, hget, hset, hgetStk] using ih (f v (S k).head?) S
  | pop k f q ih =>
    simpa [tm2_liftStmt, Turing.TM2.stepAux, hget, hset, hgetStk, hupdStk] using
      ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih => simpa [tm2_liftStmt, Turing.TM2.stepAux, hget, hset] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hcv : c v <;> simp [tm2_liftStmt, Turing.TM2.stepAux, hget, hcv, ih₁, ih₂]
  | goto l => simp [tm2_liftStmt, tm2_liftCfg, Turing.TM2.stepAux, hget]
  | halt => cases onHalt <;> simp [tm2_liftStmt, tm2_liftCfg, Turing.TM2.stepAux]

private lemma tm2_iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → Turing.TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ)
    (M' : Λ' → Turing.TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = tm2_liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : Turing.TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (Turing.TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (Turing.TM2.step M'))^[t] (some (tm2_liftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (tm2_liftCfg injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => simpa using congrArg (Option.map (tm2_liftCfg injK injΛ onHalt mkσ mkStk)) ht
  | succ t ih =>
    rw [Function.iterate_succ_apply] at ht ⊢
    change (flip bind (Turing.TM2.step M₀))^[t] (Turing.TM2.step M₀ c) = some c' at ht
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      simp only [Turing.TM2.step] at ht
      have hnone : ∀ n, (flip bind (Turing.TM2.step M₀))^[n] none = none := fun n ↦ by
        induction n with
        | zero => rfl
        | succ _ ihn => rw [Function.iterate_succ_apply]; exact ihn
      rw [hnone] at ht; cases ht
    | some l =>
      have hstep : Turing.TM2.step M'
          (tm2_liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (tm2_liftCfg injK injΛ onHalt mkσ mkStk (Turing.TM2.stepAux (M₀ l) v S)) := by
        change some (Turing.TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, tm2_stepAux_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk
          hgetStk hupdStk]
      change (flip bind (Turing.TM2.step M'))^[t]
          (Turing.TM2.step M' (tm2_liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩)) = _
      rw [hstep]
      exact ih ht

private def mapVerOut {α : Type*} (Vstep : α × List Bool → Bool) : List α → List Bool → List Bool
  | [], _ => []
  | x :: xs, w => Vstep (x, extractSlot 0 w) :: mapVerOut Vstep xs (dropSlot 0 w)

private lemma mapVerOut_eq_encodeBitsList {α : Type*} (Vstep : α × List Bool → Bool) :
    ∀ (xs : List α) (ls : List (List Bool)),
      mapVerOut Vstep xs (encodeBitsList ls) =
        (List.finRange xs.length).map fun j ↦ Vstep (xs[j], ls.getD j.val [])
  | [], _ => by simp [mapVerOut]
  | x :: xs, [] => by
    simp only [mapVerOut, encodeBitsList_nil, extractSlot_zero_nil, dropSlot_zero_nil,
      List.length_cons, List.finRange_succ, List.map_cons, List.getD_nil, List.map_map,
      Function.comp_def]
    have hrec := mapVerOut_eq_encodeBitsList Vstep xs []
    simp only [encodeBitsList_nil, List.getD_nil] at hrec
    exact congrArg (Vstep (x, []) :: ·) hrec
  | x :: xs, l :: ls => by
    simp only [mapVerOut, encodeBitsList_cons, extractSlot_zero_frameBits,
      dropSlot_zero_frameBits, List.length_cons, List.finRange_succ, List.map_cons,
      List.map_map, Function.comp_def, Fin.val_succ, List.getD_cons_succ]
    exact congrArg (Vstep (x, l) :: ·) (mapVerOut_eq_encodeBitsList Vstep xs ls)

private lemma mapVerOut_length {α : Type*} (Vstep : α × List Bool → Bool) (xs : List α)
    (w : List Bool) : (mapVerOut Vstep xs w).length = xs.length := by
  induction xs generalizing w with
  | nil => simp [mapVerOut]
  | cons _ _ ih => simp [mapVerOut, ih]

private lemma mapVerOut_getElem {α : Type*} (Vstep : α × List Bool → Bool) (xs : List α)
    (w : List Bool) (j : ℕ) (hj : j < xs.length) :
    (mapVerOut Vstep xs w)[j]'(by rw [mapVerOut_length]; exact hj) =
      Vstep (xs[j], extractSlot j w) := by
  induction xs generalizing w j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [mapVerOut]
    | succ j =>
      simp only [mapVerOut, List.getElem_cons_succ]
      rw [ih (dropSlot 0 w) j (by simp at hj; omega), extractSlot_succ_eq_drop]

section MapVer

private abbrev MapVerK {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) : Type :=
  Mstep.tm.K ⊕ Fin 7

private abbrev MapVerΓ (αΓ : Type) {α : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    MapVerK Mstep → Type
  | .inl k => Mstep.tm.Γ k
  | .inr 0 => Option αΓ ⊕ Bool
  | .inr 1 => Option αΓ
  | .inr 2 => Option αΓ
  | .inr 3 => Bool
  | .inr 4 => Bool
  | .inr 5 => Mstep.tm.Γ Mstep.tm.k₀
  | .inr 6 => Mstep.tm.Γ Mstep.tm.k₀

private abbrev MapVerΛ {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) : Type :=
  Mstep.tm.Λ ⊕ Fin 12

private abbrev MapVerσ (αΓ : Type) {α : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) : Type :=
  Mstep.tm.σ × Option (Option αΓ ⊕ Bool) × Option (Option αΓ) × Option Bool ×
    Option (Mstep.tm.Γ Mstep.tm.k₀) × Option (Mstep.tm.Γ Mstep.tm.k₁)

private def mapVerV₀ {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    MapVerσ αΓ Mstep :=
  (Mstep.tm.initialState, none, none, none, none, none)

private def mapVerProg {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    MapVerΛ Mstep → Turing.TM2.Stmt (MapVerΓ αΓ Mstep) (MapVerΛ Mstep) (MapVerσ αΓ Mstep) :=
  let v₀ := mapVerV₀ Mstep
  let mk0 : Option (Option αΓ ⊕ Bool) → MapVerσ αΓ Mstep :=
    fun o ↦ (Mstep.tm.initialState, o, none, none, none, none)
  let mkOpt : Option (Option αΓ) → MapVerσ αΓ Mstep :=
    fun o ↦ (Mstep.tm.initialState, none, o, none, none, none)
  let mkBool : Option Bool → MapVerσ αΓ Mstep :=
    fun o ↦ (Mstep.tm.initialState, none, none, o, none, none)
  let mkIn : Option (Mstep.tm.Γ Mstep.tm.k₀) → MapVerσ αΓ Mstep :=
    fun o ↦ (Mstep.tm.initialState, none, none, none, o, none)
  let mkOut : Option (Mstep.tm.Γ Mstep.tm.k₁) → MapVerσ αΓ Mstep :=
    fun o ↦ (Mstep.tm.initialState, none, none, none, none, o)
  let dIn : Mstep.tm.Γ Mstep.tm.k₀ := Mstep.inputAlphabet.symm (Sum.inr false)
  fun
  | .inl l => tm2_liftStmt Sum.inl Sum.inl (some (.inr 9))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (Mstep.tm.m l)
  | .inr 0 => .pop (.inr 0) (fun _ o ↦ mk0 o) (.branch (fun s ↦ s.2.1.isSome)
      (.branch (fun s ↦ match s.2.1 with | some (.inl _) => true | _ => false)
        (.push (.inr 1) (fun s ↦ match s.2.1 with | some (.inl x) => x | _ => none)
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0)))
        (.push (.inr 3) (fun s ↦ match s.2.1 with | some (.inr b) => b | _ => false)
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
  | .inr 1 => .pop (.inr 1) (fun _ o ↦ mkOpt o) (.branch (fun s ↦ s.2.2.1.isSome)
      (.push (.inr 2) (fun s ↦ s.2.2.1.getD none) (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 2)))
  | .inr 2 => .pop (.inr 3) (fun _ o ↦ mkBool o) (.branch (fun s ↦ s.2.2.2.1.isSome)
      (.push (.inr 4) (fun s ↦ s.2.2.2.1.getD false)
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 2)))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 3)))
  | .inr 3 => .peek (.inr 2) (fun _ o ↦ mkOpt o) (.branch (fun s ↦ s.2.2.1.isSome)
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 4))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 10)))
  | .inr 4 => .pop (.inr 2) (fun _ o ↦ mkOpt o) (.branch (fun s ↦ s.2.2.1.isSome)
      (.branch (fun s ↦ match s.2.2.1 with | some (some _) => true | _ => false)
        (.push (.inr 5)
          (fun s ↦ match s.2.2.1 with
            | some (some a) => Mstep.inputAlphabet.symm (.inl a)
            | _ => dIn)
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 4)))
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 5)))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 5)))
  | .inr 5 => .pop (.inr 4) (fun _ o ↦ mkBool o) (.branch (fun s ↦ s.2.2.2.1.isSome)
      (.branch (fun s ↦ s.2.2.2.1.getD false)
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 6))
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 7)))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 7)))
  | .inr 6 => .pop (.inr 4) (fun _ o ↦ mkBool o) (.branch (fun s ↦ s.2.2.2.1.isSome)
      (.push (.inr 6) (fun s ↦ Mstep.inputAlphabet.symm (.inr (s.2.2.2.1.getD false)))
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 5)))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 7)))
  | .inr 7 => .pop (.inr 6) (fun _ o ↦ mkIn o) (.branch (fun s ↦ s.2.2.2.2.1.isSome)
      (.push (.inl Mstep.tm.k₀) (fun s ↦ s.2.2.2.2.1.getD dIn)
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 7)))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 8)))
  | .inr 8 => .pop (.inr 5) (fun _ o ↦ mkIn o) (.branch (fun s ↦ s.2.2.2.2.1.isSome)
      (.push (.inl Mstep.tm.k₀) (fun s ↦ s.2.2.2.2.1.getD dIn)
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 8)))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inl Mstep.tm.main)))
  | .inr 9 => .pop (.inl Mstep.tm.k₁) (fun _ o ↦ mkOut o)
      (.branch (fun s ↦ s.2.2.2.2.2.isSome)
        (.push (.inr 3)
          (fun s ↦ match s.2.2.2.2.2 with | some u => Mstep.outputAlphabet u | none => false)
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 3)))
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 3)))
  | .inr 10 => .pop (.inr 4) (fun _ o ↦ mkBool o) (.branch (fun s ↦ s.2.2.2.1.isSome)
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 10))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 11)))
  | .inr 11 => .pop (.inr 3) (fun _ o ↦ mkBool o) (.branch (fun s ↦ s.2.2.2.1.isSome)
      (.push (.inr 4) (fun s ↦ s.2.2.2.1.getD false)
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 11)))
      (.load (fun _ ↦ v₀) .halt))

private def mapVerLoopStk {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep)
    (s₁ s₂ : List (Option αΓ)) (s₃ s₄ : List Bool)
    (s₅ s₆ : List (Mstep.tm.Γ Mstep.tm.k₀)) : ∀ k : MapVerK Mstep, List (MapVerΓ αΓ Mstep k)
  | .inl _ => []
  | .inr 0 => [] | .inr 1 => s₁ | .inr 2 => s₂
  | .inr 3 => s₃ | .inr 4 => s₄ | .inr 5 => s₅ | .inr 6 => s₆

private def mapVerMkLoopCfg {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep)
    (l : Option (MapVerΛ Mstep)) (s₁ s₂ : List (Option αΓ)) (s₃ s₄ : List Bool)
    (s₅ s₆ : List (Mstep.tm.Γ Mstep.tm.k₀)) :
    Turing.TM2.Cfg (MapVerΓ αΓ Mstep) (MapVerΛ Mstep) (MapVerσ αΓ Mstep) :=
  ⟨l, mapVerV₀ Mstep, mapVerLoopStk Mstep s₁ s₂ s₃ s₄ s₅ s₆⟩

private lemma mapVer_h0 {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    ∀ (u₀ : List (Option αΓ ⊕ Bool)) (s₁ : List (Option αΓ)) (s₃ : List Bool),
      ∃ s ≤ u₀.length + 1,
        (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
          (some ⟨some (.inr 0), mapVerV₀ Mstep,
            Function.update (Function.update (Function.update (fun _ ↦ []) (.inr 0) u₀)
              (.inr 1) s₁) (.inr 3) s₃⟩) =
          some (mapVerMkLoopCfg Mstep (some (.inr 1))
            ((u₀.filterMap Sum.getLeft?).reverse ++ s₁) []
            ((u₀.filterMap Sum.getRight?).reverse ++ s₃) [] [] []) := by
  let _ := Mstep.tm.kDecidableEq
  intro u₀; induction u₀ with
  | nil =>
    intro s₁ s₃; refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
  | cons c cs ih =>
    intro s₁ s₃; rw [List.length_cons, Nat.add_right_comm]
    rcases c with a | b
    · simp only [List.filterMap_cons, Sum.getLeft?_inl, List.reverse_cons, List.append_assoc,
        List.singleton_append, Sum.getRight?_inl]
      refine tm2_exists_iterate_step ?_ (ih (a :: s₁) s₃)
      exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
    · simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      refine tm2_exists_iterate_step ?_ (ih s₁ (b :: s₃))
      exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl

private lemma mapVer_h1 {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    ∀ (s₁ s₂ : List (Option αΓ)) (s₃ : List Bool),
      ∃ s ≤ s₁.length + 1,
        (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
          (some (mapVerMkLoopCfg Mstep (some (.inr 1)) s₁ s₂ s₃ [] [] [])) =
          some (mapVerMkLoopCfg Mstep (some (.inr 2)) [] (s₁.reverse ++ s₂) s₃ [] [] []) := by
  let _ := Mstep.tm.kDecidableEq
  intro s₁; induction s₁ with
  | nil =>
    intro s₂ s₃; refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
  | cons a as ih =>
    intro s₂ s₃; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    refine tm2_exists_iterate_step ?_ (ih (a :: s₂) s₃)
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl

private lemma mapVer_h2 {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    ∀ (s₃ s₄ : List Bool) (s₂ : List (Option αΓ)),
      ∃ s ≤ s₃.length + 1,
        (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
          (some (mapVerMkLoopCfg Mstep (some (.inr 2)) [] s₂ s₃ s₄ [] [])) =
          some (mapVerMkLoopCfg Mstep (some (.inr 3)) [] s₂ [] (s₃.reverse ++ s₄) [] []) := by
  let _ := Mstep.tm.kDecidableEq
  intro s₃; induction s₃ with
  | nil =>
    intro s₄ s₂; refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
  | cons b bs ih =>
    intro s₄ s₂; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    refine tm2_exists_iterate_step ?_ (ih (b :: s₄) s₂)
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl

private lemma mapVer_h4 {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    ∀ (u : List αΓ) (rest₂ : List (Option αΓ)) (acc w_rem : List Bool)
      (s₅ : List (Mstep.tm.Γ Mstep.tm.k₀)),
      ∃ s ≤ u.length + 2,
        (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
          (some (mapVerMkLoopCfg Mstep (some (.inr 4)) [] (u.map some ++ [none] ++ rest₂)
            acc w_rem s₅ [])) =
          some (mapVerMkLoopCfg Mstep (some (.inr 5)) [] rest₂ acc w_rem
            ((u.map (Mstep.inputAlphabet.symm ∘ Sum.inl)).reverse ++ s₅) []) := by
  let _ := Mstep.tm.kDecidableEq
  intro u; induction u with
  | nil =>
    intro rest₂ acc w_rem s₅; refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
  | cons a as ih =>
    intro rest₂ acc w_rem s₅
    rw [List.length_cons, Nat.add_right_comm]
    have hrev : (List.map (⇑Mstep.inputAlphabet.symm ∘ Sum.inl) (a :: as)).reverse ++ s₅ =
        (List.map (⇑Mstep.inputAlphabet.symm ∘ Sum.inl) as).reverse ++
          (Mstep.inputAlphabet.symm (.inl a) :: s₅) := by
      simp [Function.comp_def]
    rw [hrev, List.map_cons, List.cons_append, List.cons_append]
    refine tm2_exists_iterate_step ?_ (ih rest₂ acc w_rem (Mstep.inputAlphabet.symm (.inl a) :: s₅))
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl

private lemma mapVer_h56 {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    ∀ (n : ℕ) (w_rem : List Bool) (_hn : w_rem.length ≤ n)
      (rest₂ : List (Option αΓ)) (acc : List Bool) (s₅ s₆ : List (Mstep.tm.Γ Mstep.tm.k₀)),
      ∃ s ≤ w_rem.length + 1,
        (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
          (some (mapVerMkLoopCfg Mstep (some (.inr 5)) [] rest₂ acc w_rem s₅ s₆)) =
          some (mapVerMkLoopCfg Mstep (some (.inr 7)) [] rest₂ acc (dropSlot 0 w_rem) s₅
            (((extractSlot 0 w_rem).map (Mstep.inputAlphabet.symm ∘ Sum.inr)).reverse ++ s₆)) := by
  let _ := Mstep.tm.kDecidableEq
  intro n; induction n with
  | zero =>
    intro w_rem hw rest₂ acc s₅ s₆
    have hnil : w_rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    subst hnil; refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by
      fin_cases j <;> simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
        dropSlot_zero_nil, extractSlot_zero_nil]
  | succ n ih =>
    intro w_rem hw rest₂ acc s₅ s₆
    cases w_rem with
    | nil =>
      refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by
        fin_cases j <;> simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
          dropSlot_zero_nil, extractSlot_zero_nil]
    | cons b₀ rest₀ =>
      cases b₀
      · refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by
          fin_cases j <;> simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
            dropSlot_zero_cons_false, extractSlot_zero_cons_false]
      · cases rest₀ with
        | nil =>
          have hs1 : Turing.TM2.step (mapVerProg Mstep)
              (mapVerMkLoopCfg Mstep (some (.inr 5)) [] rest₂ acc [true] s₅ s₆) =
              some (mapVerMkLoopCfg Mstep (some (.inr 6)) [] rest₂ acc [] s₅ s₆) :=
            tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
          have hs2 : Turing.TM2.step (mapVerProg Mstep)
              (mapVerMkLoopCfg Mstep (some (.inr 6)) [] rest₂ acc [] s₅ s₆) =
              some (mapVerMkLoopCfg Mstep (some (.inr 7)) [] rest₂ acc [] s₅ s₆) :=
            tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
          rcases tm2_exists_iterate_step hs1
            (tm2_exists_iterate_step hs2 ⟨0, le_rfl, rfl⟩) with ⟨s, hs, hev⟩
          refine ⟨s, hs.trans (by simp), ?_⟩
          simpa using hev
        | cons b₁ rest₁ =>
          have hs1 : Turing.TM2.step (mapVerProg Mstep)
              (mapVerMkLoopCfg Mstep (some (.inr 5)) [] rest₂ acc (true :: b₁ :: rest₁) s₅ s₆) =
              some (mapVerMkLoopCfg Mstep (some (.inr 6)) [] rest₂ acc (b₁ :: rest₁) s₅ s₆) :=
            tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
          have hs2 : Turing.TM2.step (mapVerProg Mstep)
              (mapVerMkLoopCfg Mstep (some (.inr 6)) [] rest₂ acc (b₁ :: rest₁) s₅ s₆) =
              some (mapVerMkLoopCfg Mstep (some (.inr 5)) [] rest₂ acc rest₁ s₅
                (Mstep.inputAlphabet.symm (.inr b₁) :: s₆)) :=
            tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
          have hrec := ih rest₁ (by simp at hw; omega) rest₂ acc s₅
            (Mstep.inputAlphabet.symm (.inr b₁) :: s₆)
          rcases tm2_exists_iterate_step hs1 (tm2_exists_iterate_step hs2 hrec) with ⟨s, hs, hev⟩
          refine ⟨s, hs.trans (by simp), ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using hev

private lemma mapVer_h7 {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    ∀ (s₆ : List (Mstep.tm.Γ Mstep.tm.k₀)) (rest₂ : List (Option αΓ))
      (acc w_rem : List Bool) (s₅ inK : List (Mstep.tm.Γ Mstep.tm.k₀)),
      ∃ s ≤ s₆.length + 1,
        (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
          (some ⟨some (.inr 7), mapVerV₀ Mstep,
            Function.update (mapVerLoopStk Mstep [] rest₂ acc w_rem s₅ s₆)
              (.inl Mstep.tm.k₀) inK⟩) =
          some ⟨some (.inr 8), mapVerV₀ Mstep,
            Function.update (mapVerLoopStk Mstep [] rest₂ acc w_rem s₅ [])
              (.inl Mstep.tm.k₀) (s₆.reverse ++ inK)⟩ := by
  let _ := Mstep.tm.kDecidableEq
  intro s₆; induction s₆ with
  | nil =>
    intro rest₂ acc w_rem s₅ inK; refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact tm2_cfg_ext7 rfl rfl
      (fun k ↦ by simp [mapVerProg, Turing.TM2.stepAux, mapVerLoopStk])
      fun j ↦ by fin_cases j <;> simp [mapVerProg, Turing.TM2.stepAux, mapVerLoopStk,
        Function.update_of_ne]
  | cons u us ih =>
    intro rest₂ acc w_rem s₅ inK
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    refine tm2_exists_iterate_step ?_ (ih rest₂ acc w_rem s₅ (u :: inK))
    exact tm2_cfg_ext7 rfl rfl
      (fun k ↦ by
        simp only [mapVerProg, Turing.TM2.stepAux, Function.update_of_ne Sum.inr_ne_inl,
          mapVerLoopStk, List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
        by_cases hk : k = Mstep.tm.k₀
        · subst hk; simp
        · simp [Function.update_of_ne, hk, mapVerLoopStk])
      fun j ↦ by fin_cases j <;>
        simp [mapVerProg, Turing.TM2.stepAux, Function.update_of_ne, mapVerLoopStk]

private lemma mapVer_h8 {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    ∀ (s₅ : List (Mstep.tm.Γ Mstep.tm.k₀)) (rest₂ : List (Option αΓ))
      (acc w_rem : List Bool) (inK : List (Mstep.tm.Γ Mstep.tm.k₀)),
      ∃ s ≤ s₅.length + 1,
        (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
          (some ⟨some (.inr 8), mapVerV₀ Mstep,
            Function.update (mapVerLoopStk Mstep [] rest₂ acc w_rem s₅ [])
              (.inl Mstep.tm.k₀) inK⟩) =
          some ⟨some (.inl Mstep.tm.main), mapVerV₀ Mstep,
            Function.update (mapVerLoopStk Mstep [] rest₂ acc w_rem [] [])
              (.inl Mstep.tm.k₀) (s₅.reverse ++ inK)⟩ := by
  let _ := Mstep.tm.kDecidableEq
  intro s₅; induction s₅ with
  | nil =>
    intro rest₂ acc w_rem inK; refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact tm2_cfg_ext7 rfl rfl
      (fun k ↦ by simp [mapVerProg, Turing.TM2.stepAux, mapVerLoopStk])
      fun j ↦ by fin_cases j <;> simp [mapVerProg, Turing.TM2.stepAux, mapVerLoopStk,
        Function.update_of_ne]
  | cons u us ih =>
    intro rest₂ acc w_rem inK
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    refine tm2_exists_iterate_step ?_ (ih rest₂ acc w_rem (u :: inK))
    exact tm2_cfg_ext7 rfl rfl
      (fun k ↦ by
        simp only [mapVerProg, Turing.TM2.stepAux, Function.update_of_ne Sum.inr_ne_inl,
          mapVerLoopStk, List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
        by_cases hk : k = Mstep.tm.k₀
        · subst hk; simp
        · simp [Function.update_of_ne, hk, mapVerLoopStk])
      fun j ↦ by fin_cases j <;>
        simp [mapVerProg, Turing.TM2.stepAux, Function.update_of_ne, mapVerLoopStk]

private lemma mapVer_h10 {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    ∀ (w_rem acc : List Bool), ∃ s ≤ w_rem.length + 1,
      (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
        (some (mapVerMkLoopCfg Mstep (some (.inr 10)) [] [] acc w_rem [] [])) =
        some (mapVerMkLoopCfg Mstep (some (.inr 11)) [] [] acc [] [] []) := by
  let _ := Mstep.tm.kDecidableEq
  intro w_rem; induction w_rem with
  | nil =>
    intro acc; refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
  | cons _ _ ih =>
    intro acc; rw [List.length_cons, Nat.add_right_comm]
    refine tm2_exists_iterate_step ?_ (ih acc)
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl

private lemma mapVer_h11 {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    ∀ (acc out : List Bool), ∃ s ≤ acc.length + 1,
      (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
        (some (mapVerMkLoopCfg Mstep (some (.inr 11)) [] [] acc out [] [])) =
        some (mapVerMkLoopCfg Mstep none [] [] [] (acc.reverse ++ out) [] []) := by
  let _ := Mstep.tm.kDecidableEq
  intro acc; induction acc with
  | nil =>
    intro out; refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
  | cons b bs ih =>
    intro out; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    refine tm2_exists_iterate_step ?_ (ih (b :: out))
    exact tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl

private lemma mapVer_hloop {α αΓ : Type} {ea : α → List αΓ} {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) (N : ℕ) :
    ∀ (xs' : List α) (w_rem acc : List Bool),
      (encodeFramedList ea xs').length + w_rem.length + acc.length ≤ N →
      ∃ s ≤ xs'.length * (2 * N + Mstep.time.eval N + 10) + w_rem.length + acc.length + 3,
        (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
          (some (mapVerMkLoopCfg Mstep (some (.inr 3)) [] (encodeFramedList ea xs') acc w_rem []
            [])) =
          some (mapVerMkLoopCfg Mstep none [] [] [] (acc.reverse ++ mapVerOut Vstep xs' w_rem) []
            []) := by
  let _ := Mstep.tm.kDecidableEq
  intro xs'; induction xs' with
  | nil =>
    intro w_rem acc _
    have hs3 : Turing.TM2.step (mapVerProg Mstep)
        (mapVerMkLoopCfg Mstep (some (.inr 3)) [] [] acc w_rem [] []) =
        some (mapVerMkLoopCfg Mstep (some (.inr 10)) [] [] acc w_rem [] []) :=
      tm2_cfg_ext7 rfl rfl (fun _ ↦ rfl) fun j ↦ by fin_cases j <;> rfl
    rcases tm2_exists_iterate_step hs3
      (tm2_exists_iterate_trans (mapVer_h10 Mstep w_rem acc)
        (mapVer_h11 Mstep acc [])) with ⟨s, hs, hev⟩
    refine ⟨s, hs.trans (by simp; omega), ?_⟩
    simpa [encodeFramedList, mapVerOut] using hev
  | cons x xs'' ih =>
    intro w_rem acc hN
    have h34 : Turing.TM2.step (mapVerProg Mstep)
        (mapVerMkLoopCfg Mstep (some (.inr 3)) [] (encodeFramedList ea (x :: xs'')) acc w_rem []
          []) =
        some (mapVerMkLoopCfg Mstep (some (.inr 4)) []
          ((ea x).map some ++ [none] ++ encodeFramedList ea xs'') acc w_rem [] []) := by
      cases h_ea : ea x with
      | nil =>
        exact tm2_cfg_ext7
          (by simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
            encodeFramedList, h_ea])
          (by simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
            encodeFramedList, h_ea])
          (fun _ ↦ by simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
            encodeFramedList, h_ea])
          (fun j ↦ by fin_cases j <;>
            simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
              encodeFramedList, h_ea])
      | cons _ _ =>
        exact tm2_cfg_ext7
          (by simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
            encodeFramedList, h_ea])
          (by simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
            encodeFramedList, h_ea])
          (fun _ ↦ by simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
            encodeFramedList, h_ea])
          (fun j ↦ by fin_cases j <;>
            simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerLoopStk,
              encodeFramedList, h_ea])
    have p4 := mapVer_h4 Mstep (ea x) (encodeFramedList ea xs'') acc w_rem []
    have p56 := mapVer_h56 Mstep w_rem.length w_rem le_rfl (encodeFramedList ea xs'') acc
      (((ea x).map (Mstep.inputAlphabet.symm ∘ Sum.inl)).reverse) []
    have p7 := mapVer_h7 Mstep
      (((extractSlot 0 w_rem).map (Mstep.inputAlphabet.symm ∘ Sum.inr)).reverse)
      (encodeFramedList ea xs'') acc (dropSlot 0 w_rem)
      (((ea x).map (Mstep.inputAlphabet.symm ∘ Sum.inl)).reverse) []
    have p8 := mapVer_h8 Mstep (((ea x).map (Mstep.inputAlphabet.symm ∘ Sum.inl)).reverse)
      (encodeFramedList ea xs'') acc (dropSlot 0 w_rem)
      ((((extractSlot 0 w_rem).map (Mstep.inputAlphabet.symm ∘ Sum.inr)).reverse).reverse)
    let inM := (encodeProdList ea id (x, extractSlot 0 w_rem)).map Mstep.inputAlphabet.symm
    have hinM : (((ea x).map (Mstep.inputAlphabet.symm ∘ Sum.inl)).reverse).reverse ++
        (((extractSlot 0 w_rem).map (Mstep.inputAlphabet.symm ∘ Sum.inr)).reverse).reverse =
        inM := by
      simp [inM, encodeProdList_apply, List.map_map]
    let mkStkM : (∀ k, List (Mstep.tm.Γ k)) → ∀ k', List (MapVerΓ αΓ Mstep k') := fun S ↦ fun
      | .inl k => S k
      | .inr 0 => [] | .inr 1 => [] | .inr 2 => encodeFramedList ea xs''
      | .inr 3 => acc | .inr 4 => dropSlot 0 w_rem | .inr 5 => [] | .inr 6 => []
    have houtM := Mstep.outputsFun (x, extractSlot 0 w_rem)
    have hlift : ∃ s ≤ Mstep.time.eval (encodeProdList ea id (x, extractSlot 0 w_rem)).length,
        (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
          (some ⟨some (.inl Mstep.tm.main), mapVerV₀ Mstep,
            Function.update
              (mapVerLoopStk Mstep [] (encodeFramedList ea xs'') acc (dropSlot 0 w_rem) [] [])
              (.inl Mstep.tm.k₀) inM⟩) =
          some ⟨some (.inr 9), mapVerV₀ Mstep,
            Function.update
              (mapVerLoopStk Mstep [] (encodeFramedList ea xs'') acc (dropSlot 0 w_rem) [] [])
              (.inl Mstep.tm.k₁)
              [Mstep.outputAlphabet.symm (Vstep (x, extractSlot 0 w_rem))]⟩ := by
      refine ⟨houtM.steps, houtM.steps_le_m, ?_⟩
      let cInit : Turing.TM2.Cfg (fun k ↦ MapVerΓ αΓ Mstep (.inl k)) Mstep.tm.Λ Mstep.tm.σ :=
        Turing.initList Mstep.tm inM
      let cHalt : Turing.TM2.Cfg (fun k ↦ MapVerΓ αΓ Mstep (.inl k)) Mstep.tm.Λ Mstep.tm.σ :=
        Turing.haltList Mstep.tm
          ((encodeBool (Vstep (x, extractSlot 0 w_rem))).map Mstep.outputAlphabet.symm)
      have hc0 : (⟨some (.inl Mstep.tm.main), mapVerV₀ Mstep,
            Function.update
              (mapVerLoopStk Mstep [] (encodeFramedList ea xs'') acc (dropSlot 0 w_rem) [] [])
              (.inl Mstep.tm.k₀) inM⟩ :
            Turing.TM2.Cfg (MapVerΓ αΓ Mstep) (MapVerΛ Mstep) (MapVerσ αΓ Mstep)) =
          tm2_liftCfg Sum.inl Sum.inl (some (.inr 9))
            (fun v ↦ (v, none, none, none, none, none)) mkStkM cInit :=
        tm2_cfg_ext rfl rfl fun k ↦ by
          rcases k with k | j
          · simp only [cInit, tm2_liftCfg, mkStkM, Turing.initList]
            by_cases hk : k = Mstep.tm.k₀
            · subst hk; simp
            · simp [Function.update_of_ne, mapVerLoopStk, hk]
          · fin_cases j <;>
              (dsimp only [tm2_liftCfg]; rw [Function.update_of_ne (by simp)];
                simp [mapVerLoopStk, mkStkM])
      have hc1 : (⟨some (.inr 9), mapVerV₀ Mstep,
            Function.update
              (mapVerLoopStk Mstep [] (encodeFramedList ea xs'') acc (dropSlot 0 w_rem) [] [])
              (.inl Mstep.tm.k₁)
              [Mstep.outputAlphabet.symm (Vstep (x, extractSlot 0 w_rem))]⟩ :
            Turing.TM2.Cfg (MapVerΓ αΓ Mstep) (MapVerΛ Mstep) (MapVerσ αΓ Mstep)) =
          tm2_liftCfg Sum.inl Sum.inl (some (.inr 9))
            (fun v ↦ (v, none, none, none, none, none)) mkStkM cHalt :=
        tm2_cfg_ext rfl rfl fun k ↦ by
          rcases k with k | j
          · simp only [cHalt, tm2_liftCfg, mkStkM, Turing.haltList, encodeBool]
            by_cases hk : k = Mstep.tm.k₁
            · subst hk; simp
            · simp [Function.update_of_ne, mapVerLoopStk, hk]
          · fin_cases j <;>
              (dsimp only [tm2_liftCfg]; rw [Function.update_of_ne (by simp)];
                simp [mapVerLoopStk, mkStkM])
      rw [hc0, hc1]
      have hevM : (flip bind (Turing.TM2.step Mstep.tm.m))^[houtM.steps] (some cInit) =
          some cHalt := houtM.evals_in_steps
      exact tm2_iterate_liftStmt Sum.inl Sum.inl (some (.inr 9))
        (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, none, none, none, none, none))
        (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStkM (fun _ _ ↦ rfl)
        (fun S k u ↦ funext fun k' ↦ by
          rcases k' with k' | j
          · by_cases hk : k' = k
            · subst hk; simp [mkStkM]
            · simp [mkStkM, hk]
          · fin_cases j <;> rfl)
        Mstep.tm.m (mapVerProg Mstep) (fun _ ↦ rfl) houtM.steps hevM
    have h9 : Turing.TM2.step (mapVerProg Mstep)
        (⟨some (.inr 9), mapVerV₀ Mstep,
          Function.update
            (mapVerLoopStk Mstep [] (encodeFramedList ea xs'') acc (dropSlot 0 w_rem) [] [])
            (.inl Mstep.tm.k₁)
            [Mstep.outputAlphabet.symm (Vstep (x, extractSlot 0 w_rem))]⟩ :
          Turing.TM2.Cfg (MapVerΓ αΓ Mstep) (MapVerΛ Mstep) (MapVerσ αΓ Mstep)) =
        some (mapVerMkLoopCfg Mstep (some (.inr 3)) [] (encodeFramedList ea xs'')
          (Vstep (x, extractSlot 0 w_rem) :: acc) (dropSlot 0 w_rem) [] []) :=
      tm2_cfg_ext7
        (by simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerV₀,
          Function.update_self])
        (by simp [mapVerProg, Turing.TM2.stepAux, mapVerMkLoopCfg, mapVerV₀,
          Function.update_self])
        (fun k ↦ by
          simp only [mapVerProg, Turing.TM2.stepAux, Function.update_of_ne Sum.inr_ne_inl,
            Function.update_self, List.head?_cons, Option.isSome_some, Bool.cond_true,
            mapVerLoopStk, mapVerMkLoopCfg]
          by_cases hk : k = Mstep.tm.k₁
          · subst hk; simp [Function.update_of_ne]
          · simp [Function.update_of_ne, mapVerLoopStk, hk])
        (fun j ↦ by fin_cases j <;>
          simp [mapVerProg, Turing.TM2.stepAux, Function.update_of_ne, mapVerLoopStk,
            mapVerMkLoopCfg])
    have hdrop_len : (dropSlot 0 w_rem).length ≤ w_rem.length := length_dropSlot_zero_le w_rem
    have hext_len : (extractSlot 0 w_rem).length ≤ w_rem.length := length_extractSlot_le 0 w_rem
    have hx_len : (encodeFramedList ea (x :: xs'')).length =
        (ea x).length + 1 + (encodeFramedList ea xs'').length := by
      rw [length_encodeFramedList, length_encodeFramedList]
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have hN' : (encodeFramedList ea xs'').length + (dropSlot 0 w_rem).length +
        (Vstep (x, extractSlot 0 w_rem) :: acc).length ≤ N := by
      simp only [List.length_cons] at hN ⊢; omega
    have hrec := ih (dropSlot 0 w_rem) (Vstep (x, extractSlot 0 w_rem) :: acc) hN'
    have hp7_eq : ∀ s₅' s₆',
        Function.update
          (mapVerLoopStk Mstep [] (encodeFramedList ea xs'') acc (dropSlot 0 w_rem) s₅' s₆')
          (.inl Mstep.tm.k₀) [] =
        mapVerLoopStk Mstep [] (encodeFramedList ea xs'') acc (dropSlot 0 w_rem) s₅' s₆' :=
      fun s₅' s₆' ↦ funext fun
        | .inl _ => by simp [mapVerLoopStk]
        | .inr j => by fin_cases j <;> rfl
    simp only [List.append_nil] at p4 p56 p7
    rw [hp7_eq] at p7
    rw [hinM] at p8
    have hcomb := tm2_exists_iterate_step h34
      (tm2_exists_iterate_trans p4
        (tm2_exists_iterate_trans p56
          (tm2_exists_iterate_trans p7
            (tm2_exists_iterate_trans p8
              (tm2_exists_iterate_trans hlift (tm2_exists_iterate_step h9 hrec))))))
    rcases hcomb with ⟨s, hs, hev⟩
    have hlen_in : (encodeProdList ea id (x, extractSlot 0 w_rem)).length ≤ N := by
      simp only [length_encodeProdList, id_eq]; omega
    have hpoly_le : Mstep.time.eval (encodeProdList ea id (x, extractSlot 0 w_rem)).length ≤
        Mstep.time.eval N := Mstep.time.monotone_eval_nat hlen_in
    refine ⟨s, hs.trans ?_, ?_⟩
    · rw [show (x :: xs'').length = xs''.length + 1 from rfl, Nat.add_mul, one_mul]
      simp only [List.length_map, List.length_reverse, List.length_cons] at hs ⊢
      omega
    · simpa [mapVerOut, List.reverse_cons, List.append_assoc] using hev

end MapVer

private noncomputable def mapVerifierComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) {Vstep : α × List Bool → Bool}
    (Mstep : Turing.TM2ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep) :
    Turing.TM2ComputableInPolyTime (encodeProdList (encodeFramedList ea) id)
      (id : List Bool → List Bool) (fun p ↦ mapVerOut Vstep p.1 p.2) := by
  let _ := Mstep.tm.kDecidableEq
  let _ := Mstep.tm.kFin
  let _ := Mstep.tm.ΛFin
  let _ := Mstep.tm.σFin
  let _ := Mstep.tm.Γk₀Fin
  let _ : Fintype (Mstep.tm.Γ Mstep.tm.k₁) := Fintype.ofEquiv Bool Mstep.outputAlphabet.symm
  let pTime : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 3) * (Polynomial.C 3 * Polynomial.X + Mstep.time + Polynomial.C 12)
  let instΓk₀ : Fintype (MapVerΓ αΓ Mstep (.inr 0)) :=
    inferInstanceAs (Fintype (Option αΓ ⊕ Bool))
  refine
    { tm := { K := MapVerK Mstep, k₀ := .inr 0, k₁ := .inr 4, Γ := MapVerΓ αΓ Mstep,
              Λ := MapVerΛ Mstep, main := .inr 0, σ := MapVerσ αΓ Mstep,
              initialState := mapVerV₀ Mstep, Γk₀Fin := instΓk₀, m := mapVerProg Mstep }
      inputAlphabet := Equiv.refl (Option αΓ ⊕ Bool)
      outputAlphabet := Equiv.refl Bool
      time := pTime
      outputsFun := fun ⟨xs, w⟩ ↦ ?_ }
  let encIn := encodeProdList (encodeFramedList ea) id (xs, w)
  let N := encIn.length
  have hmi : encIn.map (Equiv.refl (Option αΓ ⊕ Bool)).invFun = encIn := List.map_id encIn
  have hmo : (mapVerOut Vstep xs w).map (Equiv.refl Bool).invFun = mapVerOut Vstep xs w :=
    List.map_id _
  dsimp only [id_eq]; rw [hmi, hmo]
  have hp0 := mapVer_h0 Mstep encIn [] []
  have hp1 := mapVer_h1 Mstep (encodeFramedList ea xs).reverse [] w.reverse
  have hp2 := mapVer_h2 Mstep w.reverse [] (encodeFramedList ea xs)
  have hfltL : encIn.filterMap Sum.getLeft? = encodeFramedList ea xs := by
    simp [encIn, encodeProdList_apply, Function.comp_def]
  have hfltR : encIn.filterMap Sum.getRight? = w := by
    simp [encIn, encodeProdList_apply, Function.comp_def]
  rw [hfltL, hfltR] at hp0
  simp only [List.append_nil] at hp0
  rw [List.reverse_reverse, List.append_nil] at hp1
  rw [List.reverse_reverse, List.append_nil] at hp2
  have hN_init : (encodeFramedList ea xs).length + w.length + ([] : List Bool).length ≤ N := by
    simp [N, encIn, length_encodeProdList]
  have hlp := mapVer_hloop Mstep N xs w [] hN_init
  have htot := tm2_exists_iterate_trans (tm2_exists_iterate_trans hp0 hp1)
    (tm2_exists_iterate_trans hp2 hlp)
  have hlen_xs : xs.length ≤ N :=
    (length_le_encodeFramedList ea xs).trans (by simp [N, encIn, length_encodeProdList])
  have hlen_w : w.length ≤ N := by simp [N, encIn, length_encodeProdList]
  have hlen_enc : (encodeFramedList ea xs).length ≤ N := by
    simp [N, encIn, length_encodeProdList]
  have hfinal : ∃ s ≤ pTime.eval N,
      (flip bind (Turing.TM2.step (mapVerProg Mstep)))^[s]
        (some ⟨some (.inr 0), mapVerV₀ Mstep, Function.update (fun _ ↦ []) (.inr 0) encIn⟩) =
        some (mapVerMkLoopCfg Mstep none [] [] [] (mapVerOut Vstep xs w) [] []) := by
    rcases htot with ⟨s, hs, hev⟩
    have hc0_eq : (⟨some (.inr 0), mapVerV₀ Mstep,
          Function.update (Function.update (Function.update (fun _ ↦ []) (.inr 0) encIn)
            (.inr 1) []) (.inr 3) []⟩ :
          Turing.TM2.Cfg (MapVerΓ αΓ Mstep) (MapVerΛ Mstep) (MapVerσ αΓ Mstep)) =
        ⟨some (.inr 0), mapVerV₀ Mstep, Function.update (fun _ ↦ []) (.inr 0) encIn⟩ :=
      tm2_cfg_ext rfl rfl fun k ↦ by rcases k with k | j <;> [rfl; fin_cases j <;> rfl]
    rw [hc0_eq] at hev
    simp only [List.length_reverse, List.length_nil] at hs
    have hmul : xs.length * (2 * N + Mstep.time.eval N + 10) ≤
        N * (2 * N + Mstep.time.eval N + 10) :=
      Nat.mul_le_mul_right _ hlen_xs
    refine ⟨s, hs.trans ?_, by simpa using hev⟩
    simp only [pTime, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    nlinarith
  exact tm2_outputsInTimeOfExists (.inr 0 : MapVerK Mstep) (.inr 4 : MapVerK Mstep)
    (MapVerΓ αΓ Mstep) (MapVerΛ Mstep) (.inr 0) (MapVerσ αΓ Mstep) (mapVerV₀ Mstep)
    (mapVerProg Mstep) encIn (mapVerOut Vstep xs w) (pTime.eval N)
    ⟨some (.inr 0), mapVerV₀ Mstep, Function.update (fun _ ↦ []) (.inr 0) encIn⟩
    (mapVerMkLoopCfg Mstep none [] [] [] (mapVerOut Vstep xs w) [] [])
    ⟨rfl, rfl, rfl, fun k hk ↦ by
      rcases k with k | j <;> [rfl; fin_cases j <;> first | exact (hk rfl).elim | rfl]⟩
    ⟨rfl, rfl, rfl, fun k hk ↦ by
      rcases k with k | j <;> [rfl; fin_cases j <;> first | exact (hk rfl).elim | rfl]⟩
    hfinal

/-- **NP closure under variable-arity monotone polynomial-time combiners**: if `L ∈ InNP ea` and
`C : List Bool → Bool` is coordinatewise monotone and computable in polynomial time under
`id : List Bool → List Bool`, then `combineListLang C L ∈ InNP (encodeFramedList ea)`. -/
theorem InNP.combineListLang {α αΓ : Type} {ea : α → List αΓ}
    {C : List Bool → Bool} (hC_mono : IsCoordMonotone C)
    (hC_poly : ComputableInPolyTime (id : List Bool → List Bool) encodeBool C)
    {L : Set α} (hL : InNP ea L) :
    InNP (encodeFramedList ea) (combineListLang C L) := by
  have : Finite αΓ := finite_alphaGamma_of_inNP hL
  let _ : Fintype αΓ := Fintype.ofFinite αΓ
  rcases inNP_iff.mp hL with ⟨q, V, hV_poly, hV_spec⟩
  let Vstep : α × List Bool → Bool :=
    fun p ↦ decide (p.2.length ≤ q.eval (ea p.1).length) && V p
  have hVstep_poly : ComputableInPolyTime (encodeProdList ea id) encodeBool Vstep :=
    ((computableInPolyTime_iff.mpr ⟨Turing.witnessBoundComputableInPolyTime ea q⟩).prodMk
      hV_poly).comp (computableInPolyTime_iff.mpr ⟨Turing.andComputableInPolyTime⟩)
  rcases computableInPolyTime_iff.mp hVstep_poly with ⟨Mstep⟩
  have hmap : ComputableInPolyTime (encodeProdList (encodeFramedList ea) id)
      (id : List Bool → List Bool) (fun p ↦ mapVerOut Vstep p.1 p.2) :=
    computableInPolyTime_iff.mpr ⟨mapVerifierComputableInPolyTime ea Mstep⟩
  refine inNP_iff.mpr ⟨Polynomial.C 2 * Polynomial.X * q + Polynomial.X,
    fun p ↦ C (mapVerOut Vstep p.1 p.2), hmap.comp hC_poly, fun xs ↦ ?_⟩
  classical
  constructor
  · intro hxs
    rw [mem_combineListLang_iff] at hxs
    have hex : ∀ i : Fin xs.length, ∃ u : List Bool, u.length ≤ q.eval (ea xs[i.val]).length ∧
        Vstep (xs[i.val], u) = decide (xs[i.val] ∈ L) := fun i ↦ by
      by_cases hi : xs[i.val] ∈ L
      · rcases (hV_spec xs[i.val]).mp hi with ⟨u, hu_len, hu_V⟩
        refine ⟨u, hu_len, ?_⟩
        dsimp only [Vstep]; simp [hi, hu_len, hu_V]
      · refine ⟨[], Nat.zero_le _, ?_⟩
        have hfalse : V (xs[i.val], []) = false := by
          by_contra hne
          have ht : V (xs[i.val], []) = true := Bool.eq_true_of_not_eq_false hne
          exact hi ((hV_spec xs[i.val]).mpr ⟨[], Nat.zero_le _, ht⟩)
        dsimp only [Vstep]; simp [hi, hfalse]
    choose u hu_len hu_eq using hex
    let ls : List (List Bool) := (List.finRange xs.length).map u
    let w : List Bool := encodeBitsList ls
    have hw_len : w.length ≤
        (Polynomial.C 2 * Polynomial.X * q + Polynomial.X).eval
          (encodeFramedList ea xs).length := by
      have hsum_map : (ls.map List.length).sum = ∑ i : Fin xs.length, (u i).length := by
        simp only [ls, List.map_map, Function.comp_def]
        have hsum : ((List.finRange xs.length).map fun i ↦ (u i).length).sum =
            (List.ofFn fun i : Fin xs.length ↦ (u i).length).sum := by
          congr 1; exact List.ofFn_eq_map.symm
        rw [hsum, List.sum_ofFn]
      have hle_sum : ∑ i : Fin xs.length, (u i).length ≤
          xs.length * q.eval (encodeFramedList ea xs).length := by
        calc ∑ i : Fin xs.length, (u i).length
            ≤ ∑ _i : Fin xs.length, q.eval (encodeFramedList ea xs).length := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact (hu_len i).trans (q.monotone_eval_nat
                (length_elem_le_encodeFramedList ea xs (List.getElem_mem i.isLt)))
          _ = xs.length * q.eval (encodeFramedList ea xs).length := by simp
      have hxs_le := length_le_encodeFramedList ea xs
      have hls_len : ls.length = xs.length := by simp [ls]
      rw [show w = encodeBitsList ls from rfl, length_encodeBitsList, hsum_map, hls_len]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
    have hmap_eq : mapVerOut Vstep xs w = xs.map fun x ↦ decide (x ∈ L) := by
      rw [show w = encodeBitsList ls from rfl, mapVerOut_eq_encodeBitsList]
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      have hj_xs : j < xs.length := by simpa using hj₁
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, ls,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simpa [ls] using hj_xs)]
      simpa using hu_eq ⟨j, hj_xs⟩
    refine ⟨w, hw_len, ?_⟩
    dsimp only; rw [hmap_eq, hxs]
  · rintro ⟨w, _, hVc⟩
    rw [mem_combineListLang_iff]
    change C (mapVerOut Vstep xs w) = true at hVc
    refine isCoordMonotone_iff.mp hC_mono (mapVerOut Vstep xs w) (xs.map fun x ↦ decide (x ∈ L))
      (by simp [mapVerOut_length]) (fun i hi ↦ ?_) |> fun hle ↦ by
      rw [hVc] at hle
      cases hC_val : C (xs.map fun x ↦ decide (x ∈ L))
      · simp only [hC_val] at hle; exact absurd hle (by decide)
      · rfl
    have hi_xs : i < xs.length := by simpa [mapVerOut_length] using hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by simp [hi_xs] : i < (xs.map fun x ↦ decide (x ∈ L)).length),
      Option.getD_some, mapVerOut_getElem Vstep xs w i hi_xs, List.getElem_map]
    by_cases hb : Vstep (xs[i], extractSlot i w) = true
    · simp only [Vstep, Bool.and_eq_true, decide_eq_true_eq] at hb
      have hin : xs[i] ∈ L := (hV_spec xs[i]).mpr ⟨extractSlot i w, hb.1, hb.2⟩
      dsimp only [Vstep]; simp [hb.1, hb.2, hin]
    · simp only [Bool.not_eq_true] at hb
      rw [hb]
      exact Bool.false_le _

private def anyBoolProg : Bool → Turing.TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Bool × Bool)
  | false =>
    .pop false (fun s o ↦ (o.isSome, s.2 || o.getD false))
      (.branch (fun s ↦ s.1) (.goto fun _ ↦ false) (.goto fun _ ↦ true))
  | true => .push true (fun s ↦ s.2) (.load (fun _ ↦ (false, false)) .halt)

private def anyBoolCfg (l : Option Bool) (v : Bool × Bool) (u vOut : List Bool) :
    Turing.TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Bool × Bool) :=
  ⟨l, v, fun | false => u | true => vOut⟩

private noncomputable def anyBoolTM2 :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool (List.any · id) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Bool, main := false,
      σ := Bool × Bool, initialState := (false, false), m := anyBoolProg }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 2
  outputsFun xs := by
    have hloop : ∀ (u : List Bool) (b₀ acc : Bool), ∃ s ≤ u.length + 1,
        (flip bind (Turing.TM2.step anyBoolProg))^[s]
          (some (anyBoolCfg (some false) (b₀, acc) u [])) =
          some (anyBoolCfg (some true) (false, acc || u.any id) [] []) := fun u ↦ by
      induction u with
      | nil =>
        intro b₀ acc
        refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (tm2_cfg_ext rfl
          (by cases acc <;> rfl) fun k ↦ by cases k <;> rfl)
      | cons b bs ih =>
        intro b₀ acc
        rw [List.length_cons, Nat.add_right_comm]
        have heq : ((acc || b) || bs.any id) = (acc || (b :: bs).any id) := by
          rw [List.any_cons, id_eq, Bool.or_assoc]
        have hstep : Turing.TM2.step anyBoolProg
            (anyBoolCfg (some false) (b₀, acc) (b :: bs) []) =
            some (anyBoolCfg (some false) (true, acc || b) bs []) :=
          congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by cases k <;> rfl)
        have hres := tm2_exists_iterate_step hstep (ih true (acc || b))
        rwa [heq] at hres
    have hhalt : ∀ acc : Bool, ∃ s ≤ 1,
        (flip bind (Turing.TM2.step anyBoolProg))^[s]
          (some (anyBoolCfg (some true) (false, acc) [] [])) =
          some (anyBoolCfg none (false, false) [] (encodeBool acc)) := fun acc ↦ by
      refine tm2_exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      exact congrArg some (tm2_cfg_ext rfl rfl fun k ↦ by cases k <;> rfl)
    have hmap_in : List.map (Equiv.refl Bool).invFun (id xs) = xs := List.map_id xs
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodeBool (xs.any id)) =
        encodeBool (xs.any id) := List.map_id _
    rw [hmap_in, hmap_out]
    refine Turing.TM2OutputsInTime.mono
      (tm2_outputsInTimeOfExists false true (fun _ ↦ Bool) Bool false (Bool × Bool)
        (false, false) anyBoolProg xs (encodeBool (xs.any id)) (xs.length + 2)
        (anyBoolCfg (some false) (false, false) xs [])
        (anyBoolCfg none (false, false) [] (encodeBool (xs.any id)))
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (by
          have htot := tm2_exists_iterate_trans (hloop xs false false) (hhalt (xs.any id))
          simpa only [Bool.false_or] using htot)) ?_
    simp

-- Non-vacuity witness for `IsCoordMonotone`, `ComputableInPolyTime`, and `InNP.combineListLang`
-- using variable-arity disjunction `List.any · id` over `{true}`:
example :
    IsCoordMonotone (fun bs : List Bool ↦ bs.any id) ∧
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun bs : List Bool ↦ bs.any id) ∧
    InNP (encodeFramedList encodeBool)
      (combineListLang (fun bs : List Bool ↦ bs.any id) ({true} : Set Bool)) := by
  have hmono : IsCoordMonotone (fun bs : List Bool ↦ bs.any id) := by
    intro u v hfa
    induction hfa with
    | nil => rfl
    | @cons a b _ _ hab _ ih =>
      simp only [List.any_cons, id_eq, Bool.le_iff_imp] at hab ih ⊢
      cases a <;> cases b <;> simp_all
  have hpoly : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun bs : List Bool ↦ bs.any id) :=
    computableInPolyTime_iff.mpr ⟨anyBoolTM2⟩
  have hL : InNP encodeBool ({true} : Set Bool) :=
    InP.inNP (inP_iff.mpr ⟨id, fun x ↦ by cases x <;> simp, computableInPolyTime_id encodeBool⟩)
  exact ⟨hmono, hpoly, InNP.combineListLang hmono hpoly hL⟩

end NPClosure

end PaperLib.Complexity
