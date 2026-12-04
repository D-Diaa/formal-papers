/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.FastGrowing
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Computability.RE

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

import all PaperLib.Computability.Complexity.FastGrowing

/-!
# Deterministic Linear-Time Multi-Stack Turing Machines and Transducers

This module develops deterministic linear-time computability (`Turing.TM2ComputableInLinearTime`
and `Computability.ComputableInLinearTime`), linear-time many-one reducibility
(`Computability.LinearTimeManyOneReducible`), complexity-class transfer laws, and explicit
linear-time multi-stack string transducers in Mathlib's multi-stack Turing machine model
(`Turing.FinTM2`). All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Turing.TM2ComputableInLinearTime`: witness that a function is computable by a multi-stack
  Turing machine in deterministic linear time `mulBound * n + addBound`.
* `Turing.TM2ComputableInLinearTime.toPolyTime`, `Turing.TM2ComputableInLinearTime.ofEq`,
  `Turing.TM2ComputableInLinearTime.reencode`, `Turing.TM2ComputableInLinearTime.mono`,
  `Turing.TM2ComputableInLinearTime.comp`: polynomial-time embedding, extensionality, re-encoding,
  bound monotonicity, and sequential composition of linear-time machines.
* `Turing.finTM2LinearTimeOfSteps`, `Turing.pushListStmt`, `Turing.drainStepStmt`,
  `Turing.flatMapListComputableInLinearTime`, `Turing.dupFlatMapComputableInLinearTime`:
  step-bounded linear-time constructor, stack statement combinators, and explicit linear-time
  multi-stack string homomorphism and duplicating transducers.
* `Computability.ComputableInLinearTime`, `Computability.LinearTimeManyOneReducible`:
  deterministic linear-time computable functions and linear-time many-one reducibility.

## Main results

* `Turing.stepAux_pushListStmt`, `Turing.exists_iterate_drainStepStmt`: operational semantics and
  linear step bounds for `pushListStmt` and `drainStepStmt`.
* `Computability.computableInLinearTime_iff_exists_linear_bound`,
  `Computability.ComputableInLinearTime.computableInPolyTime`,
  `Computability.ComputableInLinearTime.comp`, `Computability.computableInLinearTime_flatMap`,
  `Computability.computableInLinearTime_dupFlatMap`, `Computability.computableInLinearTime_id`,
  `Computability.computableInLinearTime_const`: closure and explicit transducer laws for
  `ComputableInLinearTime`.
* `Computability.LinearTimeManyOneReducible.refl`,
  `Computability.LinearTimeManyOneReducible.trans`,
  `Computability.LinearTimeManyOneReducible.polyTimeManyOneReducible`,
  `Computability.LinearTimeManyOneReducible.fastGrowingManyOneReducible`: preorder structure and
  refinement of polynomial-time and fast-growing many-one reductions.
* `Computability.InDTIME.of_linearTimeManyOneReducible`,
  `Computability.InP.of_linearTimeManyOneReducible`,
  `Computability.InNP.of_linearTimeManyOneReducible`,
  `Computability.InFastGrowingClass.of_linearTimeManyOneReducible`,
  `Computability.IsFastGrowingHard.of_linearTimeManyOneReducible`,
  `Computability.IsAckermannHard.of_linearTimeManyOneReducible`,
  `Computability.IsHyperAckermannHard.of_linearTimeManyOneReducible`,
  `Computability.LinearTimeManyOneReducible.computablePred_of_computable`,
  `Computability.computablePred_iff_of_two_way_computable`: complexity-class and decidability
  transfer under linear-time and computable many-one reductions.

## References

* M. Carneiro, *Formalizing Computability Theory via Partial Recursive Functions*, in 10th
  International Conference on Interactive Theorem Proving (ITP 2019),
  `doi:10.4230/lipics.itp.2019.12`.
* C. H. Papadimitriou, *Computational Complexity*, Addison-Wesley, 1994,
  ISBN 978-0-201-53082-7.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, ISBN 978-0-521-42426-4.
-/

public section

namespace Turing

open Computability StateTransition

/-! ### Internal Multi-Stack Stepping Helpers -/

private lemma cfgExt {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only [TM2.Cfg.mk.injEq] at *
  exact ⟨hl, hv, funext hs⟩

private lemma iterateBindSomeStep {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[n] (f c) = _
  rw [h]

private lemma existsIterateStep {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterateBindSomeStep f s hstep, hev]⟩

private lemma existsIterateTrans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩
  rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

private lemma update_update_update_eq {K : Type*} [DecidableEq K] {Γ : K → Type*}
    (S₀ : ∀ k, List (Γ k)) {kSrc kDst : K} (hne : kSrc ≠ kDst)
    (a a' : List (Γ kSrc)) (b : List (Γ kDst)) :
    Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a' =
      Function.update (Function.update S₀ kSrc a') kDst b := by
  funext k
  by_cases hk1 : k = kSrc
  · subst hk1
    simp [hne]
  · by_cases hk2 : k = kDst
    · subst hk2
      simp [hk1]
    · simp [hk1, hk2]

/-! ### Linear-Time Multi-Stack Computability Witnesses -/

/-- Witness that `f : α → β` is computable by a multi-stack Turing machine (`Turing.FinTM2`)
in deterministic linear time `mulBound * n + addBound` relative to encodings `ea` and `eb`. -/
structure TM2ComputableInLinearTime {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) extends
    TM2ComputableInTime ea eb f where
  /-- Multiplicative linear coefficient in the step bound `mulBound * n + addBound`. -/
  mulBound : ℕ
  /-- Additive constant in the step bound `mulBound * n + addBound`. -/
  addBound : ℕ
  /-- Pointwise linear step bound `time n ≤ mulBound * n + addBound`. -/
  time_le : ∀ n : ℕ, time n ≤ mulBound * n + addBound

/-- Replace the arbitrary `time` function of a `TM2ComputableInLinearTime` witness with its
monotone affine upper bound `m ↦ mulBound * m + addBound`. -/
private def TM2ComputableInLinearTime.toAffineTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInLinearTime ea eb f) : TM2ComputableInTime ea eb f where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time m := h.mulBound * m + h.addBound
  outputsFun a := (h.outputsFun a).mono (h.time_le _)

/-- Every linear-time multi-stack computation is a polynomial-time computation with linear degree
polynomial `C mulBound * X + C addBound`. -/
noncomputable def TM2ComputableInLinearTime.toPolyTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInLinearTime ea eb f) : TM2ComputableInPolyTime ea eb f where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := Polynomial.C h.mulBound * Polynomial.X + Polynomial.C h.addBound
  outputsFun a :=
    (h.outputsFun a).mono (by
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] using h.time_le (ea a).length)

/-- Extensional replacement of the computed function on a `TM2ComputableInLinearTime` witness. -/
def TM2ComputableInLinearTime.ofEq {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (hf : TM2ComputableInLinearTime ea eb f) (h : ∀ x, f x = g x) :
    TM2ComputableInLinearTime ea eb g where
  tm := hf.tm
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hf.outputAlphabet
  time := hf.time
  outputsFun a := by simpa only [← h a] using hf.outputsFun a
  mulBound := hf.mulBound
  addBound := hf.addBound
  time_le := hf.time_le

/-- Re-encoding transfer for `TM2ComputableInLinearTime`: if `g : List αΓ → List βΓ` is computable
in linear time under `id` and `eb (f x) = g (ea x)`, then `f` is computable in linear time under
`(ea, eb)`. -/
def TM2ComputableInLinearTime.reencode {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} {g : List αΓ → List βΓ}
    (hg : TM2ComputableInLinearTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g (ea x)) : TM2ComputableInLinearTime ea eb f where
  tm := hg.tm
  inputAlphabet := hg.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  time := hg.time
  outputsFun a := by simpa only [id_eq, heq a] using hg.outputsFun (ea a)
  mulBound := hg.mulBound
  addBound := hg.addBound
  time_le := hg.time_le

/-- Monotone weakening of the linear coefficients `(mulBound, addBound)`. -/
def TM2ComputableInLinearTime.mono {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInLinearTime ea eb f) {c d : ℕ}
    (hc : h.mulBound ≤ c) (hd : h.addBound ≤ d) : TM2ComputableInLinearTime ea eb f where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun := h.outputsFun
  mulBound := c
  addBound := d
  time_le n := (h.time_le n).trans (Nat.add_le_add (Nat.mul_le_mul_right n hc) hd)

/-- Sequential composition of two linear-time multi-stack Turing machines runs in linear time. -/
noncomputable def TM2ComputableInLinearTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInLinearTime ea eb f) (h₂ : TM2ComputableInLinearTime eb ec g) :
    TM2ComputableInLinearTime ea ec (g ∘ f) :=
  let M₁ : TM2ComputableInTime ea eb f := h₁.toAffineTime
  let M₂ : TM2ComputableInTime eb ec g := h₂.toAffineTime
  let Mc := M₁.comp M₂ (fun _ _ hab ↦
    Nat.add_le_add_right (Nat.mul_le_mul_left h₂.mulBound hab) h₂.addBound)
  let k₁ : ℕ := M₁.tm.stepPushBound
  { tm := Mc.tm
    inputAlphabet := Mc.inputAlphabet
    outputAlphabet := Mc.outputAlphabet
    time := Mc.time
    outputsFun := Mc.outputsFun
    mulBound :=
      h₁.mulBound + 2 * (1 + h₁.mulBound * k₁) + h₂.mulBound * (1 + h₁.mulBound * k₁)
    addBound :=
      h₁.addBound + 2 * (h₁.addBound * k₁) + 2 +
        h₂.mulBound * (h₁.addBound * k₁) + h₂.addBound
    time_le := fun n ↦ by
      have hMc_time : Mc.time n =
          M₁.time n + 2 * (n + M₁.time n * M₁.tm.stepPushBound) + 2 +
            M₂.time (n + M₁.time n * M₁.tm.stepPushBound) := rfl
      rw [hMc_time]
      dsimp only [M₁, M₂, k₁, TM2ComputableInLinearTime.toAffineTime]
      exact le_of_eq (by ring) }

/-- General step-bounded constructor for linear-time `FinTM2` transducers over `id` list
encodings: if `tm` starts on `initList tm L` and reaches `haltList tm (g L)` in at most
`mulBound * L.length + addBound` steps, then `g` is computable in linear time. -/
noncomputable def finTM2LinearTimeOfSteps {αΓ βΓ : Type} (tm : FinTM2)
    (hIn : tm.Γ tm.k₀ = αΓ) (hOut : tm.Γ tm.k₁ = βΓ)
    (g : List αΓ → List βΓ) (mulBound addBound : ℕ)
    (hrun : ∀ L : List αΓ, ∃ s ≤ mulBound * L.length + addBound,
      (flip bind tm.step)^[s] (some (initList tm (hIn ▸ L))) =
        some (haltList tm (hOut ▸ g L))) :
    TM2ComputableInLinearTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g := by
  subst hIn hOut
  refine
    { tm := tm
      inputAlphabet := Equiv.refl _
      outputAlphabet := Equiv.refl _
      time := fun n ↦ mulBound * n + addBound
      outputsFun := fun L ↦ ?_
      mulBound := mulBound
      addBound := addBound
      time_le := fun _ ↦ le_rfl }
  have hmi : List.map (Equiv.refl (tm.Γ tm.k₀)).invFun L = L := List.map_id L
  have hmo : List.map (Equiv.refl (tm.Γ tm.k₁)).invFun (g L) = g L := List.map_id (g L)
  dsimp only [id_eq]
  change TM2OutputsInTime tm (List.map _ L) (some (List.map _ (g L))) _
  rw [hmi, hmo]
  exact ⟨⟨Classical.choose (hrun L), (Classical.choose_spec (hrun L)).2⟩,
    (Classical.choose_spec (hrun L)).1⟩

/-! ### Statement Combinators and Stack-Draining Loops -/

/-- Statement combinator pushing a fixed list `L` onto stack `k` (so `L.reverse` is prepended to
stack `k`) and then executing `q`. -/
def pushListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (pushListStmt k xs q)

/-- Definitional unfolding of `Turing.pushListStmt`. -/
theorem pushListStmt_def {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) :
    pushListStmt k L q =
      match L with
      | [] => q
      | x :: xs => .push k (fun _ ↦ x) (pushListStmt k xs q) := by
  cases L <;> rfl

@[simp]
theorem pushListStmt_nil {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (q : TM2.Stmt Γ Λ σ) : pushListStmt k [] q = q := by rfl

@[simp]
theorem pushListStmt_cons {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (x : Γ k) (xs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) :
    pushListStmt k (x :: xs) q = .push k (fun _ ↦ x) (pushListStmt k xs q) := by rfl

/-- Executing `pushListStmt k L q` prepends `L.reverse` onto stack `k` and continues with `q`. -/
theorem stepAux_pushListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushListStmt k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp
  | cons x xs ih =>
    simp only [pushListStmt_cons, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private def caseOptionStmt {K : Type*} {Γ : K → Type*} {Λ α : Type*}
    [DecidableEq α] (xs : List α) (branchArm : α → TM2.Stmt Γ Λ (Option α))
    (noneArm : TM2.Stmt Γ Λ (Option α)) : TM2.Stmt Γ Λ (Option α) :=
  match xs with
  | [] => noneArm
  | a :: rest =>
    .branch (fun s ↦ decide (s = some a)) (branchArm a)
      (caseOptionStmt rest branchArm noneArm)

private lemma stepAux_caseOptionStmt_some {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ α : Type*} [DecidableEq α] (xs : List α) (branchArm : α → TM2.Stmt Γ Λ (Option α))
    (noneArm : TM2.Stmt Γ Λ (Option α)) {a : α} (ha : a ∈ xs) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (caseOptionStmt xs branchArm noneArm) (some a) S =
      TM2.stepAux (branchArm a) (some a) S := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [caseOptionStmt, TM2.stepAux]
    by_cases hax : a = x
    · subst hax
      simp
    · have hne : decide ((some a : Option α) = some x) = false := by simp [hax]
      rw [hne]
      exact ih ((List.mem_cons.mp ha).resolve_left hax)

private lemma stepAux_caseOptionStmt_none {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ α : Type*} [DecidableEq α] (xs : List α) (branchArm : α → TM2.Stmt Γ Λ (Option α))
    (noneArm : TM2.Stmt Γ Λ (Option α)) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (caseOptionStmt xs branchArm noneArm) none S =
      TM2.stepAux noneArm none S := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [caseOptionStmt, TM2.stepAux, reduceCtorEq, decide_false, Bool.cond_false]
    exact ih

/-- Single-step statement transferring the top element of stack `kSrc` (mapped via `tr`) to stack
`kDst` while looping at `lLoop`, or executing `onEmpty` when `kSrc` is empty. -/
def drainStepStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (kSrc kDst : K) (tr : Γ kSrc → Γ kDst)
    (getOpt : σ → Option (Γ kDst)) (setOpt : Option (Γ kDst) → σ) (v₀ : σ)
    (lLoop : Λ) (onEmpty : TM2.Stmt Γ Λ σ) (dOpt : Option (Γ kDst)) : TM2.Stmt Γ Λ σ :=
  match dOpt with
  | none => onEmpty
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) onEmpty))

/-- Iterating `drainStepStmt` drains `u` from `kSrc` in reverse (mapped via `tr`) onto `acc` on
`kDst` in at most `u.length + 1` steps and then executes `onEmpty`. -/
theorem exists_iterate_drainStepStmt {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (M : Λ → TM2.Stmt Γ Λ σ) (kSrc kDst : K) (hne : kSrc ≠ kDst)
    (tr : Γ kSrc → Γ kDst) (getOpt : σ → Option (Γ kDst)) (setOpt : Option (Γ kDst) → σ) (v₀ : σ)
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x)
    (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ) (onEmpty : TM2.Stmt Γ Λ σ) (dOpt : Option (Γ kDst))
    (hdOpt : ∀ _ : Γ kDst, dOpt.isSome)
    (hM : M lLoop = drainStepStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ k)) (u : List (Γ kSrc)) (acc : List (Γ kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some (TM2.stepAux onEmpty v₀
          (Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc))) := by
  rcases hd : dOpt with _ | d
  · -- Step 1: When `dOpt = none`, `Γ kDst` is empty, so both `u` and `acc` must be empty.
    cases u with
    | nil =>
      cases acc with
      | nil =>
        refine existsIterateStep ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _
        rw [hM, hd]
        rfl
      | cons y _ =>
        have h := hdOpt y
        rw [hd] at h
        cases h
    | cons x _ =>
      have h := hdOpt (tr x)
      rw [hd] at h
      cases h
  · -- Step 2: When `dOpt = some d`, drain `u` one symbol per step by induction.
    induction u generalizing acc with
    | nil =>
      refine existsIterateStep ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]
      dsimp only [drainStepStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      exact congrArg (fun S ↦ some (TM2.stepAux onEmpty v₀ S))
        (update_update_update_eq S₀ hne [] [] acc)
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine existsIterateStep ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]
      dsimp only [drainStepStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfgExt rfl rfl fun k ↦ ?_)
      simp only [List.tail_cons, update_update_update_eq S₀ hne (x :: xs) xs acc]
      by_cases hk : k = kDst
      · subst hk
        simp
      · simp [hk]

/-! ### Explicit Linear-Time Multi-Stack Transducers -/

private lemma mem_inl_allPair {αΓ βΓ : Type} [Fintype αΓ] (ys : List βΓ) (a : αΓ) :
    Sum.inl a ∈ (Finset.univ : Finset αΓ).toList.map Sum.inl ++ ys.map Sum.inr :=
  List.mem_append_left _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩)

private lemma mem_inr_allPair {αΓ βΓ : Type} [Fintype βΓ] (xs : List αΓ) (b : βΓ) :
    Sum.inr b ∈ xs.map Sum.inl ++ (Finset.univ : Finset βΓ).toList.map Sum.inr :=
  List.mem_append_right _ (List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), rfl⟩)

private lemma length_flatMap_le_sup_mul {α β : Type*} [Fintype α] (g : α → List β)
    (L : List α) :
    (L.flatMap g).length ≤ (Finset.univ.sup fun a : α ↦ (g a).length) * L.length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have hga : (g a).length ≤ Finset.univ.sup fun b : α ↦ (g b).length :=
      Finset.le_sup (f := fun b : α ↦ (g b).length) (Finset.mem_univ a)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Shared drain-loop invariant for multi-stack transducers using `caseOptionStmt` over
`Option (αΓ ⊕ βΓ)`: pops every symbol of `v` from scratch stack `kSrc` onto output stack `kOut`,
then prepends `w` onto `kOut` and executes `endStmt`, in at most `v.length + 1` steps. -/
private lemma exists_iterate_drainBeta {K Λ αΓ βΓ : Type} [DecidableEq K]
    [DecidableEq αΓ] [DecidableEq βΓ] [Fintype βΓ] {Γ : K → Type}
    (prog : Λ → TM2.Stmt Γ Λ (Option (αΓ ⊕ βΓ))) (xs : List αΓ)
    (kSrc kOut : K) (hne : kSrc ≠ kOut) (eSrc : Γ kSrc ≃ βΓ) (eOut : Γ kOut ≃ βΓ)
    (lLoop : Λ) (w : List (Γ kOut)) (endStmt : TM2.Stmt Γ Λ (Option (αΓ ⊕ βΓ)))
    (hprog : prog lLoop =
      .pop kSrc (fun _ o ↦ o.map (fun b ↦ Sum.inr (eSrc b)))
        (caseOptionStmt (xs.map Sum.inl ++ (Finset.univ : Finset βΓ).toList.map Sum.inr)
          (Sum.elim (fun _ ↦ .load (fun _ ↦ none) .halt)
            (fun b ↦ .push kOut (fun _ ↦ eOut.symm b)
              (.load (fun _ ↦ none) (.goto fun _ ↦ lLoop))))
          (pushListStmt kOut w.reverse (.load (fun _ ↦ none) endStmt))))
    (S₀ : ∀ k, List (Γ k)) (v : List (Γ kSrc)) (out : List (Γ kOut)) :
    ∃ s ≤ v.length + 1,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some lLoop, none, Function.update (Function.update S₀ kSrc v) kOut out⟩) =
        some (TM2.stepAux endStmt none
          (Function.update (Function.update S₀ kSrc []) kOut
            (w ++ (v.reverse.map (eOut.symm ∘ eSrc)) ++ out))) := by
  induction v generalizing out with
  | nil =>
    refine existsIterateStep ?_ ⟨0, Nat.zero_le _, rfl⟩
    change some (TM2.stepAux (prog lLoop) none _) = _
    rw [hprog]
    dsimp only [TM2.stepAux]
    rw [Function.update_of_ne hne, Function.update_self]
    simp only [List.head?_nil, Option.map_none]
    rw [stepAux_caseOptionStmt_none]
    simp only [TM2.stepAux, stepAux_pushListStmt, List.reverse_reverse, List.reverse_nil,
      List.map_nil, List.append_nil, List.tail_nil, update_update_update_eq S₀ hne [] [] out,
      Function.update_self, Function.update_idem]
  | cons b rest ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil]
    have h_ih := ih ((eOut.symm ∘ eSrc) b :: out)
    simp only [List.append_assoc, List.singleton_append] at h_ih ⊢
    refine existsIterateStep ?_ h_ih
    change some (TM2.stepAux (prog lLoop) none _) = _
    rw [hprog]
    dsimp only [TM2.stepAux]
    rw [Function.update_of_ne hne, Function.update_self]
    simp only [List.head?_cons, Option.map_some]
    rw [stepAux_caseOptionStmt_some _ _ _ (mem_inr_allPair xs (eSrc b))]
    simp only [Sum.elim_inr, TM2.stepAux]
    refine congrArg some (cfgExt rfl rfl fun k ↦ ?_)
    simp only [List.tail_cons, update_update_update_eq S₀ hne (b :: rest) rest out]
    by_cases hk : k = kOut
    · subst hk
      simp [Function.comp_apply]
    · simp [hk]

private abbrev fmapΓ (αΓ βΓ : Type) : Fin 3 → Type
  | 0 => αΓ
  | 1 | 2 => βΓ

private def fmapStks (αΓ βΓ : Type) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    ∀ k : Fin 3, List (fmapΓ αΓ βΓ k)
  | 0 => u₀
  | 1 => u₁
  | 2 => u₂

private def fmapProg (αΓ βΓ : Type) [DecidableEq αΓ] [DecidableEq βΓ]
    (xs : List αΓ) (ys : List βΓ) (pre post : List βΓ) (g : αΓ → List βΓ) :
    Fin 2 → TM2.Stmt (fmapΓ αΓ βΓ) (Fin 2) (Option (αΓ ⊕ βΓ))
  | 0 =>
    .pop 0 (fun _ o ↦ o.map Sum.inl)
      (caseOptionStmt (xs.map Sum.inl ++ ys.map Sum.inr)
        (Sum.elim
          (fun a ↦ pushListStmt 2 (g a) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
          (fun _ ↦ .load (fun _ ↦ none) .halt))
        (pushListStmt 1 post.reverse (.load (fun _ ↦ none) (.goto fun _ ↦ 1))))
  | 1 =>
    .pop 2 (fun _ o ↦ o.map Sum.inr)
      (caseOptionStmt (xs.map Sum.inl ++ ys.map Sum.inr)
        (Sum.elim
          (fun _ ↦ .load (fun _ ↦ none) .halt)
          (fun b ↦ .push 1 (fun _ ↦ b) (.load (fun _ ↦ none) (.goto fun _ ↦ 1))))
        (pushListStmt 1 pre.reverse (.load (fun _ ↦ none) .halt)))

private def fmapCfg (αΓ βΓ : Type) (l : Option (Fin 2))
    (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    TM2.Cfg (fmapΓ αΓ βΓ) (Fin 2) (Option (αΓ ⊕ βΓ)) :=
  ⟨l, none, fmapStks αΓ βΓ u₀ u₁ u₂⟩

/-- Explicit linear-time three-stack `FinTM2` string homomorphism / bracketed `List.flatMap`
transducer `xs ↦ pre ++ xs.flatMap g ++ post`. -/
noncomputable def flatMapListComputableInLinearTime (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (pre post : List βΓ) (g : αΓ → List βΓ) :
    TM2ComputableInLinearTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (fun xs : List αΓ ↦ pre ++ xs.flatMap g ++ post) := by
  classical
  let xsAll : List αΓ := (Finset.univ : Finset αΓ).toList
  let ysAll : List βΓ := (Finset.univ : Finset βΓ).toList
  let M : ℕ := Finset.univ.sup fun a : αΓ ↦ (g a).length
  let prog := fmapProg αΓ βΓ xsAll ysAll pre post g
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 1, Γ := fmapΓ αΓ βΓ, Λ := Fin 2, main := 0,
      σ := Option (αΓ ⊕ βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
  refine finTM2LinearTimeOfSteps tm rfl rfl
    (fun xs ↦ pre ++ xs.flatMap g ++ post) (M + 1) 2 fun L ↦ ?_
  -- Step 1: Phase 0 scans `L` from stack 0, pushing `g a` onto scratch stack 2 and then `post`.
  have hp0 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
      (flip bind (TM2.step prog))^[s] (some (fmapCfg αΓ βΓ (some 0) u [] acc)) =
        some (fmapCfg αΓ βΓ (some 1) [] post ((u.flatMap g).reverse ++ acc)) := by
    intro u
    induction u with
    | nil =>
      intro acc
      refine existsIterateStep ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (prog 0) none _) = _
      simp only [prog, fmapProg, TM2.stepAux, fmapCfg, fmapStks, List.head?_nil, Option.map_none]
      rw [stepAux_caseOptionStmt_none]
      simp only [TM2.stepAux, stepAux_pushListStmt, List.reverse_reverse,
        List.flatMap_nil, List.reverse_nil, List.nil_append]
      exact congrArg some (cfgExt rfl rfl fun i ↦ by fin_cases i <;> simp [fmapStks])
    | cons a rest ih =>
      intro acc
      rw [List.length_cons, Nat.add_right_comm, List.flatMap_cons, List.reverse_append,
        List.append_assoc]
      refine existsIterateStep ?_ (ih ((g a).reverse ++ acc))
      change some (TM2.stepAux (prog 0) none _) = _
      simp only [prog, fmapProg, TM2.stepAux, fmapCfg, fmapStks, List.head?_cons, Option.map_some]
      rw [stepAux_caseOptionStmt_some _ _ _ (mem_inl_allPair ysAll a)]
      simp only [Sum.elim_inl, TM2.stepAux, stepAux_pushListStmt]
      exact congrArg some (cfgExt rfl rfl fun i ↦ by fin_cases i <;> simp [fmapStks])
  -- Step 2: Phase 1 drains scratch stack 2 onto output stack 1, prepends `pre`, and halts.
  have hp1 : ∀ (v out : List βΓ), ∃ s ≤ v.length + 1,
      (flip bind (TM2.step prog))^[s] (some (fmapCfg αΓ βΓ (some 1) [] out v)) =
        some (fmapCfg αΓ βΓ none [] (pre ++ v.reverse ++ out) []) := fun v out ↦ by
    have h := exists_iterate_drainBeta prog xsAll (2 : Fin 3) (1 : Fin 3) (by decide)
      (Equiv.refl βΓ) (Equiv.refl βΓ) (1 : Fin 2) pre .halt rfl (fmapStks αΓ βΓ [] [] []) v out
    have hstart :
        (⟨some 1, none, Function.update (Function.update (fmapStks αΓ βΓ [] [] []) 2 v) 1 out⟩ :
          TM2.Cfg (fmapΓ αΓ βΓ) (Fin 2) (Option (αΓ ⊕ βΓ))) = fmapCfg αΓ βΓ (some 1) [] out v :=
      cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl
    have hend :
        TM2.stepAux .halt none
          (Function.update (Function.update (fmapStks αΓ βΓ [] [] []) 2 []) 1
            (pre ++ v.reverse.map ((Equiv.refl βΓ).symm ∘ Equiv.refl βΓ) ++ out)) =
          fmapCfg αΓ βΓ none [] (pre ++ v.reverse ++ out) [] := by
      refine cfgExt rfl rfl fun i ↦ ?_
      fin_cases i <;> simp [TM2.stepAux, fmapCfg, fmapStks]
    simpa only [hstart, hend] using h
  -- Step 3: Splice phases 0 and 1 and bound total steps by `(M + 1) * L.length + 2`.
  have hlen_L : (L.flatMap g).length ≤ M * L.length := length_flatMap_le_sup_mul g L
  have hinit : initList tm L = fmapCfg αΓ βΓ (some 0) L [] [] :=
    cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl
  have hhalt : haltList tm (pre ++ L.flatMap g ++ post) =
      fmapCfg αΓ βΓ none [] (pre ++ L.flatMap g ++ post) [] :=
    cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl
  rw [hinit, hhalt]
  have hp1' := hp1 (L.flatMap g).reverse post
  rw [List.reverse_reverse, List.length_reverse] at hp1'
  rcases existsIterateTrans (by simpa using hp0 L []) hp1' with ⟨s, hs, hev⟩
  have hmul_tot : (M + 1) * L.length = M * L.length + L.length := by ring
  exact ⟨s, hs.trans (by omega), hev⟩

private abbrev dupFmapΓ (αΓ βΓ : Type) : Fin 4 → Type
  | 0 => αΓ
  | 1 | 2 | 3 => βΓ

private def dupFmapStks (αΓ βΓ : Type) (u₀ : List αΓ) (u₁ u₂ u₃ : List βΓ) :
    ∀ k : Fin 4, List (dupFmapΓ αΓ βΓ k)
  | 0 => u₀
  | 1 => u₁
  | 2 => u₂
  | 3 => u₃

private def dupFmapProg (αΓ βΓ : Type) [DecidableEq αΓ] [DecidableEq βΓ]
    (xs : List αΓ) (ys : List βΓ) (pre mid post : List βΓ) (g₁ g₂ : αΓ → List βΓ) :
    Fin 3 → TM2.Stmt (dupFmapΓ αΓ βΓ) (Fin 3) (Option (αΓ ⊕ βΓ))
  | 0 =>
    .pop 0 (fun _ o ↦ o.map Sum.inl)
      (caseOptionStmt (xs.map Sum.inl ++ ys.map Sum.inr)
        (Sum.elim
          (fun a ↦
            pushListStmt 2 (g₁ a)
              (pushListStmt 3 (g₂ a) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
          (fun _ ↦ .load (fun _ ↦ none) .halt))
        (pushListStmt 1 post.reverse (.load (fun _ ↦ none) (.goto fun _ ↦ 1))))
  | 1 =>
    .pop 3 (fun _ o ↦ o.map Sum.inr)
      (caseOptionStmt (xs.map Sum.inl ++ ys.map Sum.inr)
        (Sum.elim
          (fun _ ↦ .load (fun _ ↦ none) .halt)
          (fun b ↦ .push 1 (fun _ ↦ b) (.load (fun _ ↦ none) (.goto fun _ ↦ 1))))
        (pushListStmt 1 mid.reverse (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inr)
      (caseOptionStmt (xs.map Sum.inl ++ ys.map Sum.inr)
        (Sum.elim
          (fun _ ↦ .load (fun _ ↦ none) .halt)
          (fun b ↦ .push 1 (fun _ ↦ b) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
        (pushListStmt 1 pre.reverse (.load (fun _ ↦ none) .halt)))

private def dupFmapCfg (αΓ βΓ : Type) (l : Option (Fin 3))
    (u₀ : List αΓ) (u₁ u₂ u₃ : List βΓ) :
    TM2.Cfg (dupFmapΓ αΓ βΓ) (Fin 3) (Option (αΓ ⊕ βΓ)) :=
  ⟨l, none, dupFmapStks αΓ βΓ u₀ u₁ u₂ u₃⟩

/-- Explicit linear-time four-stack duplicating `FinTM2` transducer
`xs ↦ pre ++ xs.flatMap g₁ ++ mid ++ xs.flatMap g₂ ++ post`. -/
noncomputable def dupFlatMapComputableInLinearTime (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (pre mid post : List βΓ) (g₁ g₂ : αΓ → List βΓ) :
    TM2ComputableInLinearTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (fun xs : List αΓ ↦ pre ++ xs.flatMap g₁ ++ mid ++ xs.flatMap g₂ ++ post) := by
  classical
  let xsAll : List αΓ := (Finset.univ : Finset αΓ).toList
  let ysAll : List βΓ := (Finset.univ : Finset βΓ).toList
  let M₁ : ℕ := Finset.univ.sup fun a : αΓ ↦ (g₁ a).length
  let M₂ : ℕ := Finset.univ.sup fun a : αΓ ↦ (g₂ a).length
  let prog := dupFmapProg αΓ βΓ xsAll ysAll pre mid post g₁ g₂
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 1, Γ := dupFmapΓ αΓ βΓ, Λ := Fin 3, main := 0,
      σ := Option (αΓ ⊕ βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
  refine finTM2LinearTimeOfSteps tm rfl rfl
    (fun xs ↦ pre ++ xs.flatMap g₁ ++ mid ++ xs.flatMap g₂ ++ post) (M₁ + M₂ + 1) 3 fun L ↦ ?_
  -- Step 1: Phase 0 scans `L`, pushing `g₁ a` onto stack 2 and `g₂ a` onto stack 3, then `post`.
  have hp0 : ∀ (u : List αΓ) (acc₂ acc₃ : List βΓ), ∃ s ≤ u.length + 1,
      (flip bind (TM2.step prog))^[s] (some (dupFmapCfg αΓ βΓ (some 0) u [] acc₂ acc₃)) =
        some (dupFmapCfg αΓ βΓ (some 1) [] post
          ((u.flatMap g₁).reverse ++ acc₂) ((u.flatMap g₂).reverse ++ acc₃)) := by
    intro u
    induction u with
    | nil =>
      intro acc₂ acc₃
      refine existsIterateStep ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (prog 0) none _) = _
      simp only [prog, dupFmapProg, TM2.stepAux, dupFmapCfg, dupFmapStks, List.head?_nil,
        Option.map_none]
      rw [stepAux_caseOptionStmt_none]
      simp only [TM2.stepAux, stepAux_pushListStmt, List.reverse_reverse,
        List.flatMap_nil, List.reverse_nil, List.nil_append]
      exact congrArg some (cfgExt rfl rfl fun i ↦ by fin_cases i <;> simp [dupFmapStks])
    | cons a rest ih =>
      intro acc₂ acc₃
      rw [List.length_cons, Nat.add_right_comm, List.flatMap_cons, List.flatMap_cons,
        List.reverse_append, List.reverse_append, List.append_assoc, List.append_assoc]
      refine existsIterateStep ?_ (ih ((g₁ a).reverse ++ acc₂) ((g₂ a).reverse ++ acc₃))
      change some (TM2.stepAux (prog 0) none _) = _
      simp only [prog, dupFmapProg, TM2.stepAux, dupFmapCfg, dupFmapStks, List.head?_cons,
        Option.map_some]
      rw [stepAux_caseOptionStmt_some _ _ _ (mem_inl_allPair ysAll a)]
      simp only [Sum.elim_inl, TM2.stepAux, stepAux_pushListStmt]
      exact congrArg some (cfgExt rfl rfl fun i ↦ by fin_cases i <;> simp [dupFmapStks])
  -- Step 2: Phase 1 drains stack 3 onto output stack 1, prepends `mid`, and enters phase 2.
  have hp1 : ∀ (v out acc₂ : List βΓ), ∃ s ≤ v.length + 1,
      (flip bind (TM2.step prog))^[s] (some (dupFmapCfg αΓ βΓ (some 1) [] out acc₂ v)) =
        some (dupFmapCfg αΓ βΓ (some 2) [] (mid ++ v.reverse ++ out) acc₂ []) := fun v out acc₂ ↦ by
    have h := exists_iterate_drainBeta prog xsAll (3 : Fin 4) (1 : Fin 4) (by decide)
      (Equiv.refl βΓ) (Equiv.refl βΓ) (1 : Fin 3) mid (.goto fun _ ↦ 2) rfl
      (dupFmapStks αΓ βΓ [] [] acc₂ []) v out
    have hstart :
        (⟨some 1, none,
            Function.update (Function.update (dupFmapStks αΓ βΓ [] [] acc₂ []) 3 v) 1 out⟩ :
          TM2.Cfg (dupFmapΓ αΓ βΓ) (Fin 3) (Option (αΓ ⊕ βΓ))) =
          dupFmapCfg αΓ βΓ (some 1) [] out acc₂ v :=
      cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl
    have hend :
        TM2.stepAux (.goto fun _ ↦ 2) none
          (Function.update (Function.update (dupFmapStks αΓ βΓ [] [] acc₂ []) 3 []) 1
            (mid ++ v.reverse.map ((Equiv.refl βΓ).symm ∘ Equiv.refl βΓ) ++ out)) =
          dupFmapCfg αΓ βΓ (some 2) [] (mid ++ v.reverse ++ out) acc₂ [] := by
      refine cfgExt rfl rfl fun i ↦ ?_
      fin_cases i <;> simp [TM2.stepAux, dupFmapCfg, dupFmapStks]
    simpa only [hstart, hend] using h
  -- Step 3: Phase 2 drains stack 2 onto output stack 1, prepends `pre`, and halts.
  have hp2 : ∀ (v out : List βΓ), ∃ s ≤ v.length + 1,
      (flip bind (TM2.step prog))^[s] (some (dupFmapCfg αΓ βΓ (some 2) [] out v [])) =
        some (dupFmapCfg αΓ βΓ none [] (pre ++ v.reverse ++ out) [] []) := fun v out ↦ by
    have h := exists_iterate_drainBeta prog xsAll (2 : Fin 4) (1 : Fin 4) (by decide)
      (Equiv.refl βΓ) (Equiv.refl βΓ) (2 : Fin 3) pre .halt rfl
      (dupFmapStks αΓ βΓ [] [] [] []) v out
    have hstart :
        (⟨some 2, none,
            Function.update (Function.update (dupFmapStks αΓ βΓ [] [] [] []) 2 v) 1 out⟩ :
          TM2.Cfg (dupFmapΓ αΓ βΓ) (Fin 3) (Option (αΓ ⊕ βΓ))) =
          dupFmapCfg αΓ βΓ (some 2) [] out v [] :=
      cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl
    have hend :
        TM2.stepAux .halt none
          (Function.update (Function.update (dupFmapStks αΓ βΓ [] [] [] []) 2 []) 1
            (pre ++ v.reverse.map ((Equiv.refl βΓ).symm ∘ Equiv.refl βΓ) ++ out)) =
          dupFmapCfg αΓ βΓ none [] (pre ++ v.reverse ++ out) [] [] := by
      refine cfgExt rfl rfl fun i ↦ ?_
      fin_cases i <;> simp [TM2.stepAux, dupFmapCfg, dupFmapStks]
    simpa only [hstart, hend] using h
  -- Step 4: Splice phases 0, 1, 2 and bound total steps by `(M₁ + M₂ + 1) * L.length + 3`.
  have hlen₁_L : (L.flatMap g₁).length ≤ M₁ * L.length := length_flatMap_le_sup_mul g₁ L
  have hlen₂_L : (L.flatMap g₂).length ≤ M₂ * L.length := length_flatMap_le_sup_mul g₂ L
  have hinit : initList tm L = dupFmapCfg αΓ βΓ (some 0) L [] [] [] :=
    cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl
  have hhalt : haltList tm (pre ++ L.flatMap g₁ ++ mid ++ L.flatMap g₂ ++ post) =
      dupFmapCfg αΓ βΓ none [] (pre ++ L.flatMap g₁ ++ mid ++ L.flatMap g₂ ++ post) [] [] :=
    cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl
  rw [hinit, hhalt]
  have hp1' := hp1 (L.flatMap g₂).reverse post (L.flatMap g₁).reverse
  rw [List.reverse_reverse, List.length_reverse] at hp1'
  have hp2' := hp2 (L.flatMap g₁).reverse (mid ++ L.flatMap g₂ ++ post)
  rw [List.reverse_reverse, List.length_reverse, ← List.append_assoc, ← List.append_assoc] at hp2'
  rcases existsIterateTrans (existsIterateTrans (by simpa using hp0 L [] []) hp1') hp2' with
    ⟨s, hs, hev⟩
  have hmul_tot : (M₁ + M₂ + 1) * L.length = M₁ * L.length + M₂ * L.length + L.length := by ring
  exact ⟨s, hs.trans (by omega), hev⟩

end Turing

namespace Computability

open Ordinal Turing

/-! ### Linear-Time Computable Functions -/

/-- Deterministic linear-time computability (`ComputableInLinearTime`): `f : α → β` is computable
in deterministic linear time relative to `(ea, eb)` if `TM2ComputableInLinearTime ea eb f` is
nonempty. -/
def ComputableInLinearTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInLinearTime ea eb f)

/-- Definitional unfolding of `Computability.ComputableInLinearTime`. -/
theorem computableInLinearTime_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) :
    ComputableInLinearTime ea eb f = Nonempty (TM2ComputableInLinearTime ea eb f) := by rfl

/-- Equivalence characterization of `Computability.ComputableInLinearTime`. -/
@[simp, grind =]
theorem computableInLinearTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} :
    ComputableInLinearTime ea eb f ↔ Nonempty (TM2ComputableInLinearTime ea eb f) := Iff.rfl

/-- Characterization of `ComputableInLinearTime` via `ComputableInTime` with an explicit linear
step bound `n ↦ c * n + d`. -/
theorem computableInLinearTime_iff_exists_linear_bound {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} :
    ComputableInLinearTime ea eb f ↔
      ∃ c d : ℕ, ComputableInTime ea eb (fun n ↦ c * n + d) f :=
  ⟨fun ⟨h⟩ ↦ ⟨h.mulBound, h.addBound, computableInTime_iff.mpr ⟨h.toTM2ComputableInTime,
    h.time_le⟩⟩,
   fun ⟨c, d, h⟩ ↦
     let ⟨M, hcd⟩ := computableInTime_iff.mp h
     ⟨{ M with mulBound := c, addBound := d, time_le := hcd }⟩⟩

/-- Every linear-time computable function is computable in polynomial time. -/
theorem ComputableInLinearTime.computableInPolyTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : ComputableInLinearTime ea eb f) : ComputableInPolyTime ea eb f :=
  let ⟨h⟩ := hf
  computableInPolyTime_iff.mpr ⟨h.toPolyTime⟩

/-- Extensionality for `ComputableInLinearTime`. -/
theorem ComputableInLinearTime.of_eq {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (hf : ComputableInLinearTime ea eb f) (h : ∀ x, f x = g x) :
    ComputableInLinearTime ea eb g :=
  let ⟨M⟩ := hf
  ⟨M.ofEq h⟩

/-- Re-encoding transfer for `ComputableInLinearTime`. -/
theorem ComputableInLinearTime.reencode {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} {g : List αΓ → List βΓ}
    (hg : ComputableInLinearTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g (ea x)) : ComputableInLinearTime ea eb f :=
  let ⟨M⟩ := hg
  ⟨M.reencode heq⟩

/-- Closure of `ComputableInLinearTime` under function composition. -/
theorem ComputableInLinearTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInLinearTime ea eb f) (hg : ComputableInLinearTime eb ec g) :
    ComputableInLinearTime ea ec (g ∘ f) :=
  let ⟨Mf⟩ := hf
  let ⟨Mg⟩ := hg
  ⟨Mf.comp Mg⟩

/-- Bracketed string homomorphism `xs ↦ pre ++ xs.flatMap g ++ post` is computable in linear
time between finite alphabets. -/
theorem computableInLinearTime_flatMap {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (pre post : List βΓ) (g : αΓ → List βΓ) :
    ComputableInLinearTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (fun xs : List αΓ ↦ pre ++ xs.flatMap g ++ post) := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨flatMapListComputableInLinearTime αΓ βΓ pre post g⟩

/-- Duplicating string transducer `xs ↦ pre ++ xs.flatMap g₁ ++ mid ++ xs.flatMap g₂ ++ post` is
computable in linear time between finite alphabets. -/
theorem computableInLinearTime_dupFlatMap {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (pre mid post : List βΓ) (g₁ g₂ : αΓ → List βΓ) :
    ComputableInLinearTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (fun xs : List αΓ ↦ pre ++ xs.flatMap g₁ ++ mid ++ xs.flatMap g₂ ++ post) := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨dupFlatMapComputableInLinearTime αΓ βΓ pre mid post g₁ g₂⟩

/-- The identity map on any finite-alphabet encoding is computable in linear time. -/
theorem computableInLinearTime_id {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInLinearTime ea ea id := by
  have hid :
      ComputableInLinearTime (id : List αΓ → List αΓ) (id : List αΓ → List αΓ) id :=
    (computableInLinearTime_flatMap ([] : List αΓ) [] (fun a : αΓ ↦ [a])).of_eq fun xs ↦ by simp
  exact hid.reencode fun _ ↦ rfl

/-- Every constant map into an arbitrary alphabet is computable in linear time over a finite
input alphabet. -/
theorem computableInLinearTime_const {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    ComputableInLinearTime ea eb (fun _ : α ↦ b₀) := by
  let _ := Fintype.ofFinite αΓ
  let M := constComputableInPolyTime ea eb b₀
  exact ⟨{ tm := M.tm
           inputAlphabet := M.inputAlphabet
           outputAlphabet := M.outputAlphabet
           time := fun n ↦ M.time.eval n
           outputsFun := M.outputsFun
           mulBound := 1
           addBound := 2
           time_le := fun n ↦ by simp [M] }⟩

/-! ### Linear-Time Many-One Reducibility and Complexity Transfer -/

/-- Linear-time many-one reducibility (`LinearTimeManyOneReducible`): `L₁ : Set α` reduces in
linear time to `L₂ : Set β` relative to `(ea, eb)` if there is a linear-time computable map
`f : α → β` with `x ∈ L₁ ↔ f x ∈ L₂` for all `x`. -/
def LinearTimeManyOneReducible {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) : Prop :=
  ∃ f : α → β, ComputableInLinearTime ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

/-- Definitional unfolding of `Computability.LinearTimeManyOneReducible`. -/
theorem linearTimeManyOneReducible_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) :
    LinearTimeManyOneReducible ea eb L₁ L₂ =
      (∃ f : α → β, ComputableInLinearTime ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂) := by rfl

/-- Equivalence characterization of `Computability.LinearTimeManyOneReducible`. -/
@[simp, grind =]
theorem linearTimeManyOneReducible_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} :
    LinearTimeManyOneReducible ea eb L₁ L₂ ↔
      ∃ f : α → β, ComputableInLinearTime ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂ := Iff.rfl

/-- Reflexivity of linear-time many-one reducibility over a finite alphabet. -/
theorem LinearTimeManyOneReducible.refl {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α) :
    LinearTimeManyOneReducible ea ea L L :=
  ⟨id, computableInLinearTime_id ea, fun _ ↦ Iff.rfl⟩

/-- Transitivity of linear-time many-one reducibility. -/
theorem LinearTimeManyOneReducible.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ}
    (h₁₂ : LinearTimeManyOneReducible ea eb L₁ L₂)
    (h₂₃ : LinearTimeManyOneReducible eb ec L₂ L₃) :
    LinearTimeManyOneReducible ea ec L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf, hfL⟩
  rcases h₂₃ with ⟨g, hg, hgL⟩
  exact ⟨g ∘ f, hf.comp hg, fun x ↦ (hfL x).trans (hgL (f x))⟩

/-- Every linear-time many-one reduction is a polynomial-time many-one reduction. -/
theorem LinearTimeManyOneReducible.polyTimeManyOneReducible {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hred : LinearTimeManyOneReducible ea eb L₁ L₂) :
    PolyTimeManyOneReducible ea eb L₁ L₂ := by
  rcases hred with ⟨f, hf, hfL⟩
  exact polyTimeManyOneReducible_iff.mpr ⟨f, hf.computableInPolyTime, hfL⟩

/-- Every linear-time many-one reduction is an $\mathscr{F}_{<\mathrm{ord}}$-time many-one
reduction for every ordinal $\mathrm{ord} > 2$. -/
theorem LinearTimeManyOneReducible.fastGrowingManyOneReducible {ord : Ordinal.{0}}
    (hord : (2 : Ordinal.{0}) < ord) {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hred : LinearTimeManyOneReducible ea eb L₁ L₂) :
    FastGrowingManyOneReducible ord ea eb L₁ L₂ :=
  .of_polyTimeManyOneReducible hord hred.polyTimeManyOneReducible

/-- Transfer of deterministic time-bounded decidability `InDTIME` along a linear-time many-one
reduction when the target time bound `T` is monotone. -/
theorem InDTIME.of_linearTimeManyOneReducible {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {T : ℕ → ℕ} {L₁ : Set α} {L₂ : Set β}
    (hred : LinearTimeManyOneReducible ea eb L₁ L₂) (h₂ : InDTIME eb T L₂) (hmono : Monotone T) :
    ∃ c d : ℕ, InDTIME ea (fun n ↦ c * n + d + T (c * n + d)) L₁ := by
  rcases hred with ⟨f, ⟨Mf⟩, hfL⟩
  rcases inDTIME_iff.mp h₂ with ⟨d₂, hd₂L, hd₂T⟩
  rcases computableInTime_iff_exists_time_eq.mp hd₂T with ⟨Md, hMd⟩
  -- Step 1: Splice the affine-bounded reduction `Mf` with the `T`-time decider `Md`.
  have hmono_Md : Monotone Md.time := hMd ▸ hmono
  let M₁ : TM2ComputableInTime ea eb f := Mf.toAffineTime
  let Mc := M₁.comp Md hmono_Md
  let k₁ : ℕ := Mf.tm.stepPushBound
  let c : ℕ := max (1 + Mf.mulBound * k₁) (Mf.mulBound + 2 * (1 + Mf.mulBound * k₁))
  let d : ℕ := max (Mf.addBound * k₁) (Mf.addBound + 2 * (Mf.addBound * k₁) + 2)
  -- Step 2: Bound both the intermediate output length and the splicing prefix by `c * n + d`.
  have hMc_le : ∀ n, Mc.time n ≤ c * n + d + T (c * n + d) := fun n ↦ by
    have hMc_time : Mc.time n =
        M₁.time n + 2 * (n + M₁.time n * M₁.tm.stepPushBound) + 2 +
          Md.time (n + M₁.time n * M₁.tm.stepPushBound) := rfl
    rw [hMc_time]
    dsimp only [M₁, k₁, TM2ComputableInLinearTime.toAffineTime]
    rw [hMd]
    have hB_le : n + (Mf.mulBound * n + Mf.addBound) * Mf.tm.stepPushBound ≤ c * n + d := by
      have hmul1 : (1 + Mf.mulBound * Mf.tm.stepPushBound) * n ≤ c * n :=
        Nat.mul_le_mul_right n (le_max_left _ _)
      have hadd1 : Mf.addBound * Mf.tm.stepPushBound ≤ d := le_max_left _ _
      have hexp : n + (Mf.mulBound * n + Mf.addBound) * Mf.tm.stepPushBound =
          (1 + Mf.mulBound * Mf.tm.stepPushBound) * n + Mf.addBound * Mf.tm.stepPushBound := by
        ring
      omega
    have hPfx_le :
        Mf.mulBound * n + Mf.addBound +
            2 * (n + (Mf.mulBound * n + Mf.addBound) * Mf.tm.stepPushBound) + 2 ≤
          c * n + d := by
      have hmul2 : (Mf.mulBound + 2 * (1 + Mf.mulBound * Mf.tm.stepPushBound)) * n ≤ c * n :=
        Nat.mul_le_mul_right n (le_max_right _ _)
      have hadd2 : Mf.addBound + 2 * (Mf.addBound * Mf.tm.stepPushBound) + 2 ≤ d :=
        le_max_right _ _
      have hexp : Mf.mulBound * n + Mf.addBound +
          2 * (n + (Mf.mulBound * n + Mf.addBound) * Mf.tm.stepPushBound) + 2 =
          (Mf.mulBound + 2 * (1 + Mf.mulBound * Mf.tm.stepPushBound)) * n +
            (Mf.addBound + 2 * (Mf.addBound * Mf.tm.stepPushBound) + 2) := by ring
      omega
    exact Nat.add_le_add hPfx_le (hmono hB_le)
  exact ⟨c, d, inDTIME_iff.mpr ⟨d₂ ∘ f, fun x ↦ (hfL x).trans (hd₂L (f x)),
    computableInTime_iff.mpr ⟨Mc, hMc_le⟩⟩⟩

/-- Downward closure of `InP` under linear-time many-one reductions. -/
theorem InP.of_linearTimeManyOneReducible {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hred : LinearTimeManyOneReducible ea eb L₁ L₂) (h₂ : InP eb L₂) : InP ea L₁ :=
  h₂.of_manyOneReducible hred.polyTimeManyOneReducible

/-- Downward closure of `InNP` under linear-time many-one reductions. -/
theorem InNP.of_linearTimeManyOneReducible {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hred : LinearTimeManyOneReducible ea eb L₁ L₂) (h₂ : InNP eb L₂) : InNP ea L₁ :=
  h₂.of_manyOneReducible hred.polyTimeManyOneReducible

/-- Downward closure of `InFastGrowingClass` ($2 < \mathrm{ord} < \varepsilon_0$) under linear-time
many-one reductions. -/
theorem InFastGrowingClass.of_linearTimeManyOneReducible {ord : Ordinal.{0}}
    (hord : (2 : Ordinal.{0}) < ord) (heps : ord < Ordinal.epsilon 0)
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β}
    (hred : LinearTimeManyOneReducible ea eb L₁ L₂) (h₂ : InFastGrowingClass eb ord L₂) :
    InFastGrowingClass ea ord L₁ :=
  h₂.of_polyTimeManyOneReducible hord heps hred.polyTimeManyOneReducible

/-- Upward transfer of `IsFastGrowingHard` ($2 < \mathrm{ord} < \varepsilon_0$) along linear-time
many-one reductions. -/
theorem IsFastGrowingHard.of_linearTimeManyOneReducible {ord : Ordinal.{0}}
    (hord : (2 : Ordinal.{0}) < ord) (heps : ord < Ordinal.epsilon 0)
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β}
    (hhard : IsFastGrowingHard ord ea L₁) (hred : LinearTimeManyOneReducible ea eb L₁ L₂) :
    IsFastGrowingHard ord eb L₂ :=
  hhard.of_polyTimeManyOneReducible hord heps hred.polyTimeManyOneReducible

/-- Upward transfer of `IsAckermannHard` along linear-time many-one reductions. -/
theorem IsAckermannHard.of_linearTimeManyOneReducible {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hhard : IsAckermannHard ea L₁) (hred : LinearTimeManyOneReducible ea eb L₁ L₂) :
    IsAckermannHard eb L₂ :=
  hhard.of_polyTimeManyOneReducible hred.polyTimeManyOneReducible

/-- Upward transfer of `IsHyperAckermannHard` along linear-time many-one reductions. -/
theorem IsHyperAckermannHard.of_linearTimeManyOneReducible {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hhard : IsHyperAckermannHard ea L₁) (hred : LinearTimeManyOneReducible ea eb L₁ L₂) :
    IsHyperAckermannHard eb L₂ :=
  hhard.of_polyTimeManyOneReducible hred.polyTimeManyOneReducible

/-- Transfer of `ComputablePred` decidability along a computable many-one reduction `f`. -/
theorem LinearTimeManyOneReducible.computablePred_of_computable {α β : Type*}
    [Primcodable α] [Primcodable β] {L₁ : Set α} {L₂ : Set β} {f : α → β}
    (hf : Computable f) (hiff : ∀ x, x ∈ L₁ ↔ f x ∈ L₂)
    (h₂ : ComputablePred (· ∈ L₂)) : ComputablePred (· ∈ L₁) := by
  rcases h₂ with ⟨instDec, hd⟩
  let instDec₁ : DecidablePred (· ∈ L₁) := fun x ↦ decidable_of_iff (f x ∈ L₂) (hiff x).symm
  refine ⟨instDec₁, ?_⟩
  have heq : (fun x ↦ @decide (x ∈ L₁) (instDec₁ x)) =
      (fun x ↦ @decide (f x ∈ L₂) (instDec (f x))) := by
    ext x
    exact decide_eq_decide.mpr (hiff x)
  rw [heq]
  exact hd.comp hf

/-- Two-way computable many-one equivalence yields equivalence of `ComputablePred` decidability. -/
theorem computablePred_iff_of_two_way_computable {α β : Type*}
    [Primcodable α] [Primcodable β] {L₁ : Set α} {L₂ : Set β}
    {f : α → β} (hf : Computable f) (hiff₁ : ∀ x, x ∈ L₁ ↔ f x ∈ L₂)
    {g : β → α} (hg : Computable g) (hiff₂ : ∀ y, y ∈ L₂ ↔ g y ∈ L₁) :
    ComputablePred (· ∈ L₁) ↔ ComputablePred (· ∈ L₂) :=
  ⟨LinearTimeManyOneReducible.computablePred_of_computable hg hiff₂,
   LinearTimeManyOneReducible.computablePred_of_computable hf hiff₁⟩

end Computability
