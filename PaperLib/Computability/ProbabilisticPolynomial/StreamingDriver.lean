module

public import PaperLib.Computability.Complexity.StreamingOracle

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import Mathlib.Tactic.Ring

/-!
# Multi-Stack Streaming Turing Reduction Driver

This module constructs a generic multi-stack Turing machine (`Turing.FinTM2`) splicing any
polynomial-time streaming controller (`PaperLib.Computability.BitCtrlExec`) together with an
arbitrary subroutine machine `M_sub : Turing.TM2ComputableAux Bool Bool` into a single
deterministic decision machine (`Computability.exists_streaming_tm2`), bounding total execution
time by a polynomial round-overhead factor in the maximum visited state length plus linear
query-streaming and subroutine execution costs.

## Main declarations

- `Computability.exists_streaming_tm2`: multi-stack `Turing.FinTM2` splicing theorem turning a
  polynomial-time controller `ctrl : List Bool → List Bool` and subroutine `M_sub` into a single
  `Turing.TM2ComputableAux Bool Bool`.
-/

public section

namespace Computability

open Turing StateTransition PaperLib.Computability

private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

/-! ### 3. Generic Multi-Stack Streaming Turing Reduction Driver -/

private noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

private lemma sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]

private lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

private lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

private noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk
    · cases hk; exact hc₀.2.2.1.symm
    · exact (hc₀.2.2.2 k hk).symm
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk
    · cases hk; exact hc₁.2.2.1.symm
    · exact (hc₁.2.2.2 k hk).symm
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

private def pushRevListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (pushRevListStmt k xs q)

private lemma stepAux_pushRevListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushRevListStmt k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [pushRevListStmt]
  | cons x xs ih =>
    simp only [pushRevListStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (liftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (liftStmt injK injΛ onHalt getσ setσ q₁) (liftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

private def liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

private lemma stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (liftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [liftStmt, TM2.stepAux, liftCfg, hget]
  | halt => cases onHalt <;> rfl

private lemma iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (liftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (liftCfg injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [iterate_bind_none] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [iterate_bind_some_step _ t hstep₀] at ht
      have hstep : TM2.step M' (liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, stepAux_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [iterate_bind_some_step _ t hstep]; exact ih ht

private def transferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

private lemma exists_iterate_transferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = transferStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst
      · subst hk2; simp [hk1]
      · simp [hk1, hk2]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (cfg_ext rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine exists_iterate_step ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]
        rfl

private abbrev DriverK (K₁ K₂ : Type) : Type := (K₁ ⊕ K₂) ⊕ Option Bool

private abbrev DriverLab (Λ₁ Λ₂ : Type) : Type := (Λ₁ ⊕ Λ₂) ⊕ Fin 10

private abbrev driverSym {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) :
    DriverK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr _ => Bool

private abbrev DriverSt (σ₁ σ₂ Γ₁₀ Γ₂₀ : Type) : Type :=
  σ₁ × σ₂ × Option Bool × Option Γ₁₀ × Option Γ₂₀

private abbrev driverV0 {ctrl : List Bool → List Bool}
    (hCtrl : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ctrl)
    (M_sub : TM2ComputableAux Bool Bool) :
    DriverSt hCtrl.tm.σ M_sub.tm.σ (hCtrl.tm.Γ hCtrl.tm.k₀) (M_sub.tm.Γ M_sub.tm.k₀) :=
  (hCtrl.tm.initialState, M_sub.tm.initialState, none, none, none)

private noncomputable def mkDriverProg {ctrl : List Bool → List Bool}
    (hCtrl : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ctrl)
    (M_sub : TM2ComputableAux Bool Bool) (initPrefix : List Bool) :
    DriverLab hCtrl.tm.Λ M_sub.tm.Λ →
      TM2.Stmt (driverSym hCtrl.tm.Γ M_sub.tm.Γ) (DriverLab hCtrl.tm.Λ M_sub.tm.Λ)
        (DriverSt hCtrl.tm.σ M_sub.tm.σ (hCtrl.tm.Γ hCtrl.tm.k₀) (M_sub.tm.Γ M_sub.tm.k₀)) :=
  let v₀ := driverV0 hCtrl M_sub
  let setB1 (o : Option Bool) :=
    (hCtrl.tm.initialState, M_sub.tm.initialState, o, none, none)
  let setG1 (o : Option (hCtrl.tm.Γ hCtrl.tm.k₀)) :=
    (hCtrl.tm.initialState, M_sub.tm.initialState, none, o, none)
  let setG2 (o : Option (M_sub.tm.Γ M_sub.tm.k₀)) :=
    (hCtrl.tm.initialState, M_sub.tm.initialState, none, none, o)
  fun
  | .inr 0 =>
    pushRevListStmt (.inl (.inl hCtrl.tm.k₀))
      ((initPrefix.map hCtrl.inputAlphabet.invFun).reverse :
        List (driverSym hCtrl.tm.Γ M_sub.tm.Γ (.inl (.inl hCtrl.tm.k₀))))
      (.goto fun _ ↦ .inl (.inl hCtrl.tm.main))
  | .inl (.inl l) =>
    liftStmt (fun k ↦ .inl (.inl k)) (fun l' ↦ .inl (.inl l')) (some (.inr 1))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (hCtrl.tm.m l)
  | .inr 1 =>
    .pop (.inl (.inl hCtrl.tm.k₁)) (fun _ o ↦ setB1 (o.map hCtrl.outputAlphabet))
      (.branch (fun s ↦ s.2.2.1.getD false)
        (.push (.inr (some true)) (fun _ ↦ false) (.load (fun _ ↦ v₀) .halt))
        (.pop (.inl (.inl hCtrl.tm.k₁)) (fun _ o ↦ setB1 (o.map hCtrl.outputAlphabet))
          (.branch (fun s ↦ s.2.2.1.getD false)
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 5))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 2)))))
  | .inr 2 =>
    .pop (.inl (.inl hCtrl.tm.k₁)) (fun _ o ↦ setB1 (o.map hCtrl.outputAlphabet))
      (.branch (fun s ↦ s.2.2.1.getD false)
        (.pop (.inl (.inl hCtrl.tm.k₁)) (fun _ o ↦ setB1 (o.map hCtrl.outputAlphabet))
          (.push (.inr (some false)) (fun s ↦ s.2.2.1.getD false)
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 2))))
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 3)))
  | .inr 3 =>
    transferStmt (.inl (.inl hCtrl.tm.k₁)) (.inr none) hCtrl.outputAlphabet
      (fun s ↦ s.2.2.1) setB1 v₀ (.inr 3) (some (.inr 4)) (some false)
  | .inr 4 =>
    transferStmt (.inr none) (.inl (.inl hCtrl.tm.k₀)) hCtrl.inputAlphabet.symm
      (fun s ↦ s.2.2.2.1) setG1 v₀ (.inr 4) (some (.inl (.inl hCtrl.tm.main)))
      (sampleOpt (hCtrl.tm.Γ hCtrl.tm.k₀))
  | .inr 5 =>
    transferStmt (.inl (.inl hCtrl.tm.k₁)) (.inr none) hCtrl.outputAlphabet
      (fun s ↦ s.2.2.1) setB1 v₀ (.inr 5) (some (.inr 6)) (some false)
  | .inr 6 =>
    transferStmt (.inr none) (.inl (.inl hCtrl.tm.k₀)) hCtrl.inputAlphabet.symm
      (fun s ↦ s.2.2.2.1) setG1 v₀ (.inr 6) (some (.inr 7))
      (sampleOpt (hCtrl.tm.Γ hCtrl.tm.k₀))
  | .inr 7 =>
    transferStmt (.inr (some false)) (.inl (.inr M_sub.tm.k₀)) M_sub.inputAlphabet.symm
      (fun s ↦ s.2.2.2.2) setG2 v₀ (.inr 7) (some (.inl (.inr M_sub.tm.main)))
      (sampleOpt (M_sub.tm.Γ M_sub.tm.k₀))
  | .inl (.inr l) =>
    liftStmt (fun k ↦ .inl (.inr k)) (fun l' ↦ .inl (.inr l')) (some (.inr 8))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (M_sub.tm.m l)
  | .inr 8 =>
    .pop (.inl (.inr M_sub.tm.k₁)) (fun _ o ↦ setB1 (o.map M_sub.outputAlphabet))
      (.branch (fun s ↦ s.2.2.1.getD false)
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 9))
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inl (.inl hCtrl.tm.main))))
  | .inr 9 =>
    .pop (.inl (.inl hCtrl.tm.k₀)) (fun _ o ↦ setG1 o)
      (.branch (fun s ↦ s.2.2.2.1.isSome)
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 9))
        (.push (.inr (some true)) (fun _ ↦ true) (.load (fun _ ↦ v₀) .halt)))

@[simp]
private def driverBaseStk {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (qRev : List Bool) : ∀ k : DriverK K₁ K₂, List (driverSym Γ₁ Γ₂ k)
  | .inl (.inl _) => []
  | .inl (.inr _) => []
  | .inr none => []
  | .inr (some false) => qRev
  | .inr (some true) => []

private lemma driver_readEmitPairs {ctrl : List Bool → List Bool}
    (hCtrl : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ctrl)
    (M_sub : TM2ComputableAux Bool Bool) (initPrefix : List Bool)
    (chunk S' qRev : List Bool) :
    ∃ s ≤ chunk.length + 1,
      (flip bind (TM2.step (mkDriverProg hCtrl M_sub initPrefix)))^[s]
        (some ⟨some (.inr 2), driverV0 hCtrl M_sub,
          Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
            (.inl (.inl hCtrl.tm.k₁))
            (((chunk.flatMap fun b ↦ [true, b]) ++ (false :: S')).map
              hCtrl.outputAlphabet.invFun)⟩) =
        some ⟨some (.inr 3), driverV0 hCtrl M_sub,
          Function.update (Function.update
            (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) (chunk.reverse ++ qRev))
            (.inl (.inl hCtrl.tm.k₁)) (S'.map hCtrl.outputAlphabet.invFun))
            (.inr none) []⟩ := by
  induction chunk generalizing qRev with
  | nil =>
    refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    change some (TM2.stepAux (mkDriverProg hCtrl M_sub initPrefix (.inr 2)) _ _) = _
    simp only [List.flatMap_nil, List.nil_append, List.map_cons, List.reverse_nil, mkDriverProg,
      TM2.stepAux, Function.update_self, List.head?_cons, Option.map_some, Equiv.invFun_as_coe,
      Equiv.apply_symm_apply, Option.getD_some, Bool.cond_false, List.tail_cons]
    refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
    rcases k with ((k | _) | (_ | (_ | _)))
    · by_cases hk : k = hCtrl.tm.k₁ <;> simp [hk]
    · rfl
    · simp
    · rfl
    · rfl
  | cons b bs ih =>
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, List.cons_append,
      List.cons_append, List.nil_append, List.map_cons, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append, Nat.add_right_comm]
    refine exists_iterate_step ?_ (ih (b :: qRev))
    change some (TM2.stepAux (mkDriverProg hCtrl M_sub initPrefix (.inr 2)) _ _) = _
    simp only [mkDriverProg, TM2.stepAux, Function.update_self, List.head?_cons, Option.map_some,
      Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.getD_some, Bool.cond_true,
      List.tail_cons, Function.update_idem]
    refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
    rcases k with ((k | _) | (_ | (_ | _)))
    · by_cases hk : k = hCtrl.tm.k₁ <;> simp [hk]
    · rfl
    · rfl
    · simp
    · rfl

private lemma driver_drainTrue {ctrl : List Bool → List Bool}
    (hCtrl : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ctrl)
    (M_sub : TM2ComputableAux Bool Bool) (initPrefix : List Bool)
    (u : List (hCtrl.tm.Γ hCtrl.tm.k₀)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (mkDriverProg hCtrl M_sub initPrefix)))^[s]
        (some ⟨some (.inr 9), driverV0 hCtrl M_sub,
          Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) [])
            (.inl (.inl hCtrl.tm.k₀)) u⟩) =
        some ⟨none, driverV0 hCtrl M_sub,
          Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) [])
            (.inr (some true)) [true]⟩ := by
  induction u with
  | nil =>
    refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    change some (TM2.stepAux (mkDriverProg hCtrl M_sub initPrefix (.inr 9)) _ _) = _
    simp only [mkDriverProg, TM2.stepAux, Function.update_self, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil]
    refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
    rcases k with ((k | _) | (_ | (_ | _)))
    · by_cases hk : k = hCtrl.tm.k₀ <;> simp [hk]
    · rfl
    · rfl
    · rfl
    · simp
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    refine exists_iterate_step ?_ ih
    change some (TM2.stepAux (mkDriverProg hCtrl M_sub initPrefix (.inr 9)) _ _) = _
    simp only [mkDriverProg, TM2.stepAux, Function.update_self, List.head?_cons,
      Option.isSome_some, Bool.cond_true, List.tail_cons, Function.update_idem]

private lemma driver_revState {ctrl : List Bool → List Bool}
    (hCtrl : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ctrl)
    (M_sub : TM2ComputableAux Bool Bool) (initPrefix : List Bool)
    (S' qRev : List Bool) (isCall : Bool) :
    ∃ s ≤ 2 * S'.length + 2,
      (flip bind (TM2.step (mkDriverProg hCtrl M_sub initPrefix)))^[s]
        (some ⟨some (if isCall then .inr 5 else .inr 3), driverV0 hCtrl M_sub,
          Function.update (Function.update
            (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
            (.inl (.inl hCtrl.tm.k₁)) (S'.map hCtrl.outputAlphabet.invFun))
            (.inr none) []⟩) =
        some ⟨some (if isCall then .inr 7 else .inl (.inl hCtrl.tm.main)), driverV0 hCtrl M_sub,
          Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
            (.inl (.inl hCtrl.tm.k₀)) (S'.map hCtrl.inputAlphabet.invFun)⟩ := by
  let prog := mkDriverProg hCtrl M_sub initPrefix
  let v₀ := driverV0 hCtrl M_sub
  let S₀ := driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev
  let l₁ : DriverLab hCtrl.tm.Λ M_sub.tm.Λ := if isCall then .inr 5 else .inr 3
  let l₂ : DriverLab hCtrl.tm.Λ M_sub.tm.Λ := if isCall then .inr 6 else .inr 4
  let lEnd : DriverLab hCtrl.tm.Λ M_sub.tm.Λ :=
    if isCall then .inr 7 else .inl (.inl hCtrl.tm.main)
  have h1 := exists_iterate_transferStmt prog (.inl (.inl hCtrl.tm.k₁)) (.inr none)
    (fun h ↦ nomatch h) hCtrl.outputAlphabet (fun s ↦ s.2.2.1)
    (fun o ↦ (hCtrl.tm.initialState, M_sub.tm.initialState, o, none, none))
    v₀ (fun _ ↦ rfl) rfl l₁ (some l₂) (some false) (fun _ ↦ rfl)
    (by cases isCall <;> rfl) S₀ (S'.map hCtrl.outputAlphabet.invFun) []
  have hmap1 : (S'.map hCtrl.outputAlphabet.invFun).reverse.map hCtrl.outputAlphabet ++ [] =
      S'.reverse := by
    simp [← List.map_reverse]
  rw [hmap1, List.length_map] at h1
  have hstk_mid :
      Function.update (Function.update S₀ (.inl (.inl hCtrl.tm.k₁)) []) (.inr none) S'.reverse =
      Function.update (Function.update S₀ (.inr none) S'.reverse) (.inl (.inl hCtrl.tm.k₀)) [] := by
    funext k
    rcases k with ((k | _) | (_ | (_ | _)))
    · by_cases hk1 : k = hCtrl.tm.k₁ <;> by_cases hk0 : k = hCtrl.tm.k₀ <;> simp [hk1, hk0, S₀]
    · rfl
    · simp
    · rfl
    · rfl
  rw [hstk_mid] at h1
  have h2 := exists_iterate_transferStmt prog (.inr none) (.inl (.inl hCtrl.tm.k₀))
    (fun h ↦ nomatch h) hCtrl.inputAlphabet.symm (fun s ↦ s.2.2.2.1)
    (fun o ↦ (hCtrl.tm.initialState, M_sub.tm.initialState, none, o, none))
    v₀ (fun _ ↦ rfl) rfl l₂ (some lEnd) (sampleOpt (hCtrl.tm.Γ hCtrl.tm.k₀)) sampleOpt_isSome
    (by cases isCall <;> rfl) S₀ S'.reverse []
  have hmap2 : S'.reverse.reverse.map hCtrl.inputAlphabet.symm ++ [] =
      S'.map hCtrl.inputAlphabet.invFun := by simp [Equiv.invFun_as_coe]
  rw [hmap2, List.length_reverse] at h2
  have hstk_end :
      Function.update (Function.update S₀ (.inr none) []) (.inl (.inl hCtrl.tm.k₀))
        (S'.map hCtrl.inputAlphabet.invFun) =
      Function.update S₀ (.inl (.inl hCtrl.tm.k₀)) (S'.map hCtrl.inputAlphabet.invFun) := by
    funext k
    rcases k with ((k | _) | (_ | (_ | _)))
    · by_cases hk0 : k = hCtrl.tm.k₀ <;> simp [hk0]
    · rfl
    · simp [S₀]
    · rfl
    · rfl
  rw [hstk_end] at h2
  rcases exists_iterate_trans h1 h2 with ⟨s, hs, hev⟩
  exact ⟨s, hs.trans (by omega), hev⟩

private lemma driver_runCtrl_round {ctrl : List Bool → List Bool}
    (hCtrl : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ctrl)
    (M_sub : TM2ComputableAux Bool Bool) (initPrefix : List Bool)
    (S qRev : List Bool) :
    ∃ s ≤ hCtrl.time.eval S.length,
      (flip bind (TM2.step (mkDriverProg hCtrl M_sub initPrefix)))^[s]
        (some ⟨some (.inl (.inl hCtrl.tm.main)), driverV0 hCtrl M_sub,
          Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
            (.inl (.inl hCtrl.tm.k₀)) (S.map hCtrl.inputAlphabet.invFun)⟩) =
        some ⟨some (.inr 1), driverV0 hCtrl M_sub,
          Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
            (.inl (.inl hCtrl.tm.k₁)) ((ctrl S).map hCtrl.outputAlphabet.invFun)⟩ := by
  let prog := mkDriverProg hCtrl M_sub initPrefix
  let injK₁ : hCtrl.tm.K → DriverK hCtrl.tm.K M_sub.tm.K := fun x ↦ .inl (.inl x)
  let injΛ₁ : hCtrl.tm.Λ → DriverLab hCtrl.tm.Λ M_sub.tm.Λ := fun x ↦ .inl (.inl x)
  let mkStk₁ : (∀ k, List (hCtrl.tm.Γ k)) →
      ∀ k', List (driverSym hCtrl.tm.Γ M_sub.tm.Γ k') :=
    fun St ↦ fun
      | .inl (.inl k) => St k
      | .inl (.inr _) => []
      | .inr none => []
      | .inr (some false) => qRev
      | .inr (some true) => []
  let init₁ : TM2.Cfg hCtrl.tm.Γ hCtrl.tm.Λ hCtrl.tm.σ :=
    initList hCtrl.tm (S.map hCtrl.inputAlphabet.invFun)
  let halt₁ : TM2.Cfg hCtrl.tm.Γ hCtrl.tm.Λ hCtrl.tm.σ :=
    haltList hCtrl.tm ((ctrl S).map hCtrl.outputAlphabet.invFun)
  have hout := hCtrl.outputsFun S
  have hit := iterate_liftStmt injK₁ injΛ₁ (some (.inr 1))
    (fun s ↦ s.1) (fun s v ↦ (v, s.2))
    (fun v ↦ (v, M_sub.tm.initialState, none, none, none))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
    (fun St k u ↦ by
      funext j
      rcases j with ((k' | _) | (_ | (_ | _)))
      · by_cases hk : k' = k <;> simp [mkStk₁, injK₁, hk]
      · rfl
      · rfl
      · rfl
      · rfl)
    (hCtrl.tm.m : hCtrl.tm.Λ → TM2.Stmt (fun k ↦ driverSym hCtrl.tm.Γ M_sub.tm.Γ (injK₁ k))
      hCtrl.tm.Λ hCtrl.tm.σ) prog (fun _ ↦ rfl) hout.steps (by exact hout.evals_in_steps)
  have hstart : liftCfg injK₁ injΛ₁ (some (.inr 1))
      (fun v ↦ (v, M_sub.tm.initialState, none, none, none)) mkStk₁ init₁ =
      ⟨some (.inl (.inl hCtrl.tm.main)), driverV0 hCtrl M_sub,
        Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
          (.inl (.inl hCtrl.tm.k₀)) (S.map hCtrl.inputAlphabet.invFun)⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, init₁, initList]
        by_cases hk : k = hCtrl.tm.k₀
        · subst hk; simp
        · simp [hk]
      | .inl (.inr _) | .inr none | .inr (some false) | .inr (some true) => rfl
  have hend : liftCfg injK₁ injΛ₁ (some (.inr 1))
      (fun v ↦ (v, M_sub.tm.initialState, none, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr 1), driverV0 hCtrl M_sub,
        Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
          (.inl (.inl hCtrl.tm.k₁)) ((ctrl S).map hCtrl.outputAlphabet.invFun)⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList]
        by_cases hk : k = hCtrl.tm.k₁
        · subst hk; simp
        · simp [hk]
      | .inl (.inr _) | .inr none | .inr (some false) | .inr (some true) => rfl
  have hit' : (flip bind (TM2.step prog))^[hout.steps]
      (some (liftCfg injK₁ injΛ₁ (some (.inr 1))
        (fun v ↦ (v, M_sub.tm.initialState, none, none, none)) mkStk₁ init₁)) =
      some (liftCfg injK₁ injΛ₁ (some (.inr 1))
        (fun v ↦ (v, M_sub.tm.initialState, none, none, none)) mkStk₁ halt₁) := hit
  rw [hstart, hend] at hit'
  exact ⟨hout.steps, by simpa only [id_eq] using hout.steps_le_m, hit'⟩

private lemma driver_call_sub {ctrl : List Bool → List Bool}
    (hCtrl : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ctrl)
    (M_sub : TM2ComputableAux Bool Bool) (initPrefix : List Bool)
    (S' qRev : List Bool) (b : Bool) (tSub : ℕ)
    (hSub : TM2OutputsInTime M_sub.tm (qRev.reverse.map M_sub.inputAlphabet.invFun)
      (some ((encodeBool b).map M_sub.outputAlphabet.invFun)) tSub) :
    ∃ s ≤ qRev.length + tSub + S'.length + 3,
      (flip bind (TM2.step (mkDriverProg hCtrl M_sub initPrefix)))^[s]
        (some ⟨some (.inr 7), driverV0 hCtrl M_sub,
          Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
            (.inl (.inl hCtrl.tm.k₀)) (S'.map hCtrl.inputAlphabet.invFun)⟩) =
        some (if b then
          ⟨none, driverV0 hCtrl M_sub,
            Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) [])
              (.inr (some true)) [true]⟩
        else
          ⟨some (.inl (.inl hCtrl.tm.main)), driverV0 hCtrl M_sub,
            Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) [])
              (.inl (.inl hCtrl.tm.k₀)) (S'.map hCtrl.inputAlphabet.invFun)⟩) := by
  let prog := mkDriverProg hCtrl M_sub initPrefix
  let v₀ := driverV0 hCtrl M_sub
  let emptyS := driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) []
  let injK₂ : M_sub.tm.K → DriverK hCtrl.tm.K M_sub.tm.K := fun x ↦ .inl (.inr x)
  let injΛ₂ : M_sub.tm.Λ → DriverLab hCtrl.tm.Λ M_sub.tm.Λ := fun x ↦ .inl (.inr x)
  let S_hold := Function.update emptyS (.inl (.inl hCtrl.tm.k₀))
    (S'.map hCtrl.inputAlphabet.invFun)
  have hstart_eq :
      Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
        (.inl (.inl hCtrl.tm.k₀)) (S'.map hCtrl.inputAlphabet.invFun) =
      Function.update (Function.update S_hold (.inr (some false)) qRev)
        (.inl (.inr M_sub.tm.k₀)) [] := by
    funext k
    rcases k with ((k | k) | (_ | (_ | _)))
    · by_cases hk : k = hCtrl.tm.k₀ <;> simp [S_hold, emptyS, hk]
    · by_cases hk : k = M_sub.tm.k₀ <;> simp [S_hold, emptyS, hk]
    · rfl
    · simp [S_hold, emptyS]
    · rfl
  have hload := exists_iterate_transferStmt prog (.inr (some false)) (.inl (.inr M_sub.tm.k₀))
    (fun h ↦ nomatch h) M_sub.inputAlphabet.symm (fun s ↦ s.2.2.2.2)
    (fun o ↦ (hCtrl.tm.initialState, M_sub.tm.initialState, none, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr 7) (some (injΛ₂ M_sub.tm.main))
    (sampleOpt (M_sub.tm.Γ M_sub.tm.k₀)) sampleOpt_isSome rfl S_hold qRev []
  rw [← hstart_eq] at hload
  have hqmap : qRev.reverse.map M_sub.inputAlphabet.symm ++ [] =
      qRev.reverse.map M_sub.inputAlphabet.invFun := by simp [Equiv.invFun_as_coe]
  rw [hqmap] at hload
  let mkStk₂ : (∀ k, List (M_sub.tm.Γ k)) →
      ∀ k', List (driverSym hCtrl.tm.Γ M_sub.tm.Γ k') :=
    fun St ↦ fun
      | .inl (.inl k) => S_hold (.inl (.inl k))
      | .inl (.inr k) => St k
      | .inr _ => []
  let init₂ : TM2.Cfg M_sub.tm.Γ M_sub.tm.Λ M_sub.tm.σ :=
    initList M_sub.tm (qRev.reverse.map M_sub.inputAlphabet.invFun)
  let halt₂ : TM2.Cfg M_sub.tm.Γ M_sub.tm.Λ M_sub.tm.σ :=
    haltList M_sub.tm ((encodeBool b).map M_sub.outputAlphabet.invFun)
  have hit := iterate_liftStmt injK₂ injΛ₂ (some (.inr 8))
    (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
    (fun v ↦ (hCtrl.tm.initialState, v, none, none, none))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
    (fun St k u ↦ by
      funext j
      rcases j with ((_ | k') | _)
      · rfl
      · by_cases hk : k' = k <;> simp [mkStk₂, injK₂, hk]
      · rfl)
    (M_sub.tm.m : M_sub.tm.Λ → TM2.Stmt (fun k ↦ driverSym hCtrl.tm.Γ M_sub.tm.Γ (injK₂ k))
      M_sub.tm.Λ M_sub.tm.σ) prog (fun _ ↦ rfl) hSub.steps (by exact hSub.evals_in_steps)
  have hmid_eq :
      (⟨some (injΛ₂ M_sub.tm.main), v₀,
        Function.update (Function.update S_hold (.inr (some false)) []) (.inl (.inr M_sub.tm.k₀))
          (qRev.reverse.map M_sub.inputAlphabet.invFun)⟩ :
        TM2.Cfg (driverSym hCtrl.tm.Γ M_sub.tm.Γ) (DriverLab hCtrl.tm.Λ M_sub.tm.Λ) _) =
      liftCfg injK₂ injΛ₂ (some (.inr 8))
        (fun v ↦ (hCtrl.tm.initialState, v, none, none, none)) mkStk₂ init₂ :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) => by simp [liftCfg, mkStk₂]
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, init₂, initList]
        by_cases hk : k = M_sub.tm.k₀
        · subst hk; simp
        · simp [hk, S_hold, emptyS]
      | .inr none | .inr (some false) | .inr (some true) => by
        simp [liftCfg, mkStk₂, S_hold, emptyS]
  rw [hmid_eq] at hload
  have hrun : ∃ s ≤ tSub,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ (some (.inr 8))
          (fun v ↦ (hCtrl.tm.initialState, v, none, none, none)) mkStk₂ init₂)) =
        some ⟨some (.inr 8), v₀,
          Function.update S_hold (.inl (.inr M_sub.tm.k₁)) [M_sub.outputAlphabet.invFun b]⟩ := by
    have hit' : (flip bind (TM2.step prog))^[hSub.steps]
        (some (liftCfg injK₂ injΛ₂ (some (.inr 8))
          (fun v ↦ (hCtrl.tm.initialState, v, none, none, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ (some (.inr 8))
          (fun v ↦ (hCtrl.tm.initialState, v, none, none, none)) mkStk₂ halt₂) := hit
    refine ⟨hSub.steps, hSub.steps_le_m, hit'.trans (congrArg some (cfg_ext rfl rfl fun k ↦ ?_))⟩
    rcases k with ((_ | k) | (_ | (_ | _)))
    · simp [liftCfg, mkStk₂]
    · dsimp only [liftCfg, mkStk₂, halt₂, haltList, encodeBool, List.map_singleton]
      by_cases hk : k = M_sub.tm.k₁
      · subst hk; simp
      · simp [hk, S_hold, emptyS]
    · simp [liftCfg, mkStk₂, S_hold, emptyS]
    · simp [liftCfg, mkStk₂, S_hold, emptyS]
    · simp [liftCfg, mkStk₂, S_hold, emptyS]
  have h12 := exists_iterate_trans hload hrun
  have hchk_stk :
      Function.update (Function.update S_hold (.inl (.inr M_sub.tm.k₁))
          [M_sub.outputAlphabet.symm b])
        (.inl (.inr M_sub.tm.k₁)) [] = S_hold := by
    funext k
    rcases k with ((_ | k) | _)
    · rfl
    · by_cases hk : k = M_sub.tm.k₁ <;> simp [S_hold, emptyS, hk]
    · rfl
  cases b with
  | false =>
    have hchk : ∃ s ≤ 1,
        (flip bind (TM2.step prog))^[s]
          (some ⟨some (.inr 8), v₀,
            Function.update S_hold (.inl (.inr M_sub.tm.k₁))
              [M_sub.outputAlphabet.invFun false]⟩) =
          some ⟨some (.inl (.inl hCtrl.tm.main)), v₀, S_hold⟩ := by
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (prog (.inr 8)) v₀ _) = _
      simp only [prog, mkDriverProg, TM2.stepAux, Function.update_self, List.head?_cons,
        Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.getD_some,
        Bool.cond_false, List.tail_cons]
      exact congrArg some (cfg_ext rfl rfl (congrFun hchk_stk))
    rcases exists_iterate_trans h12 hchk with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by omega), hev⟩
  | true =>
    have hchk : ∃ s ≤ 1,
        (flip bind (TM2.step prog))^[s]
          (some ⟨some (.inr 8), v₀,
            Function.update S_hold (.inl (.inr M_sub.tm.k₁))
              [M_sub.outputAlphabet.invFun true]⟩) =
          some ⟨some (.inr 9), v₀, S_hold⟩ := by
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (prog (.inr 8)) v₀ _) = _
      simp only [prog, mkDriverProg, TM2.stepAux, Function.update_self, List.head?_cons,
        Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.getD_some,
        Bool.cond_true, List.tail_cons]
      exact congrArg some (cfg_ext rfl rfl (congrFun hchk_stk))
    have hdr := driver_drainTrue hCtrl M_sub initPrefix (S'.map hCtrl.inputAlphabet.invFun)
    rw [List.length_map] at hdr
    rcases exists_iterate_trans (exists_iterate_trans h12 hchk) hdr with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by omega), hev⟩

private lemma driver_parseTag_call {ctrl : List Bool → List Bool}
    (hCtrl : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ctrl)
    (M_sub : TM2ComputableAux Bool Bool) (initPrefix : List Bool) (S' qRev : List Bool) :
    ∃ s ≤ 1,
      (flip bind (TM2.step (mkDriverProg hCtrl M_sub initPrefix)))^[s]
        (some ⟨some (.inr 1), driverV0 hCtrl M_sub,
          Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
            (.inl (.inl hCtrl.tm.k₁))
            ((packCtrlPacket (.call S')).map hCtrl.outputAlphabet.invFun)⟩) =
        some ⟨some (.inr 5), driverV0 hCtrl M_sub,
          Function.update (Function.update
            (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
            (.inl (.inl hCtrl.tm.k₁)) (S'.map hCtrl.outputAlphabet.invFun))
            (.inr none) []⟩ := by
  refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
  change some (TM2.stepAux (mkDriverProg hCtrl M_sub initPrefix (.inr 1)) _ _) = _
  rw [packCtrlPacket_call]
  simp only [List.map_cons, mkDriverProg, TM2.stepAux, Function.update_self, List.head?_cons,
    Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.getD_some,
    Bool.cond_false, Bool.cond_true, List.tail_cons, Function.update_idem]
  refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
  rcases k with ((k | _) | (_ | (_ | _)))
  · by_cases hk : k = hCtrl.tm.k₁ <;> simp [hk]
  · rfl
  · simp
  · rfl
  · rfl

private lemma driver_exec_rounds {ctrl : List Bool → List Bool}
    (hCtrl : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ctrl)
    (M_sub : TM2ComputableAux Bool Bool) (initPrefix : List Bool)
    {oracle : List Bool → Bool} {validQuery : List Bool → Prop} {callCost : List Bool → ℕ}
    (hSub : ∀ q, validQuery q →
      Nonempty (TM2OutputsInTime M_sub.tm (q.map M_sub.inputAlphabet.invFun)
        (some ((encodeBool (oracle q)).map M_sub.outputAlphabet.invFun)) (callCost q)))
    {L_max : ℕ} {S qRev : List Bool} {ans : Bool} {R C : ℕ}
    (hexec : BitCtrlExec ctrl oracle validQuery callCost L_max S qRev ans R C) :
    ∃ s ≤ R * (hCtrl.time.eval L_max + 3 * hCtrl.outputBoundPoly.eval L_max + 8) + 2 * C,
      (flip bind (TM2.step (mkDriverProg hCtrl M_sub initPrefix)))^[s]
        (some ⟨some (.inl (.inl hCtrl.tm.main)), driverV0 hCtrl M_sub,
          Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
            (.inl (.inl hCtrl.tm.k₀)) (S.map hCtrl.inputAlphabet.invFun)⟩) =
        some ⟨none, driverV0 hCtrl M_sub,
          Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) [])
            (.inr (some true)) [ans]⟩ := by
  induction hexec with
  | @halt S hslen hctrl =>
    have hctrl' : ctrl S = packCtrlPacket .halt := unpackCtrlPacket_eq_some_iff.mp hctrl
    have hrun := driver_runCtrl_round hCtrl M_sub initPrefix S []
    rw [hctrl'] at hrun
    have ht_le : hCtrl.time.eval S.length ≤ hCtrl.time.eval L_max :=
      hCtrl.time.monotone_eval_nat hslen
    have htag : ∃ s ≤ 1,
        (flip bind (TM2.step (mkDriverProg hCtrl M_sub initPrefix)))^[s]
          (some ⟨some (.inr 1), driverV0 hCtrl M_sub,
            Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) [])
              (.inl (.inl hCtrl.tm.k₁))
              ((packCtrlPacket .halt).map hCtrl.outputAlphabet.invFun)⟩) =
          some ⟨none, driverV0 hCtrl M_sub,
            Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) [])
              (.inr (some true)) [false]⟩ := by
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (mkDriverProg hCtrl M_sub initPrefix (.inr 1)) _ _) = _
      rw [packCtrlPacket_halt]
      simp only [List.map_cons, List.map_nil, mkDriverProg, TM2.stepAux, Function.update_self,
        List.head?_cons, Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply,
        Option.getD_some, Bool.cond_true, List.tail_cons]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      rcases k with ((k | _) | (_ | (_ | _)))
      · by_cases hk : k = hCtrl.tm.k₁ <;> simp [hk]
      · rfl
      · rfl
      · rfl
      · simp
    rcases exists_iterate_trans hrun htag with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by omega), hev⟩
  | @emit S S' chunk qRev ans R' C' hslen hctrl _ ih =>
    have hctrl' : ctrl S = packCtrlPacket (.emit chunk S') :=
      unpackCtrlPacket_eq_some_iff.mp hctrl
    have hrun := driver_runCtrl_round hCtrl M_sub initPrefix S qRev
    have hout_len :
        (packCtrlPacket (.emit chunk S')).length ≤ hCtrl.outputBoundPoly.eval L_max := by
      have h1 : (ctrl S).length ≤ hCtrl.outputBoundPoly.eval S.length := hCtrl.length_output_le S
      rw [hctrl'] at h1
      exact h1.trans (hCtrl.outputBoundPoly.monotone_eval_nat hslen)
    have hS'_len : S'.length ≤ hCtrl.outputBoundPoly.eval L_max := by
      rw [packCtrlPacket_emit] at hout_len
      simp only [List.length_cons, List.length_append] at hout_len
      omega
    rw [hctrl'] at hrun
    have ht_le : hCtrl.time.eval S.length ≤ hCtrl.time.eval L_max :=
      hCtrl.time.monotone_eval_nat hslen
    have htag : ∃ s ≤ 1,
        (flip bind (TM2.step (mkDriverProg hCtrl M_sub initPrefix)))^[s]
          (some ⟨some (.inr 1), driverV0 hCtrl M_sub,
            Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
              (.inl (.inl hCtrl.tm.k₁))
              ((packCtrlPacket (.emit chunk S')).map hCtrl.outputAlphabet.invFun)⟩) =
          some ⟨some (.inr 2), driverV0 hCtrl M_sub,
            Function.update (driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) qRev)
              (.inl (.inl hCtrl.tm.k₁))
              (((chunk.flatMap fun b ↦ [true, b]) ++ (false :: S')).map
                hCtrl.outputAlphabet.invFun)⟩ := by
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (mkDriverProg hCtrl M_sub initPrefix (.inr 1)) _ _) = _
      rw [packCtrlPacket_emit]
      simp only [List.map_cons, mkDriverProg, TM2.stepAux, Function.update_self, List.head?_cons,
        Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.getD_some,
        Bool.cond_false, List.tail_cons, Function.update_idem]
    have hread := driver_readEmitPairs hCtrl M_sub initPrefix chunk S' qRev
    have hrev := driver_revState hCtrl M_sub initPrefix S' (chunk.reverse ++ qRev) false
    simp only [Bool.false_eq_true, ↓reduceIte] at hrev
    rcases exists_iterate_trans
      (exists_iterate_trans (exists_iterate_trans hrun htag) hread)
      (exists_iterate_trans hrev ih) with ⟨s, hs, hev⟩
    refine ⟨s, hs.trans ?_, hev⟩
    have hmul : (R' + 1) * (hCtrl.time.eval L_max + 3 * hCtrl.outputBoundPoly.eval L_max + 8) =
        R' * (hCtrl.time.eval L_max + 3 * hCtrl.outputBoundPoly.eval L_max + 8) +
          (hCtrl.time.eval L_max + 3 * hCtrl.outputBoundPoly.eval L_max + 8) := by ring
    rw [hmul]
    omega
  | @call_true S S' qRev hslen _ hctrl hvalid hor =>
    have hctrl' : ctrl S = packCtrlPacket (.call S') := unpackCtrlPacket_eq_some_iff.mp hctrl
    have hrun := driver_runCtrl_round hCtrl M_sub initPrefix S qRev
    rw [hctrl'] at hrun
    have ht_le : hCtrl.time.eval S.length ≤ hCtrl.time.eval L_max :=
      hCtrl.time.monotone_eval_nat hslen
    have hS'_le : S'.length ≤ hCtrl.outputBoundPoly.eval L_max := by
      have h1 : (ctrl S).length ≤ hCtrl.outputBoundPoly.eval S.length := hCtrl.length_output_le S
      rw [hctrl', packCtrlPacket_call] at h1
      have h2 := h1.trans (hCtrl.outputBoundPoly.monotone_eval_nat hslen)
      simp only [List.length_cons] at h2
      omega
    have htag := driver_parseTag_call hCtrl M_sub initPrefix S' qRev
    have hrev := driver_revState hCtrl M_sub initPrefix S' qRev true
    simp only [↓reduceIte] at hrev
    have hsubOut := Classical.choice (hSub qRev.reverse hvalid)
    rw [hor] at hsubOut
    have hcall := driver_call_sub hCtrl M_sub initPrefix S' qRev true (callCost qRev.reverse)
      hsubOut
    simp only [↓reduceIte] at hcall
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hrun htag) hrev) hcall
      with ⟨s, hs, hev⟩
    refine ⟨s, hs.trans ?_, hev⟩
    rw [Nat.one_mul]
    omega
  | @call_false S S' qRev ans R' C' hslen hctrl hvalid hor _ ih =>
    have hctrl' : ctrl S = packCtrlPacket (.call S') := unpackCtrlPacket_eq_some_iff.mp hctrl
    have hrun := driver_runCtrl_round hCtrl M_sub initPrefix S qRev
    rw [hctrl'] at hrun
    have ht_le : hCtrl.time.eval S.length ≤ hCtrl.time.eval L_max :=
      hCtrl.time.monotone_eval_nat hslen
    have hS'_le : S'.length ≤ hCtrl.outputBoundPoly.eval L_max := by
      have h1 : (ctrl S).length ≤ hCtrl.outputBoundPoly.eval S.length := hCtrl.length_output_le S
      rw [hctrl', packCtrlPacket_call] at h1
      have h2 := h1.trans (hCtrl.outputBoundPoly.monotone_eval_nat hslen)
      simp only [List.length_cons] at h2
      omega
    have htag := driver_parseTag_call hCtrl M_sub initPrefix S' qRev
    have hrev := driver_revState hCtrl M_sub initPrefix S' qRev true
    simp only [↓reduceIte] at hrev
    have hsubOut := Classical.choice (hSub qRev.reverse hvalid)
    rw [hor] at hsubOut
    have hcall := driver_call_sub hCtrl M_sub initPrefix S' qRev false (callCost qRev.reverse)
      hsubOut
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    rcases exists_iterate_trans
      (exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hrun htag) hrev) hcall) ih
      with ⟨s, hs, hev⟩
    refine ⟨s, hs.trans ?_, hev⟩
    have hmul : (R' + 1) * (hCtrl.time.eval L_max + 3 * hCtrl.outputBoundPoly.eval L_max + 8) =
        R' * (hCtrl.time.eval L_max + 3 * hCtrl.outputBoundPoly.eval L_max + 8) +
          (hCtrl.time.eval L_max + 3 * hCtrl.outputBoundPoly.eval L_max + 8) := by ring
    rw [hmul]
    omega

/-- **Streaming Turing Reduction Splicing Theorem**: given a polynomial-time streaming controller
`ctrl : List Bool → List Bool`, an initial state prefix `initPrefix`, and a subroutine machine
`M_sub : TM2ComputableAux Bool Bool`, there exists a single multi-stack machine
`M_tot : TM2ComputableAux Bool Bool` together with a polynomial round-overhead envelope
`pRound : Polynomial ℕ` such that every `BitCtrlExec` execution from `initPrefix ++ w` produces
the exact Boolean answer `ans` on `w` in at most `1 + R * pRound.eval L_max + 2 * C` steps. -/
theorem exists_streaming_tm2 {ctrl : List Bool → List Bool}
    (hCtrlP : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) ctrl)
    (initPrefix : List Bool) (M_sub : TM2ComputableAux Bool Bool) :
    ∃ (M_tot : TM2ComputableAux Bool Bool) (pRound : Polynomial ℕ),
      ∀ {oracle : List Bool → Bool} {validQuery : List Bool → Prop} {callCost : List Bool → ℕ},
        (∀ q, validQuery q →
          Nonempty (TM2OutputsInTime M_sub.tm (q.map M_sub.inputAlphabet.invFun)
            (some ((encodeBool (oracle q)).map M_sub.outputAlphabet.invFun)) (callCost q))) →
        ∀ {w : List Bool} {L_max : ℕ} {ans : Bool} {R C : ℕ},
          BitCtrlExec ctrl oracle validQuery callCost L_max (initPrefix ++ w) [] ans R C →
          Nonempty (TM2OutputsInTime M_tot.tm (w.map M_tot.inputAlphabet.invFun)
            (some ((encodeBool ans).map M_tot.outputAlphabet.invFun))
            (1 + R * pRound.eval L_max + 2 * C)) := by
  rw [computableInPolyTime_iff] at hCtrlP
  rcases hCtrlP with ⟨hCtrl⟩
  let _ := hCtrl.tm.kFin; let _ := M_sub.tm.kFin
  let _ := hCtrl.tm.ΛFin; let _ := M_sub.tm.ΛFin
  let _ := hCtrl.tm.σFin; let _ := M_sub.tm.σFin
  let _ := hCtrl.tm.Γk₀Fin; let _ := M_sub.tm.Γk₀Fin
  let Γ' := driverSym hCtrl.tm.Γ M_sub.tm.Γ
  let Λ' := DriverLab hCtrl.tm.Λ M_sub.tm.Λ
  let σ' := DriverSt hCtrl.tm.σ M_sub.tm.σ (hCtrl.tm.Γ hCtrl.tm.k₀) (M_sub.tm.Γ M_sub.tm.k₀)
  let v₀ := driverV0 hCtrl M_sub
  let prog := mkDriverProg hCtrl M_sub initPrefix
  let instΓk₀ : Fintype (Γ' (.inl (.inl hCtrl.tm.k₀))) := hCtrl.tm.Γk₀Fin
  let M_tot : TM2ComputableAux Bool Bool :=
    { tm := { K := DriverK hCtrl.tm.K M_sub.tm.K,
              k₀ := .inl (.inl hCtrl.tm.k₀), k₁ := .inr (some true), Γ := Γ',
              Λ := Λ', main := .inr 0, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := hCtrl.inputAlphabet
      outputAlphabet := Equiv.refl Bool }
  let pRound : Polynomial ℕ :=
    hCtrl.time + Polynomial.C 3 * hCtrl.outputBoundPoly + Polynomial.C 8
  refine ⟨M_tot, pRound, fun {oracle validQuery callCost} hSub {w L_max ans R C} hexec ↦ ?_⟩
  let emptyS := driverBaseStk (Γ₁ := hCtrl.tm.Γ) (Γ₂ := M_sub.tm.Γ) []
  have hinit_step : ∃ s ≤ 1,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀,
          Function.update emptyS (.inl (.inl hCtrl.tm.k₀)) (w.map hCtrl.inputAlphabet.invFun)⟩) =
        some ⟨some (.inl (.inl hCtrl.tm.main)), v₀,
          Function.update emptyS (.inl (.inl hCtrl.tm.k₀))
            ((initPrefix ++ w).map hCtrl.inputAlphabet.invFun)⟩ := by
    refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
    dsimp only [prog, mkDriverProg]
    rw [stepAux_pushRevListStmt]
    dsimp only [TM2.stepAux]
    rw [Function.update_self, Function.update_idem, List.reverse_reverse, ← List.map_append]
  have hrounds := driver_exec_rounds hCtrl M_sub initPrefix hSub hexec
  rcases exists_iterate_trans hinit_step hrounds with ⟨s, hs, hev⟩
  have hp_eval : pRound.eval L_max =
      hCtrl.time.eval L_max + 3 * hCtrl.outputBoundPoly.eval L_max + 8 := by
    simp [pRound]
  have hs_bound : s ≤ 1 + R * pRound.eval L_max + 2 * C := by
    rw [hp_eval]; omega
  exact ⟨@outputsInTimeOfExists (DriverK hCtrl.tm.K M_sub.tm.K) _ _
    (.inl (.inl hCtrl.tm.k₀)) (.inr (some true)) Γ' instΓk₀
    Λ' _ (.inr 0) σ' _ v₀ prog (w.map hCtrl.inputAlphabet.invFun) [ans]
    (1 + R * pRound.eval L_max + 2 * C)
    ⟨some (.inr 0), v₀,
      Function.update emptyS (.inl (.inl hCtrl.tm.k₀)) (w.map hCtrl.inputAlphabet.invFun)⟩
    ⟨none, v₀, Function.update emptyS (.inr (some true)) [ans]⟩
    ⟨rfl, rfl, by simp, fun k hk ↦ by
      rcases k with ((k | _) | (_ | (_ | _)))
      · simp [hk, emptyS]
      · rfl
      · rfl
      · rfl
      · rfl⟩
    ⟨rfl, rfl, by simp, fun k hk ↦ by
      rcases k with ((_ | _) | (_ | (_ | _)))
      · rfl
      · rfl
      · rfl
      · rfl
      · exact False.elim (hk rfl)⟩
    ⟨s, hs_bound, hev⟩⟩

end Computability
