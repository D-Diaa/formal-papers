module

public import PaperLib.Computability.ParameterizedComplexity.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Clocked
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Downey–Fellows–Cygan FPT–Kernelization Equivalence

Formalizes the classical equivalence between fixed-parameter tractability and decidability plus
polynomial-time kernelization over finite alphabets, proved constructively under standard Lean
axioms via a clocked polynomial-time `FinTM2` simulator (forward direction) and a primitive
recursive universal step simulator with unbounded minimization (converse direction).

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.IsFixedParameterTractable`
- `PaperLib.Computability.SchaeferHolantKernel.IsDecidableLanguage`
- `PaperLib.Computability.SchaeferHolantKernel.IsKernelization`

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.existsKernelization_of_inFPT`
- `PaperLib.Computability.SchaeferHolantKernel.inFPT_of_kernelization_of_decidable`
- `PaperLib.Computability.SchaeferHolantKernel.fpt_iff_decidable_existsKernelization`

## References

- R. G. Downey and M. R. Fellows, *Fundamentals of Parameterized Complexity*, Texts in Computer
  Science, Springer (2013), Ch. 2, ISBN 978-1-4471-5558-4, doi:10.1007/978-1-4471-5559-1.
- M. Cygan et al., *Parameterized Algorithms*, Springer (2015), Ch. 2, ISBN 978-3-319-21274-6,
  doi:10.1007/978-3-319-21275-3.
-/

public section

open Turing Computability StateTransition

namespace PaperLib.Computability.SchaeferHolantKernel

/-- A parameterized problem `L ⊆ α` is fixed-parameter tractable relative to `(ea, κ)`. -/
def IsFixedParameterTractable {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) : Prop :=
  InFPT ea κ L

/-- Definitional unfolding of `IsFixedParameterTractable`. -/
theorem isFixedParameterTractable_def {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) :
    IsFixedParameterTractable ea κ L = InFPT ea κ L := by rfl

/-- Characterization of `IsFixedParameterTractable`. -/
@[simp, grind =]
theorem isFixedParameterTractable_iff {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α} :
    IsFixedParameterTractable ea κ L ↔ InFPT ea κ L := by rfl

/-- A language `L ⊆ α` is decidable relative to `ea` via a total `TM2Computable` word decider. -/
def IsDecidableLanguage {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ d : List αΓ → Bool, (∀ x : α, x ∈ L ↔ d (ea x) = true) ∧
    Nonempty (TM2Computable (id : List αΓ → List αΓ) encodeBool d)

/-- Definitional unfolding of `IsDecidableLanguage`. -/
theorem isDecidableLanguage_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsDecidableLanguage ea L = (∃ d : List αΓ → Bool, (∀ x : α, x ∈ L ↔ d (ea x) = true) ∧
      Nonempty (TM2Computable (id : List αΓ → List αΓ) encodeBool d)) := by rfl

/-- Characterization of `IsDecidableLanguage`. -/
@[grind =]
theorem isDecidableLanguage_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsDecidableLanguage ea L ↔ ∃ d : List αΓ → Bool, (∀ x : α, x ∈ L ↔ d (ea x) = true) ∧
      Nonempty (TM2Computable (id : List αΓ → List αΓ) encodeBool d) := by rfl

/-- A polynomial-time kernelization `K : α → α` for `(ea, κ, L)`. -/
def IsKernelization {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) (K : α → α) :
    Prop :=
  ComputableInPolyTime ea ea K ∧ (∀ x : α, K x ∈ L ↔ x ∈ L) ∧
  ∃ g : ℕ → ℕ, _root_.Computable g ∧ ∀ x : α, (ea (K x)).length ≤ g (κ x)

/-- Definitional unfolding of `IsKernelization`. -/
theorem isKernelization_def {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) (K : α → α) :
    IsKernelization ea κ L K = (ComputableInPolyTime ea ea K ∧ (∀ x : α, K x ∈ L ↔ x ∈ L) ∧
      ∃ g : ℕ → ℕ, _root_.Computable g ∧ ∀ x : α, (ea (K x)).length ≤ g (κ x)) := by rfl

/-- Characterization of `IsKernelization`. -/
@[grind =]
theorem isKernelization_iff {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α} {K : α → α} :
    IsKernelization ea κ L K ↔ ComputableInPolyTime ea ea K ∧ (∀ x : α, K x ∈ L ↔ x ∈ L) ∧
      ∃ g : ℕ → ℕ, _root_.Computable g ∧ ∀ x : α, (ea (K x)).length ≤ g (κ x) := by rfl

private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*} {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at hl hv hs; subst hl hv; congr; funext k; exact hs k

private lemma iter_none {σ : Type*} (f : σ → Option σ) : ∀ n, (flip bind f)^[n] none = none
  | 0 => rfl | n + 1 => by rw [Function.iterate_succ_apply]; exact iter_none f n

private lemma ex_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hs : f a = some b) (hr : ∃ s ≤ m, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some a) = c := by
  rcases hr with ⟨s, h, he⟩
  exact ⟨s + 1, Nat.succ_le_succ h, by
    rw [Function.iterate_succ_apply]; change (flip bind f)^[s] (f a) = c; rw [hs, he]⟩

private lemma ex_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, h1, e1⟩; rcases h₂ with ⟨s₂, h2, e2⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, e1, e2]⟩

private lemma tm2_halt_unique {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (m : Λ → TM2.Stmt Γ Λ σ) {c c₁ c₂ : TM2.Cfg Γ Λ σ} {s₁ s₂ : ℕ}
    (h₁ : (flip bind (TM2.step m))^[s₁] (some c) = some c₁) (hh₁ : c₁.l = none)
    (h₂ : (flip bind (TM2.step m))^[s₂] (some c) = some c₂) (hh₂ : c₂.l = none) :
    s₁ = s₂ ∧ c₁ = c₂ := by
  have hno : ∀ {a b} {x y : TM2.Cfg Γ Λ σ}, a < b → (flip bind (TM2.step m))^[a] (some c) = some x →
      x.l = none → (flip bind (TM2.step m))^[b] (some c) = some y → False :=
    fun {a b x y} h ha hx hb ↦ by
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 + a := ⟨b - a - 1, by omega⟩
      rw [Function.iterate_add_apply, ha, Function.iterate_succ_apply] at hb
      rcases x with ⟨_, _, _⟩; simp only at hx; subst hx
      change (flip bind (TM2.step m))^[d] none = some y at hb; rw [iter_none] at hb; cases hb
  rcases lt_trichotomy s₁ s₂ with h | rfl | h
  · exact (hno h h₁ hh₁ h₂).elim
  · rw [h₁] at h₂; exact ⟨rfl, Option.some.inj h₂⟩
  · exact (hno h h₂ hh₂ h₁).elim

private def clockBoolOut {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (m : Λ → TM2.Stmt Γ Λ σ) (k₁ : K) (outA : Γ k₁ → Bool) : ℕ → TM2.Cfg Γ Λ σ → List Bool
  | _, ⟨none, _, S⟩ => [true, ((S k₁).head?.map outA).getD false]
  | 0, ⟨some _, _, _⟩ => [false]
  | t + 1, ⟨some l, v, S⟩ => clockBoolOut m k₁ outA t (TM2.stepAux (m l) v S)

private lemma clockBoolOut_eq_of_iter {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (m : Λ → TM2.Stmt Γ Λ σ) (k₁ : K) (outA : Γ k₁ → Bool) {s fuel : ℕ} {c c' : TM2.Cfg Γ Λ σ}
    (heval : (flip bind (TM2.step m))^[s] (some c) = some c') (hh : c'.l = none) (hs : s ≤ fuel) :
    clockBoolOut m k₁ outA fuel c = [true, ((c'.stk k₁).head?.map outA).getD false] := by
  induction s generalizing fuel c with
  | zero =>
    obtain rfl := Option.some.inj heval
    rcases c with ⟨_ | _, _, _⟩ <;> [ (cases fuel <;> rfl); cases hh ]
  | succ s ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at heval
      change (flip bind (TM2.step m))^[s] none = _ at heval; rw [iter_none] at heval; cases heval
    · obtain ⟨t, rfl⟩ : ∃ t, fuel = t + 1 := ⟨fuel - 1, by omega⟩
      rw [Function.iterate_succ_apply] at heval; exact ih (fuel := t) heval (by omega)

private lemma clockBoolOut_head_true {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (m : Λ → TM2.Stmt Γ Λ σ) (k₁ : K) (outA : Γ k₁ → Bool) :
    ∀ fuel c, (clockBoolOut m k₁ outA fuel c).headD false = true →
      ∃ s ≤ fuel, ∃ c' : TM2.Cfg Γ Λ σ, (flip bind (TM2.step m))^[s] (some c) = some c' ∧
        c'.l = none ∧
        clockBoolOut m k₁ outA fuel c = [true, ((c'.stk k₁).head?.map outA).getD false]
  | fuel, ⟨none, v, S⟩, _ => ⟨0, Nat.zero_le _, ⟨none, v, S⟩, rfl, rfl, by cases fuel <;> rfl⟩
  | 0, ⟨some _, _, _⟩, h => by simp [clockBoolOut] at h
  | t + 1, ⟨some l, v, S⟩, h => by
    rcases clockBoolOut_head_true m k₁ outA t (TM2.stepAux (m l) v S) h with ⟨s, hs, c', he, hh, ho⟩
    exact ⟨s + 1, Nat.succ_le_succ hs, c', by rw [Function.iterate_succ_apply]; exact he, hh, ho⟩

private abbrev ClkK (K : Type) := K ⊕ Fin 4

private abbrev ClkΛ (Λ : Type) (nK : ℕ) := Λ ⊕ (Fin 4 ⊕ Fin (nK + 1))

private abbrev clkΓ {K : Type} (Γ : K → Type) (αΓ : Type) : ClkK K → Type
  | .inl k => Γ k | .inr 0 => αΓ ⊕ Unit | .inr 1 => αΓ | .inr 2 => Unit | .inr 3 => Bool

private abbrev ClkScr (αΓ : Type) := Option ((αΓ ⊕ Unit) ⊕ Bool)

private def clkStk {K : Type} {Γ : K → Type} {αΓ : Type} (ms : ∀ k : K, List (Γ k))
    (u₀ : List (αΓ ⊕ Unit)) (xr : List αΓ) (fuel : ℕ) (out : List Bool) :
    ∀ k', List (clkΓ Γ αΓ k')
  | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xr | .inr 2 => List.replicate fuel () | .inr 3 => out

private def clkCfg {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} {nK : ℕ} (l : Option (ClkΛ Λ nK))
    (v : σ) (ms : ∀ k : K, List (Γ k)) (u₀ : List (αΓ ⊕ Unit)) (xr : List αΓ) (fuel : ℕ)
    (out : List Bool) : TM2.Cfg (clkΓ Γ αΓ) (ClkΛ Λ nK) (σ × ClkScr αΓ) :=
  ⟨l, (v, none), clkStk ms u₀ xr fuel out⟩

private def liftClk {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} {nK : ℕ} :
    TM2.Stmt Γ Λ σ → TM2.Stmt (clkΓ Γ αΓ) (ClkΛ Λ nK) (σ × ClkScr αΓ)
  | .push k f q => .push (.inl k) (fun s ↦ f s.1) (liftClk q)
  | .peek k f q => .peek (.inl k) (fun s o ↦ (f s.1 o, s.2)) (liftClk q)
  | .pop k f q => .pop (.inl k) (fun s o ↦ (f s.1 o, s.2)) (liftClk q)
  | .load a q => .load (fun s ↦ (a s.1, s.2)) (liftClk q)
  | .branch c q₁ q₂ => .branch (fun s ↦ c s.1) (liftClk q₁) (liftClk q₂)
  | .goto l => .goto (fun s ↦ .inl (l s.1)) | .halt => .goto (fun _ ↦ .inr (.inl 2))

private def clkProg {K : Type} {Γ : K → Type} {Λ σ : Type} {nK : ℕ} (k₀ k₁ : K) (main : Λ)
    (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ) (αΓ : Type) (a₀ : αΓ) (inA : Γ k₀ ≃ αΓ) (outA : Γ k₁ → Bool)
    (eK : K ≃ Fin nK) : ClkΛ Λ nK → TM2.Stmt (clkΓ Γ αΓ) (ClkΛ Λ nK) (σ × ClkScr αΓ)
  | .inl l => .pop (.inr 2) (fun s o ↦ (s.1, o.map fun u ↦ .inl (.inr u)))
      (.branch (fun s ↦ s.2.isSome) (.load (fun s ↦ (s.1, none)) (liftClk (m l)))
        (.push (.inr 3) (fun _ ↦ false) (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inr 0)))))
  | .inr (.inl 0) => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl))
      (.branch (fun s ↦ s.2.isSome)
        (.branch (fun s ↦ match s.2 with | some (.inl (.inl _)) => true | _ => false)
          (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl a)) => a | _ => a₀)
            (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inl 0))))
          (.push (.inr 2) (fun _ ↦ ()) (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inl 0)))))
        (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inl 1))))
  | .inr (.inl 1) => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl a)))
      (.branch (fun s ↦ s.2.isSome)
        (.push (.inl k₀) (fun s ↦ inA.symm (match s.2 with | some (.inl (.inl a)) => a | _ => a₀))
          (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inl 1))))
        (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
  | .inr (.inl 2) => .pop (.inl k₁) (fun _ o ↦ (v₀, some (.inr ((o.map outA).getD false))))
      (.push (.inr 3) (fun s ↦ match s.2 with | some (.inr b) => b | _ => false)
        (.push (.inr 3) (fun _ ↦ true) (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inl 3)))))
  | .inr (.inl 3) => .pop (.inr 2) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inr u)))
      (.branch (fun s ↦ s.2.isSome) (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inl 3)))
        (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inr 0))))
  | .inr (.inr j) => if hj : j.1 < nK then
      .pop (.inl (eK.symm ⟨j.1, hj⟩)) (fun _ o ↦ (v₀, o.map fun _ ↦ .inr true))
        (.branch (fun s ↦ s.2.isSome) (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inr j)))
          (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inr ⟨j.1 + 1, Nat.succ_lt_succ hj⟩))))
    else .halt

private lemma liftClk_stepAux {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type} {nK : ℕ}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (u₀ : List (αΓ ⊕ Unit)) (xr : List αΓ)
    (fuel : ℕ) (out : List Bool) :
    TM2.stepAux (liftClk (αΓ := αΓ) (nK := nK) q) (v, none) (clkStk S u₀ xr fuel out) =
    let c' := TM2.stepAux q v S
    clkCfg (some (c'.l.elim (.inr (.inl 2)) Sum.inl)) c'.var c'.stk u₀ xr fuel out := by
  have hupd : ∀ (S : ∀ k, List (Γ k)) k l, Function.update (clkStk S u₀ xr fuel out) (.inl k) l =
      clkStk (Function.update S k l) u₀ xr fuel out := fun S k l ↦ funext fun
    | .inl k' => by by_cases h : k' = k <;> [ (subst h; simp [clkStk]); simp [clkStk, h] ]
    | .inr j => by fin_cases j <;> simp [clkStk]
  induction q generalizing v S with
  | push k _ _ ih =>
    dsimp only [liftClk, TM2.stepAux]
    rw [show clkStk S u₀ xr fuel out (.inl k) = S k from rfl, hupd]; exact ih v _
  | peek _ _ _ ih | load _ _ ih => exact ih _ S
  | pop k _ _ ih =>
    dsimp only [liftClk, TM2.stepAux]
    rw [show clkStk S u₀ xr fuel out (.inl k) = S k from rfl, hupd]; exact ih _ _
  | branch c _ _ ih₁ ih₂ =>
    dsimp only [liftClk, TM2.stepAux]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto _ | halt => rfl

private lemma clkProg_phases {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type} {nK : ℕ}
    (k₀ k₁ : K) (main : Λ) (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ) (a₀ : αΓ)
    (inA : Γ k₀ ≃ αΓ) (outA : Γ k₁ → Bool) (eK : K ≃ Fin nK) :
    let P := clkProg k₀ k₁ main v₀ m αΓ a₀ inA outA eK
    (∀ u₀ xr nr, ∃ s ≤ u₀.length + 1, (flip bind (TM2.step P))^[s]
        (some (clkCfg (some (.inr (.inl 0))) v₀ (fun _ ↦ []) u₀ xr nr [])) =
      some (clkCfg (some (.inr (.inl 1))) v₀ (fun _ ↦ []) []
        ((u₀.filterMap Sum.getLeft?).reverse ++ xr) (nr + (u₀.filter Sum.isRight).length) [])) ∧
    (∀ xr fuel acc, ∃ s ≤ xr.length + 1, (flip bind (TM2.step P))^[s]
        (some (clkCfg (some (.inr (.inl 1))) v₀
          (Function.update (fun _ ↦ []) k₀ acc) [] xr fuel [])) =
      some (clkCfg (some (.inl main)) v₀
        (Function.update (fun _ ↦ []) k₀ (xr.reverse.map inA.symm ++ acc)) [] [] fuel [])) ∧
    (∀ S fuel out, ∃ s ≤ fuel + 1, (flip bind (TM2.step P))^[s]
        (some (clkCfg (some (.inr (.inl 3))) v₀ S [] [] fuel out)) =
      some (clkCfg (some (.inr (.inr 0))) v₀ S [] [] 0 out)) := by
  intro P; refine ⟨?_, ?_, ?_⟩
  · intro u₀ xr nr; induction u₀ generalizing xr nr with
    | nil =>
      exact ex_step (b := clkCfg (some (.inr (.inl 1))) v₀ (fun _ ↦ []) [] xr nr [])
        (congrArg some (cfg_ext rfl rfl fun
          | .inl _ => rfl
          | .inr j => by fin_cases j <;> rfl)) ⟨0, Nat.zero_le _, by simp⟩
    | cons ch cs ih =>
      rw [List.length_cons, Nat.add_right_comm]; rcases ch with a | ⟨⟩
      · simp only [List.filterMap_cons_some Sum.getLeft?_inl, List.reverse_cons, List.append_assoc,
          List.singleton_append,
          List.filter_cons_of_neg (by simp : ¬Sum.isRight (.inl a : αΓ ⊕ Unit))]
        exact ex_step (b := clkCfg (some (.inr (.inl 0))) v₀ (fun _ ↦ []) cs (a :: xr) nr [])
          (congrArg some (cfg_ext rfl rfl fun
            | .inl _ => rfl
            | .inr j => by fin_cases j <;> rfl)) (ih (a :: xr) nr)
      · simp only [List.filterMap_cons_none Sum.getLeft?_inr,
          List.filter_cons_of_pos Sum.isRight_inr, List.length_cons]
        rw [show nr + ((cs.filter Sum.isRight).length + 1) =
          (nr + 1) + (cs.filter Sum.isRight).length by omega]
        exact ex_step (b := clkCfg (some (.inr (.inl 0))) v₀ (fun _ ↦ []) cs xr (nr + 1) [])
          (congrArg some (cfg_ext rfl rfl fun
            | .inl _ => rfl
            | .inr j => by
                fin_cases j <;> simp [P, clkProg, clkCfg, clkStk, TM2.stepAux,
                  List.replicate_succ]))
          (ih xr (nr + 1))
  · intro xr fuel acc; induction xr generalizing acc with
    | nil =>
      exact ex_step
        (b := clkCfg (some (.inl main)) v₀ (Function.update (fun _ ↦ []) k₀ acc) [] [] fuel [])
        (congrArg some (cfg_ext rfl rfl fun
          | .inl _ => rfl
          | .inr j => by fin_cases j <;> rfl)) ⟨0, Nat.zero_le _, by simp⟩
    | cons a xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      exact ex_step (b := clkCfg (some (.inr (.inl 1))) v₀
          (Function.update (fun _ ↦ []) k₀ (inA.symm a :: acc)) [] xs fuel [])
        (congrArg some (cfg_ext rfl rfl fun
          | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
              simp [P, clkProg, clkCfg, clkStk, TM2.stepAux, *]
          | .inr j => by fin_cases j <;> rfl)) (ih (inA.symm a :: acc))
  · intro S fuel out; induction fuel with
    | zero =>
      exact ex_step (b := clkCfg (some (.inr (.inr 0))) v₀ S [] [] 0 out)
        (congrArg some (cfg_ext rfl rfl fun
          | .inl _ => rfl
          | .inr j => by fin_cases j <;> rfl)) ⟨0, Nat.zero_le _, rfl⟩
    | succ f ih =>
      rw [Nat.add_right_comm]
      exact ex_step (b := clkCfg (some (.inr (.inl 3))) v₀ S [] [] f out)
        (congrArg some (cfg_ext rfl rfl fun
          | .inl _ => rfl
          | .inr j => by fin_cases j <;> simp [P, clkProg, clkCfg, clkStk, TM2.stepAux])) ih

private lemma clkProg_sim {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type} {nK : ℕ}
    (k₀ k₁ : K) (main : Λ) (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ) (a₀ : αΓ)
    (inA : Γ k₀ ≃ αΓ) (outA : Γ k₁ → Bool) (eK : K ≃ Fin nK) {C : ℕ}
    (hC : ∀ l, (m l).pushBound ≤ C) :
    ∀ (fuel : ℕ) (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) (B : ℕ), (∀ k, (S k).length ≤ B) →
      ∃ S' : ∀ k, List (Γ k), (∀ k, (S' k).length ≤ B + fuel * C) ∧ ∃ s ≤ 2 * fuel + 2,
        (flip bind (TM2.step (clkProg k₀ k₁ main v₀ m αΓ a₀ inA outA eK)))^[s]
          (some (clkCfg (some (.inl l)) v S [] [] fuel [])) =
        some (clkCfg (some (.inr (.inr 0))) v₀ S' [] [] 0
          (clockBoolOut m k₁ outA fuel ⟨some l, v, S⟩))
  | 0, l, v, S, B, hB =>
    ⟨S, fun k ↦ by simpa using hB k, ex_step (b :=
      clkCfg (some (.inr (.inr 0))) v₀ S [] [] 0 [false])
      (congrArg some (cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
      ⟨0, by omega, rfl⟩⟩
  | f + 1, l, v, S, B, hB => by
    let c' := TM2.stepAux (m l) v S
    have hstep1 : TM2.step (clkProg k₀ k₁ main v₀ m αΓ a₀ inA outA eK)
        (clkCfg (some (.inl l)) v S [] [] (f + 1) []) =
        some (clkCfg (some (c'.l.elim (.inr (.inl 2)) Sum.inl)) c'.var c'.stk [] [] f []) := by
      have hpop : Function.update (clkStk (αΓ := αΓ) S [] [] (f + 1) []) (.inr 2)
          (() :: List.replicate f ()).tail = clkStk (αΓ := αΓ) S [] [] f [] := funext fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> simp [clkStk]
      change some (TM2.stepAux (clkProg k₀ k₁ main v₀ m αΓ a₀ inA outA eK (.inl l))
        (v, none) (clkStk S [] [] (f + 1) [])) = _
      dsimp only [clkProg, TM2.stepAux]
      rw [show clkStk (αΓ := αΓ) S [] [] (f + 1) [] (.inr 2) = () :: List.replicate f () from rfl]
      dsimp only [List.head?_cons, Option.map_some, Option.isSome_some, Bool.cond_true]
      rw [hpop]; exact congrArg some (liftClk_stepAux (m l) v S [] [] f [])
    have hB' : ∀ k, (c'.stk k).length ≤ B + C := fun k ↦
      (TM2.Stmt.length_stepAux_stk_le (m l) v S k).trans (Nat.add_le_add (hB k) (hC l))
    rcases hc'l : c'.l with _ | l'
    · let S_out := Function.update c'.stk k₁ (c'.stk k₁).tail
      have hS_out : ∀ k, (S_out k).length ≤ B + (f + 1) * C := fun k ↦ by
        have hmul : C ≤ (f + 1) * C := Nat.le_mul_of_pos_left C (by omega); have hkB := hB' k
        by_cases hk : k = k₁
        · subst hk; simp only [S_out, Function.update_self, List.length_tail]; omega
        · simp only [S_out, Function.update_of_ne hk]; omega
      have hstep2 : TM2.step (clkProg k₀ k₁ main v₀ m αΓ a₀ inA outA eK)
          (clkCfg (some (.inr (.inl 2))) c'.var c'.stk [] [] f []) =
          some (clkCfg (some (.inr (.inl 3))) v₀ S_out [] [] f
            [true, ((c'.stk k₁).head?.map outA).getD false]) := congrArg some (cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
            simp [clkProg, clkCfg, clkStk, S_out, TM2.stepAux, *]
        | .inr j => by fin_cases j <;> rfl)
      rw [hc'l] at hstep1
      rcases ex_step hstep1 (ex_step hstep2
        ((clkProg_phases k₀ k₁ main v₀ m a₀ inA outA eK).2.2 S_out f _)) with ⟨s, hs, hev⟩
      have hout : clockBoolOut m k₁ outA (f + 1) ⟨some l, v, S⟩ =
          [true, ((c'.stk k₁).head?.map outA).getD false] := by
        change clockBoolOut m k₁ outA f c' = _
        rcases c' with ⟨_, _, _⟩; simp only at hc'l; subst hc'l; cases f <;> rfl
      exact ⟨S_out, hS_out, s, by omega, hout ▸ hev⟩
    · rcases clkProg_sim k₀ k₁ main v₀ m a₀ inA outA eK hC f l' c'.var c'.stk (B + C) hB' with
        ⟨S', hS', s, hs, hev⟩
      rw [hc'l] at hstep1
      have hce : (⟨some l', c'.var, c'.stk⟩ : TM2.Cfg Γ Λ σ) = c' := by
        rcases c' with ⟨_, _, _⟩; simp only at hc'l; subst hc'l; rfl
      rcases ex_step hstep1 ⟨s, hs, hce ▸ hev⟩ with ⟨s', hs', hev'⟩
      exact ⟨S', fun k ↦ (hS' k).trans (by rw [Nat.succ_mul]; omega), s', by omega, hev'⟩

private lemma clkProg_drainAll {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type} {nK : ℕ}
    (k₀ k₁ : K) (main : Λ) (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ) (a₀ : αΓ)
    (inA : Γ k₀ ≃ αΓ) (outA : Γ k₁ → Bool) (eK : K ≃ Fin nK)
    (S : ∀ k, List (Γ k)) (B : ℕ) (hB : ∀ k, (S k).length ≤ B) (out : List Bool) :
    ∃ s ≤ nK * (B + 1) + 1,
      (flip bind (TM2.step (clkProg k₀ k₁ main v₀ m αΓ a₀ inA outA eK)))^[s]
        (some (clkCfg (some (.inr (.inr 0))) v₀ S [] [] 0 out)) =
        some (clkCfg none v₀ (fun _ ↦ []) [] [] 0 out) := by
  let P := clkProg k₀ k₁ main v₀ m αΓ a₀ inA outA eK
  have hOne : ∀ {j : Fin (nK + 1)} (hj : j.1 < nK) (Sj : ∀ k, List (Γ k)),
      ∃ s ≤ (Sj (eK.symm ⟨j.1, hj⟩)).length + 1,
        (flip bind (TM2.step P))^[s] (some (clkCfg (some (.inr (.inr j))) v₀ Sj [] [] 0 out)) =
        some (clkCfg (some (.inr (.inr ⟨j.1 + 1, Nat.succ_lt_succ hj⟩))) v₀
          (Function.update Sj (eK.symm ⟨j.1, hj⟩) []) [] [] 0 out) := fun {j} hj Sj ↦ by
    generalize hu : Sj (eK.symm ⟨j.1, hj⟩) = u; induction u generalizing Sj with
    | nil =>
      rw [Function.update_eq_self_iff.mpr hu.symm]
      exact ex_step (congrArg some (cfg_ext
        (by simp [P, clkProg, clkCfg, clkStk, hj, hu, TM2.stepAux])
        (by simp [P, clkProg, clkCfg, clkStk, hj, hu, TM2.stepAux]) fun
        | .inl k => by by_cases hk : k = eK.symm ⟨j.1, hj⟩ <;> [subst hk; skip] <;>
            simp [P, clkProg, clkCfg, clkStk, TM2.stepAux, *]
        | .inr i => by fin_cases i <;> simp [P, clkProg, clkCfg, clkStk, hj, hu, TM2.stepAux]))
        ⟨0, Nat.zero_le _, rfl⟩
    | cons _ xs ih =>
      rw [List.length_cons, Nat.add_right_comm]
      let Sj' := Function.update Sj (eK.symm ⟨j.1, hj⟩) xs
      rw [← Function.update_idem (f := Sj) (a := eK.symm ⟨j.1, hj⟩) (v := xs) (w := [])]
      exact ex_step (congrArg some (cfg_ext
        (by simp [P, clkProg, clkCfg, clkStk, hj, hu, TM2.stepAux])
        (by simp [P, clkProg, clkCfg, clkStk, hj, hu, TM2.stepAux]) fun
        | .inl k => by by_cases hk : k = eK.symm ⟨j.1, hj⟩ <;> [subst hk; skip] <;>
            simp [P, clkProg, clkCfg, clkStk, Sj', TM2.stepAux, *]
        | .inr i => by fin_cases i <;> simp [P, clkProg, clkCfg, clkStk, hj, hu, TM2.stepAux]))
        (ih Sj' (Function.update_self _ _ _))
  have hloop : ∀ (j : ℕ) (hj : j ≤ nK), ∃ S_j : ∀ k, List (Γ k),
      (∀ k, (eK k).1 < j → S_j k = []) ∧ (∀ k, (S_j k).length ≤ B) ∧ ∃ s ≤ j * (B + 1),
        (flip bind (TM2.step P))^[s] (some (clkCfg (some (.inr (.inr 0))) v₀ S [] [] 0 out)) =
        some (clkCfg (some (.inr (.inr ⟨j, Nat.lt_succ_of_le hj⟩))) v₀ S_j [] [] 0 out) := by
    intro j hj; induction j with
    | zero => exact ⟨S, fun _ h ↦ by omega, hB, 0, Nat.zero_le _, rfl⟩
    | succ j ih =>
      rcases ih (Nat.le_of_succ_le hj) with ⟨Sj, hzero, hBj, s₁, hs₁, h1⟩
      rcases hOne (j := ⟨j, by omega⟩) hj Sj with ⟨s₂, hs₂, h2⟩
      refine ⟨Function.update Sj (eK.symm ⟨j, hj⟩) [], fun k hk ↦ ?_, fun k ↦ ?_, ?_⟩
      · by_cases hkj : k = eK.symm ⟨j, hj⟩
        · rw [hkj, Function.update_self]
        · rw [Function.update_of_ne hkj]; exact hzero k (by
            have : (eK k).1 ≠ j := fun h ↦ hkj (eK.injective (by
              rw [Equiv.apply_symm_apply]; exact Fin.ext h))
            omega)
      · by_cases hk : k = eK.symm ⟨j, hj⟩ <;>
          [ (subst hk; simp); (rw [Function.update_of_ne hk]; exact hBj k) ]
      · rcases ex_trans ⟨s₁, hs₁, h1⟩ ⟨s₂, hs₂.trans (Nat.add_le_add_right (hBj _) 1), h2⟩ with
          ⟨s, hs, h⟩
        exact ⟨s, by rw [Nat.succ_mul]; omega, h⟩
  rcases hloop nK le_rfl with ⟨Send, hzero, _, s₁, hs₁, h1⟩
  rw [show Send = fun _ ↦ [] from funext fun k ↦ hzero k (eK k).2] at h1
  exact ex_trans ⟨s₁, hs₁, h1⟩ (ex_step (congrArg some (cfg_ext
    (by simp [clkProg, clkCfg, TM2.stepAux]) (by simp [clkProg, clkCfg, TM2.stepAux])
    fun _ ↦ by simp [clkProg, clkCfg, TM2.stepAux])) ⟨0, Nat.zero_le _, rfl⟩)

private noncomputable def clockBoolPoly {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) (a₀ : αΓ)
    (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ αΓ) (outA : tm.Γ tm.k₁ → Bool) :
    TM2ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ clockBoolOut tm.m tm.k₁ outA p.2 (initList tm ((ea p.1).map inA.symm))) := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin; let _ := tm.σFin
  let eK := Fintype.equivFin tm.K; let nK := Fintype.card tm.K; let C := tm.stepPushBound
  let pTime : Polynomial ℕ :=
    Polynomial.C (nK * (C + 1) + 5) * Polynomial.X + Polynomial.C (nK + 5)
  let instΓ0 : Fintype (clkΓ tm.Γ αΓ (.inr 0)) := inferInstanceAs (Fintype (αΓ ⊕ Unit))
  let tmClk : FinTM2 :=
    { K := ClkK tm.K, k₀ := .inr 0, k₁ := .inr 3, Γ := clkΓ tm.Γ αΓ,
      Λ := ClkΛ tm.Λ nK, main := .inr (.inl 0), σ := tm.σ × ClkScr αΓ,
      initialState := (tm.initialState, none),
      m := clkProg tm.k₀ tm.k₁ tm.main tm.initialState tm.m αΓ a₀ inA outA eK, Γk₀Fin := instΓ0 }
  refine { tm := tmClk, inputAlphabet := Equiv.refl (αΓ ⊕ Unit), outputAlphabet := Equiv.refl Bool
           time := pTime, outputsFun := fun p ↦ ?_ }
  let L := ea p.1; let fuel := p.2; let W := encodeProdList ea unaryUnit p
  let initM := initList tm (L.map inA.symm); let out := clockBoolOut tm.m tm.k₁ outA fuel initM
  have hev : ∃ s ≤ pTime.eval W.length, (flip bind tmClk.step)^[s]
        (some (clkCfg (some (.inr (.inl 0))) tm.initialState (fun _ ↦ []) W [] 0 [])) =
        some (clkCfg none tm.initialState (fun _ ↦ []) [] [] 0 out) := by
    have hW_len : W.length = L.length + fuel := by
      simp [W, L, fuel, length_encodeProdList, length_unaryUnit]
    have hph := clkProg_phases tm.k₀ tm.k₁ tm.main tm.initialState tm.m a₀ inA outA eK
    have hp0 := hph.1 W [] 0
    rw [show W.filterMap Sum.getLeft? = L by simp [W, L, encodeProdList_def, List.filterMap_append,
      List.filterMap_map, Function.comp_def],
      show (W.filter Sum.isRight).length = fuel by simp [W, fuel, encodeProdList_def,
        List.filter_append, List.filter_map, Function.comp_def, length_unaryUnit],
      List.append_nil, Nat.zero_add] at hp0
    have hp1 := hph.2.1 L.reverse fuel []
    rw [List.reverse_reverse, List.length_reverse, List.append_nil,
      Function.update_eq_self_iff.mpr rfl,
      show Function.update (fun _ : tm.K ↦ []) tm.k₀ (L.map inA.symm) = initM.stk from
        funext fun k ↦ by
          by_cases hk : k = tm.k₀ <;>
            [ (subst hk; simp [initM, initList]); simp [initM, initList, hk] ]] at hp1
    rcases clkProg_sim tm.k₀ tm.k₁ tm.main tm.initialState tm.m a₀ inA outA eK
      tm.pushBound_le_stepPushBound fuel tm.main tm.initialState initM.stk L.length (fun k ↦ by
        by_cases hk : k = tm.k₀ <;>
          [ (subst hk; simp [initM, initList]); simp [initM, initList, hk] ]) with
      ⟨S_rem, hS_rem, s_sim, hs_sim, hp2⟩
    have hp3 := clkProg_drainAll tm.k₀ tm.k₁ tm.main tm.initialState tm.m a₀ inA outA eK
      S_rem (L.length + fuel * C) hS_rem out
    rcases ex_trans (ex_trans hp0 hp1) (ex_trans ⟨s_sim, hs_sim, hp2⟩ hp3) with ⟨s, hs, htot⟩
    refine ⟨s, hs.trans ?_, htot⟩
    have : L.length + fuel * C ≤ (C + 1) * W.length := by nlinarith
    have : nK * (L.length + fuel * C + 1) ≤ nK * (C + 1) * W.length + nK := by nlinarith
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; nlinarith
  have h0 : initList tmClk W =
      clkCfg (some (.inr (.inl 0))) tm.initialState (fun _ ↦ []) W [] 0 [] :=
    cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
  have h1 : haltList tmClk out = clkCfg none tm.initialState (fun _ ↦ []) [] [] 0 out :=
    cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
  exact { steps := Classical.choose hev, steps_le_m := (Classical.choose_spec hev).1
          evals_in_steps := by
            have hW : List.map (Equiv.refl (αΓ ⊕ Unit)).invFun W = W := by simp
            have hout : List.map (Equiv.refl Bool).invFun out = out := by simp
            change (flip bind tmClk.step)^[Classical.choose hev]
              (some (initList tmClk (List.map (Equiv.refl (αΓ ⊕ Unit)).invFun W))) =
              some (haltList tmClk (List.map (Equiv.refl Bool).invFun out))
            rw [hW, hout, h0, h1]; exact (Classical.choose_spec hev).2 }

/-- Every fixed-parameter tractable language over a finite alphabet admits a kernelization. -/
theorem existsKernelization_of_inFPT {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {κ : α → ℕ} {L : Set α} (hFPT : IsFixedParameterTractable ea κ L) :
    ∃ K : α → α, IsKernelization ea κ L K := by
  classical
  let _ := Fintype.ofFinite αΓ
  by_cases hEmpty : IsEmpty α
  · exact ⟨id, computableInPolyTime_id ea, fun x ↦ (hEmpty.false x).elim,
      fun _ ↦ 0, Computable.const 0, fun x ↦ (hEmpty.false x).elim⟩
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hEmpty
  by_cases hTriv : (∀ x : α, x ∈ L) ∨ (∀ x : α, x ∉ L)
  · exact ⟨fun _ ↦ x₀, computableInPolyTime_const ea ea x₀,
      fun _ ↦ by rcases hTriv with h | h <;> simp [h],
      fun _ ↦ (ea x₀).length, Computable.const _, fun _ ↦ le_rfl⟩
  push Not at hTriv; rcases hTriv with ⟨⟨xNo, hxNo⟩, ⟨xYes, hxYes⟩⟩
  rcases inFPT_iff.mp hFPT with ⟨d, hd, hFPTd⟩
  rcases computableInFPTTime_iff.mp hFPTd with ⟨g, c, hg, ⟨M⟩⟩; let _ := M.tm.kDecidableEq
  have hneΓ : Nonempty αΓ := by
    by_contra h; rw [not_nonempty_iff] at h
    have heq : ea xYes = ea xNo := by
      cases h1 : ea xYes with
      | nil => cases h2 : ea xNo with | nil => rfl | cons a _ => exact (h.false a).elim
      | cons a _ => exact (h.false a).elim
    have hY := M.outputsFun xYes; have hN := M.outputsFun xNo; rw [heq] at hY
    have hstk := congrArg (fun cfg : M.tm.Cfg ↦ cfg.stk M.tm.k₁)
      (tm2_halt_unique M.tm.m hY.evals_in_steps rfl hN.evals_in_steps rfl).2
    simp only [haltList] at hstk
    have hdeq : d xYes = d xNo := by
      simpa [decode_encodeBool] using
        congrArg decodeBool (List.map_injective_iff.mpr M.outputAlphabet.symm.injective hstk)
    exact hxNo ((hd xNo).mpr (hdeq ▸ (hd xYes).mp hxYes))
  obtain ⟨a₀⟩ := hneΓ
  let polyB : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) ^ (c + 1)
  let sim : α → List Bool := fun x ↦ clockBoolOut M.tm.m M.tm.k₁ M.outputAlphabet
    (polyB.eval (ea x).length) (initList M.tm ((ea x).map M.inputAlphabet.symm))
  have hsim : ComputableInPolyTime ea (id : List Bool → List Bool) sim :=
    ((computableInPolyTime_id ea).prodMk (computableInPolyTime_evalPoly_unary ea polyB)).comp
      (computableInPolyTime_iff.mpr ⟨clockBoolPoly ea a₀ M.tm M.inputAlphabet M.outputAlphabet⟩)
  let halted : α → Bool := fun x ↦ (sim x).headD false
  let ans : α → Bool := fun x ↦ (sim x).tail.headD false
  let K : α → α := fun x ↦ if halted x then (if ans x then xYes else xNo) else x
  have hsound : ∀ x, halted x = true → ans x = d x := fun x hx ↦ by
    rcases clockBoolOut_head_true M.tm.m M.tm.k₁ M.outputAlphabet (polyB.eval (ea x).length)
      (initList M.tm ((ea x).map M.inputAlphabet.symm)) hx with ⟨_, _, c', hev, hhalt, hout⟩
    have hc' := (tm2_halt_unique M.tm.m hev hhalt (M.outputsFun x).evals_in_steps rfl).2
    rw [show ans x = ((c'.stk M.tm.k₁).head?.map M.outputAlphabet).getD false by
      dsimp only [ans, sim]; rw [hout]; rfl, hc']; simp [haltList, encodeBool]
  let C₀ : ℕ := max (ea xYes).length (ea xNo).length
  refine ⟨K, ComputableInPolyTime.ite (hsim.comp computableInPolyTime_list_headD)
      (ComputableInPolyTime.ite
        ((hsim.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_headD)
        (computableInPolyTime_const ea ea xYes) (computableInPolyTime_const ea ea xNo))
      (computableInPolyTime_id ea),
    fun x ↦ ?_, fun k ↦ C₀ + g k, Primrec.nat_add.to_comp.comp (Computable.const C₀) hg, fun x ↦ ?_⟩
  · dsimp only [K]; cases hh : halted x
    · simp
    · simp only [↓reduceIte, hsound x hh]; cases hdx : d x <;> simp [hxNo, hxYes, hd x, hdx]
  · dsimp only [K]; cases hh : halted x
    · simp only [Bool.false_eq_true, ↓reduceIte]; by_contra hgt
      have htime : g (κ x) * ((ea x).length + 1) ^ c ≤ polyB.eval (ea x).length := by
        rw [show polyB.eval (ea x).length =
          ((ea x).length + 1) ^ (c + 1) by simp [polyB], pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
      have hM := M.outputsFun x
      have hout := clockBoolOut_eq_of_iter M.tm.m M.tm.k₁ M.outputAlphabet
        hM.evals_in_steps rfl (hM.steps_le_m.trans htime)
      have : halted x = true := by
        simpa [halted, sim] using congrArg (fun l : List Bool ↦ l.headD false) hout
      rw [hh] at this; cases this
    · simp only [↓reduceIte]
      cases ans x <;> [exact le_trans (le_max_right _ _) (Nat.le_add_right _ _);
        exact le_trans (le_max_left _ _) (Nat.le_add_right _ _)]

/-! ### Universal `Primrec` step simulation for computable halting-time upper bounds -/

private lemma primrec_fin_dom {n : ℕ} {β : Type*} [Primcodable β] (f : Fin n → β) : Primrec f :=
  Primrec.option_some_iff.mp ((Primrec.list_getElem?.comp (Primrec.const (List.ofFn f))
    Primrec.fin_val).of_eq fun i ↦ by simp)

private lemma primrec_fin_opt {m n : ℕ} {β : Type*} [Primcodable β]
    (f : Fin m → Option (Fin n) → β) : Primrec₂ f :=
  Primrec.fin_curry₁.mpr fun i ↦ (Primrec.option_casesOn Primrec.id (Primrec.const (f i none))
    ((primrec_fin_dom fun j ↦ f i (some j)).comp Primrec.snd).to₂).of_eq fun o ↦ by cases o <;> rfl

private lemma primrec_upd_fin {α β : Type*} [Primcodable α] [Primcodable β] {n : ℕ}
    (i : Fin n) {f : α → Fin n → β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a ↦ Function.update (f a) i (g a)) :=
  Primrec.fin_curry.mpr <| Primrec₂.swap <| Primrec.fin_curry₁.mpr fun j ↦ by
    by_cases h : j = i
    · exact h ▸ hg.of_eq fun a ↦ (Function.update_self j (g a) (f a)).symm
    · exact (Primrec.fin_app.comp hf (Primrec.const j)).of_eq fun a ↦ by simp [h]

private abbrev UCfg (nK nΛ nσ C : ℕ) := Option (Fin nΛ) × Fin nσ × (Fin nK → List (Fin C))

private def uStepAux {nK nΛ nσ C : ℕ} :
    TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) →
      Fin nσ → (Fin nK → List (Fin C)) → UCfg nK nΛ nσ C
  | .push k f q, v, S => uStepAux q v (Function.update S k (f v :: S k))
  | .peek k f q, v, S => uStepAux q (f v (S k).head?) S
  | .pop k f q, v, S => uStepAux q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load a q, v, S => uStepAux q (a v) S
  | .branch c q₁ q₂, v, S => cond (c v) (uStepAux q₁ v S) (uStepAux q₂ v S)
  | .goto l, v, S => (some (l v), v, S) | .halt, v, S => (none, v, S)

private lemma primrec_uStepAux {nK nΛ nσ C : ℕ}
    (q : TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : Primrec₂ (uStepAux q) := by
  induction q with
  | push k f _ ih => exact ih.comp Primrec.fst (primrec_upd_fin k Primrec.snd
      (Primrec.list_cons.comp ((primrec_fin_dom f).comp Primrec.fst)
        (Primrec.fin_app.comp Primrec.snd (Primrec.const k))))
  | peek k f _ ih => exact ih.comp ((primrec_fin_opt f).comp Primrec.fst
      (Primrec.list_head?.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const k)))) Primrec.snd
  | pop k f _ ih =>
    exact ih.comp ((primrec_fin_opt f).comp Primrec.fst
      (Primrec.list_head?.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const k))))
      (primrec_upd_fin k Primrec.snd (Primrec.list_tail.comp
        (Primrec.fin_app.comp Primrec.snd (Primrec.const k))))
  | load a _ ih => exact ih.comp ((primrec_fin_dom a).comp Primrec.fst) Primrec.snd
  | branch c _ _ ih₁ ih₂ => exact Primrec.cond ((primrec_fin_dom c).comp Primrec.fst) ih₁ ih₂
  | goto l =>
    exact Primrec.pair (Primrec.option_some.comp ((primrec_fin_dom l).comp Primrec.fst))
      (Primrec.pair Primrec.fst Primrec.snd)
  | halt => exact Primrec.pair (Primrec.const none) (Primrec.pair Primrec.fst Primrec.snd)

private def uStep {nK nΛ nσ C : ℕ}
    (m : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) :
    UCfg nK nΛ nσ C → UCfg nK nΛ nσ C
  | (none, v, S) => (none, v, S) | (some l, v, S) => uStepAux (m l) v S

private lemma primrec_uStep {nK nΛ nσ C : ℕ}
    (m : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : Primrec (uStep m) := by
  have hm := Primrec.fin_curry₁.mpr fun l ↦ primrec_uStepAux (m l)
  exact (Primrec.option_casesOn Primrec.fst (Primrec.pair (Primrec.const none) Primrec.snd)
    (hm.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).of_eq fun ⟨ol, _, _⟩ ↦ by
      cases ol <;> rfl

private def pushCnt {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCnt q + 1 | .peek _ _ q | .pop _ _ q | .load _ q => pushCnt q
  | .branch _ q₁ q₂ => pushCnt q₁ + pushCnt q₂ | .goto _ | .halt => 0

private def pushLookup {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (k : K) :
    (q : TM2.Stmt Γ Λ σ) → Fin (pushCnt q) → σ → Option (Γ k)
  | .push k' f q, i, s => Fin.lastCases (motive := fun _ ↦ Option (Γ k))
      (if h : k' = k then some (h ▸ f s) else none) (fun j ↦ pushLookup k q j s) i
  | .peek _ _ q, i, s | .pop _ _ q, i, s | .load _ q, i, s => pushLookup k q i s
  | .branch _ q₁ q₂, i, s => Fin.addCases (motive := fun _ ↦ Option (Γ k))
      (fun j ↦ pushLookup k q₁ j s) (fun j ↦ pushLookup k q₂ j s) i
  | .goto _, i, _ | .halt, i, _ => Fin.elim0 i

private abbrev RawS (tm : FinTM2) : Type :=
  (tm.Γ tm.k₀) ⊕ (Σ l : tm.Λ, Fin (pushCnt (tm.m l)) × tm.σ)

private instance instFintypeRawS (tm : FinTM2) : Fintype (RawS tm) := by
  let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin; infer_instance

private def evalRawS (tm : FinTM2) (k : tm.K) : RawS tm → Option (tm.Γ k)
  | .inl a => let _ := tm.kDecidableEq; if h : tm.k₀ = k then some (h ▸ a) else none
  | .inr ⟨l, idx, s⟩ => let _ := tm.kDecidableEq; pushLookup k (tm.m l) idx s

private def compStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {nK nΛ nσ C : ℕ}
    (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ) (ev : ∀ k, Fin C → Option (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (Fin (pushCnt q) × σ → Fin C) →
      TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)
  | .push k _ q, mkC => .push (eK k) (fun sv ↦ mkC (Fin.last _, eσ.symm sv))
      (compStmt eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2)))
  | .peek k f q, mkC =>
    .peek (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k)))) (compStmt eK eΛ eσ ev q mkC)
  | .pop k f q, mkC =>
    .pop (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k)))) (compStmt eK eΛ eσ ev q mkC)
  | .load a q, mkC => .load (fun sv ↦ eσ (a (eσ.symm sv))) (compStmt eK eΛ eσ ev q mkC)
  | .branch c q₁ q₂, mkC => .branch (fun sv ↦ c (eσ.symm sv))
      (compStmt eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
      (compStmt eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
  | .goto l, _ => .goto (fun sv ↦ eΛ (l (eσ.symm sv))) | .halt, _ => .halt

private def decUCfg {K : Type} {Γ : K → Type} {Λ σ : Type} {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK)
    (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ) (ev : ∀ k, Fin C → Option (Γ k)) (u : UCfg nK nΛ nσ C) :
    TM2.Cfg Γ Λ σ := ⟨u.1.map eΛ.symm, eσ.symm u.2.1, fun k ↦ (u.2.2 (eK k)).filterMap (ev k)⟩

private lemma uStepAux_sound {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k)) (q : TM2.Stmt Γ Λ σ) (mkC : Fin (pushCnt q) × σ → Fin C)
    (hmk : ∀ (i : Fin (pushCnt q)) (s : σ) (k : K), ev k (mkC (i, s)) = pushLookup k q i s)
    (v : Fin nσ) (S : Fin nK → List (Fin C)) (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
    (∀ k c, c ∈ (uStepAux (compStmt eK eΛ eσ ev q mkC) v S).2.2 (eK k) → (ev k c).isSome) ∧
    decUCfg eK eΛ eσ ev (uStepAux (compStmt eK eΛ eσ ev q mkC) v S) =
      TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
  have hht : ∀ (k : K) (l : List (Fin C)), (∀ c ∈ l, (ev k c).isSome) →
      l.head?.bind (ev k) = (l.filterMap (ev k)).head? ∧
      l.tail.filterMap (ev k) = (l.filterMap (ev k)).tail := fun k l hl ↦ by
    cases l with | nil => exact ⟨rfl, rfl⟩ | cons c cs =>
      rcases hev : ev k c with _ | x
      · have := hl c (by simp); rw [hev] at this; cases this
      · simp [hev]
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [compStmt, uStepAux, TM2.stepAux]
    have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
      simpa [pushLookup] using hmk (Fin.last (pushCnt q)) (eσ.symm v) k
    have hS' : ∀ k' c, c ∈ Function.update S (eK k)
        (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') → (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2))
      (fun j s k' ↦ by simpa [pushLookup] using hmk j.castSucc s k') v _ hS'
    refine ⟨hinv, hdec.trans ?_⟩; congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [hev_last]); simp [hk, eK.injective.ne hk] ]
  | peek k f q ih =>
    dsimp only [compStmt, uStepAux, TM2.stepAux]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, (hht k _ (hS k)).1])⟩
  | pop k f q ih =>
    dsimp only [compStmt, uStepAux, TM2.stepAux]
    have hS' : ∀ k' c, c ∈ Function.update S (eK k) (S (eK k)).tail (eK k') →
        (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩; rw [Equiv.symm_apply_apply, (hht k _ (hS k)).1]
    congr 1; funext k'
    by_cases hk : k' =
      k <;> [ (subst hk; simp [(hht k' _ (hS k')).2]); simp [hk, eK.injective.ne hk] ]
  | load a q ih =>
    dsimp only [compStmt, uStepAux, TM2.stepAux]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [compStmt, uStepAux, TM2.stepAux]; cases c (eσ.symm v)
    · exact ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2))
        (fun j s k' ↦ by simpa [pushLookup] using hmk (Fin.natAdd (pushCnt q₁) j) s k') v S hS
    · exact ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2))
        (fun j s k' ↦ by simpa [pushLookup] using hmk (Fin.castAdd (pushCnt q₂) j) s k') v S hS
  | goto _ | halt => exact ⟨hS, by simp [compStmt, uStepAux, TM2.stepAux, decUCfg]⟩

private def wordsEq (n m : ℕ) : List (List (Fin n)) :=
  (fun prev ↦ (prev.map fun w ↦ (List.finRange n).map fun c ↦ c :: w).flatten)^[m] [[]]

private lemma mem_wordsEq_iff (n : ℕ) : ∀ m (w : List (Fin n)), w ∈ wordsEq n m ↔ w.length = m
  | 0, w => by simp [wordsEq]
  | m + 1, w => by
    rw [show wordsEq n (m + 1) =
      ((wordsEq n m).map fun w ↦ (List.finRange n).map fun c ↦ c :: w).flatten from
      Function.iterate_succ_apply' _ m [[]]]
    simp only [List.mem_flatten, List.mem_map, mem_wordsEq_iff n m]
    constructor
    · rintro ⟨_, ⟨_, hw', rfl⟩, hc⟩; rcases List.mem_map.mp hc with ⟨_, _, rfl⟩; simp [hw']
    · intro h
      cases w with
      | nil => simp at h
      | cons c cs =>
        exact ⟨_, ⟨cs, by simpa using h, rfl⟩, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩

private lemma primrec_wordsEq (n : ℕ) : Primrec (wordsEq n) :=
  Primrec.nat_iterate Primrec.id (Primrec.const [[]]) ((Primrec.list_flatten.comp
    (Primrec.list_map (Primrec.id (α := List (List (Fin n))))
      (Primrec.list_map (Primrec.const (List.finRange n))
        (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂)).comp
    Primrec.snd)

private lemma exists_computable_timeBound_of_tm2 {αΓ : Type} [Finite αΓ] {d : List αΓ → Bool}
    (M : TM2Computable (id : List αΓ → List αΓ) encodeBool d) :
    ∃ T : ℕ → ℕ, _root_.Computable T ∧
      Nonempty (TM2ComputableInParamTime (id : List αΓ → List αΓ) encodeBool
        (fun w ↦ T w.length) d) := by
  classical
  let _ := Fintype.ofFinite αΓ; obtain ⟨eΓ⟩ := Fintype.truncEquivFin αΓ
  let nΓ := Fintype.card αΓ; let tm := M.tm
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin
  obtain ⟨eK⟩ := Fintype.truncEquivFin tm.K; obtain ⟨eΛ⟩ := Fintype.truncEquivFin tm.Λ
  obtain ⟨eσ⟩ := Fintype.truncEquivFin tm.σ; obtain ⟨eC⟩ := Fintype.truncEquivFin (RawS tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (RawS tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawS tm k (eC.symm c)
  let mU : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compStmt eK eΛ eσ ev (tm.m (eΛ.symm l)) (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let inS : Fin nΓ → Fin C := fun x ↦ eC (.inl (M.inputAlphabet.symm (eΓ.symm x)))
  let initU : List (Fin nΓ) → UCfg nK nΛ nσ C := fun w ↦ (some (eΛ tm.main), eσ tm.initialState,
    Function.update (fun _ : Fin nK ↦ ([] : List (Fin C))) (eK tm.k₀) (w.map inS))
  have hiter_prim : Primrec₂ (fun (w : List (Fin nΓ)) (t : ℕ) ↦ (uStep mU)^[t] (initU w)) :=
    Primrec.nat_iterate Primrec.snd ((Primrec.pair (Primrec.const (some (eΛ tm.main)))
      (Primrec.pair (Primrec.const (eσ tm.initialState)) (primrec_upd_fin (eK tm.k₀)
        (Primrec.const (fun _ : Fin nK ↦ ([] : List (Fin C))))
        (Primrec.list_map Primrec.id ((primrec_fin_dom inS).comp Primrec.snd).to₂)))).comp
      Primrec.fst) ((primrec_uStep mU).comp Primrec.snd).to₂
  have hsound_iter : ∀ (w : List αΓ) (s : ℕ) (c : tm.Cfg),
      (flip bind tm.step)^[s] (some (initList tm (w.map M.inputAlphabet.symm))) = some c →
      (∀ k c', c' ∈ ((uStep mU)^[s] (initU (w.map eΓ))).2.2 (eK k) → (ev k c').isSome) ∧
      (∀ k < s, ((uStep mU)^[k] (initU (w.map eΓ))).1.isSome) ∧
      decUCfg eK eΛ eσ ev ((uStep mU)^[s] (initU (w.map eΓ))) = c := by
    intro w s; induction s with
    | zero =>
      intro c hc; obtain rfl := Option.some.inj hc
      refine ⟨fun k c hc ↦ ?_, fun _ hk ↦ by omega, cfg_ext (by simp [decUCfg, initU, initList])
        (by simp [decUCfg, initU, initList]) fun k ↦ ?_⟩
      · by_cases hk : k = tm.k₀
        · subst hk; simp only [initU, Function.iterate_zero, id_eq, Function.update_self,
            List.mem_map] at hc
          rcases hc with ⟨_, _, rfl⟩; simp [ev, inS, evalRawS]
        · simp [initU, Function.update_of_ne (eK.injective.ne hk)] at hc
      · by_cases hk : k = tm.k₀
        · subst hk
          simp [decUCfg, initU, initList, List.filterMap_map, ev, inS, evalRawS, Function.comp_def]
        · simp [decUCfg, initU, initList, hk]
    | succ s ih =>
      intro c hc; rw [Function.iterate_succ_apply'] at hc
      rcases hprev : (flip bind tm.step)^[s] (some (initList tm (w.map M.inputAlphabet.symm))) with
        _ | c₀
      · rw [hprev] at hc; cases hc
      · rw [hprev] at hc; rcases ih c₀ hprev with ⟨hinv₀, hsome₀, hdec₀⟩
        rcases hu : (uStep mU)^[s] (initU (w.map eΓ)) with ⟨ol, v, S⟩; rw [hu] at hinv₀ hdec₀
        rcases ol with _ | l
        · have : c₀.l = none := by rw [← hdec₀]; rfl
          rcases c₀ with ⟨_, cv, cS⟩; simp only at this; subst this
          change TM2.step tm.m ⟨none, cv, cS⟩ = some c at hc; cases hc
        · have ⟨hinv1, hdec1⟩ := uStepAux_sound eK eΛ eσ ev (tm.m (eΛ.symm l))
            (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) (fun _ _ _ ↦ by simp [ev, evalRawS]) v S hinv₀
          rw [← hdec₀] at hc; rw [Function.iterate_succ_apply', hu]
          refine ⟨hinv1, fun k hk ↦ ?_, hdec1.trans (Option.some.inj hc)⟩
          by_cases hks : k = s <;> [ (subst hks; rw [hu]; rfl); exact hsome₀ k (by omega) ]
  have hhalt_mono : ∀ (wF : List (Fin nΓ)) {t₁ t₂}, t₁ ≤ t₂ →
      ((uStep mU)^[t₁] (initU wF)).1 = none → ((uStep mU)^[t₂] (initU wF)).1 = none := by
    intro wF t₁ t₂ hle h; obtain ⟨d, rfl⟩ : ∃ d, t₂ = d + t₁ := ⟨t₂ - t₁, by omega⟩; clear hle
    rw [Function.iterate_add_apply]; generalize (uStep mU)^[t₁] (initU wF) = u at h ⊢
    induction d generalizing u with
    | zero => exact h
    | succ d ih =>
      rcases u with ⟨_, _,
        _⟩; simp only at h; subst h; rw [Function.iterate_succ_apply]; exact ih _ rfl
  let allHalted : ℕ → ℕ → Prop := fun m t ↦
    ((wordsEq nΓ m).filter fun wF ↦ ((uStep mU)^[t] (initU wF)).1.isSome) = []
  have hall_prim : Primrec₂ (fun m t : ℕ ↦ if allHalted m t then true else false) := by
    have hR : PrimrecRel (fun (wF : List (Fin nΓ)) (t : ℕ) ↦
        ((uStep mU)^[t] (initU wF)).1.isSome = true) :=
      Primrec.eq.comp ((Primrec.option_casesOn (Primrec.fst.comp
        (hiter_prim.comp Primrec.fst Primrec.snd)) (Primrec.const false)
        (Primrec.const true).to₂).of_eq fun p ↦ by cases ((uStep mU)^[p.2] (initU p.1)).1 <;> rfl)
        (Primrec.const true)
    have hflt : Primrec (fun p : ℕ × ℕ ↦
        (wordsEq nΓ p.1).filter fun wF ↦ ((uStep mU)^[p.2] (initU wF)).1.isSome) :=
      (hR.listFilter.comp ((primrec_wordsEq nΓ).comp Primrec.fst) Primrec.snd).of_eq fun _ ↦ by simp
    exact Primrec.ite (Primrec.eq.comp hflt (Primrec.const []))
      (Primrec.const true) (Primrec.const false)
  have hex : ∀ m : ℕ, ∃ t : ℕ, allHalted m t := fun m ↦ by
    have hper : ∀ wF : List (Fin nΓ), ∃ t, ((uStep mU)^[t] (initU wF)).1 = none := fun wF ↦ by
      let w : List αΓ := wF.map eΓ.symm; rcases M.outputsFun w with ⟨s, hs⟩
      have hdec := (hsound_iter w s _ hs).2.2; rw [show w.map eΓ = wF by simp [w]] at hdec
      refine ⟨s, ?_⟩; rcases h1 : ((uStep mU)^[s] (initU wF)).1 with _ | l
      · rfl
      · have : (decUCfg eK eΛ eσ ev ((uStep mU)^[s] (initU wF))).l = some (eΛ.symm l) := by
          simp [decUCfg, h1]
        rw [hdec] at this; cases this
    have hlist : ∀ L : List (List (Fin nΓ)), ∃ t, ∀ wF ∈ L, ((uStep mU)^[t] (initU wF)).1 = none :=
      fun L ↦ by induction L with
        | nil => exact ⟨0, fun _ h ↦ by cases h⟩
        | cons wF ws ih =>
          rcases hper wF with ⟨t₁, ht₁⟩; rcases ih with ⟨t₂, ht₂⟩
          exact ⟨max t₁ t₂, fun x hx ↦ (List.mem_cons.mp hx).elim
            (fun h ↦ h ▸ hhalt_mono _ (le_max_left _ _) ht₁)
            (fun h ↦ hhalt_mono _ (le_max_right _ _) (ht₂ x h))⟩
    rcases hlist (wordsEq nΓ m) with ⟨t, ht⟩
    exact ⟨t, List.filter_eq_nil_iff.mpr fun wF hwF ↦ by rw [ht wF hwF]; simp⟩
  let T : ℕ → ℕ := fun m ↦ Nat.find (hex m)
  have hT_comp : _root_.Computable T := by
    let p : ℕ → ℕ →. Bool := fun m t ↦ Part.some (if allHalted m t then true else false)
    have hp : Partrec₂ p := hall_prim.to_comp.partrec
    exact (Partrec.rfind hp).of_eq fun m ↦ by
      change Nat.rfind (p m) = Part.some (T m); rw [Part.eq_some_iff, Nat.mem_rfind]
      exact ⟨by simp [p, T, Nat.find_spec (hex m)],
        fun {k} hk ↦ by simp [p, Nat.find_min (hex m) hk]⟩
  refine ⟨T, hT_comp, ⟨{ toTM2ComputableAux := M.toTM2ComputableAux, outputsFun := fun w ↦ ?_ }⟩⟩
  rcases M.outputsFun w with ⟨s, hs⟩
  have hspec := List.filter_eq_nil_iff.mp (Nat.find_spec (hex w.length)) (w.map eΓ)
    ((mem_wordsEq_iff nΓ w.length _).mpr (by simp))
  have hnone : ((uStep mU)^[T w.length] (initU (w.map eΓ))).1 = none := by
    dsimp only [T] at hspec ⊢
    cases h1 : ((uStep mU)^[Nat.find (hex w.length)] (initU (w.map eΓ))).1
    · rfl
    · rw [h1] at hspec; simp at hspec
  have hs_le : s ≤ T w.length := by
    by_contra hlt; have hsome := (hsound_iter w s _ hs).2.1 (T w.length) (by omega)
    rw [hnone] at hsome; simp at hsome
  exact { steps := s, evals_in_steps := hs, steps_le_m := hs_le }

/-- Decidability + kernelization implies FPT (`Downey–Fellows–Cygan`, converse direction). -/
theorem inFPT_of_kernelization_of_decidable {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (hDec : IsDecidableLanguage ea L) (hKer : ∃ K : α → α, IsKernelization ea κ L K) :
    IsFixedParameterTractable ea κ L := by
  rcases hDec with ⟨d, hd, ⟨Md⟩⟩; rcases hKer with ⟨K, hKpoly, hKmem, g, hg, hKlen⟩
  rcases exists_computable_timeBound_of_tm2 Md with ⟨T, hT, ⟨MT⟩⟩
  have hDfpt : ComputableInFPTTime ea encodeBool (fun y ↦ (ea y).length) (fun y ↦ d (ea y)) :=
    computableInFPTTime_iff.mpr ⟨T, 0, hT, ⟨{
      toTM2ComputableAux := MT.toTM2ComputableAux
      outputsFun := fun y ↦ by simpa using MT.outputsFun (ea y) }⟩⟩
  exact inFPT_iff.mpr ⟨fun x ↦ d (ea (K x)), fun x ↦ (hKmem x).symm.trans (hd (K x)),
    hKpoly.computableInFPTTime.comp hDfpt ⟨g, hg, hKlen⟩⟩

/-- **Downey–Fellows–Cygan FPT–Kernelization Equivalence** on canonical string languages. -/
theorem fpt_iff_decidable_existsKernelization {αΓ : Type} [Finite αΓ]
    (κ : List αΓ → ℕ) (L : Set (List αΓ)) :
    IsFixedParameterTractable (id : List αΓ → List αΓ) κ L ↔
      IsDecidableLanguage (id : List αΓ → List αΓ) L ∧
      ∃ K : List αΓ → List αΓ, IsKernelization (id : List αΓ → List αΓ) κ L K := by
  refine ⟨fun hFPT ↦ ⟨?_, existsKernelization_of_inFPT hFPT⟩,
    fun ⟨hDec, hKer⟩ ↦ inFPT_of_kernelization_of_decidable hDec hKer⟩
  rcases inFPT_iff.mp hFPT with ⟨d, hd, hFd⟩
  rcases computableInFPTTime_iff.mp hFd with ⟨_, _, _, ⟨M⟩⟩
  exact ⟨d, hd, ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
                   outputsFun := fun w ↦ (M.outputsFun w).toEvalsTo }⟩⟩

/-- Non-vacuity witness for the FPT–kernelization equivalence on nonempty binary strings. -/
private theorem fpt_kernelization_nonempty_bool_witness :
    let L : Set (List Bool) := {w | w ≠ []}; let κ : List Bool → ℕ := fun w ↦ w.length
    IsFixedParameterTractable (id : List Bool → List Bool) κ L ∧
    IsDecidableLanguage (id : List Bool → List Bool) L ∧
    (∃ K : List Bool → List Bool, IsKernelization (id : List Bool → List Bool) κ L K) ∧
    [true] ∈ L ∧ ([] : List Bool) ∉ L := by
  intro L κ
  have hdecP : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun w : List Bool ↦ !(w.isEmpty)) :=
    (((computableInPolyTime_const id unaryUnit 0).prodMk
      (computableInPolyTime_length id)).comp computableInPolyTime_lt_unary).of_eq
        fun w ↦ by cases w <;> rfl
  have hFPT : IsFixedParameterTractable (id : List Bool → List Bool) κ L :=
    inFPT_iff.mpr ⟨fun w ↦ !w.isEmpty, fun w ↦ by cases w <;> simp [L], hdecP.computableInFPTTime⟩
  rcases (fpt_iff_decidable_existsKernelization κ L).mp hFPT with ⟨hDec, hKer⟩
  exact ⟨hFPT, hDec, hKer, by simp [L], by simp [L]⟩

end PaperLib.Computability.SchaeferHolantKernel
