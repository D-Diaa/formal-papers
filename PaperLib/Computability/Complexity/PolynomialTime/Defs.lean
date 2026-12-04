module

public import Mathlib.Computability.TuringMachine.Computable

/-!
# Polynomial Evaluation Bounds, Stack-Growth Envelopes, and Time-Bounded Complexity

This module develops monotonicity and superposition bounds for univariate polynomials over `ℕ`,
syntactic stack-growth bounds and polynomial output-length envelopes for multi-stack Turing machines
(`Turing.FinTM2`), disjoint-sum product list encodings (`Computability.encodeProdList`), and the
deterministic time-bounded (`Computability.ComputableInTime`) and polynomial-time
(`Computability.ComputableInPolyTime`) function complexity classes.

## Main declarations

- `Polynomial.monotone_eval_nat`, `Polynomial.eval_le_eval_comp_of_le`: monotonicity and
  superposition bounds for univariate polynomials over `ℕ`.
- `Turing.TM2.Stmt.pushBound`, `Turing.FinTM2.stepPushBound`,
  `Turing.TM2OutputsInTime.length_le`, `Turing.TM2ComputableInPolyTime.outputBoundPoly`,
  `Turing.TM2ComputableInPolyTime.length_output_le`: syntactic stack-growth bounds and polynomial
  output-length envelopes for polynomial-time multi-stack machines.
- `Turing.TM2OutputsInTime.mono`, `Turing.TM2ComputableInTime.mono`,
  `Computability.encodeProdList`, `Computability.ComputableInTime`,
  `Computability.computableInTime_iff_exists_time_eq`, `Computability.ComputableInTime.mono`,
  `Computability.ComputableInPolyTime`, `Computability.computableInPolyTime_iff_exists_poly`,
  `Computability.ComputableInPolyTime.exists_output_length_poly`: time-bounded and polynomial-time
  function complexity predicates and disjoint-sum product list encoding.
-/

public section

namespace Polynomial

/-- Every polynomial `p : Polynomial ℕ` with natural-number coefficients defines a monotone
evaluation function `n ↦ p.eval n` on `ℕ`. -/
theorem monotone_eval_nat (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    intro a b hab; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hr hab) (hs hab)
  | monomial k c =>
    intro a b hab; simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

/-- Superposition bound for polynomials over `ℕ`: if `g n ≤ q.eval n` for all `n : ℕ`, then
`p.eval (g n) ≤ (p.comp q).eval n` for all `n : ℕ`. -/
theorem eval_le_eval_comp_of_le (p q : Polynomial ℕ) {g : ℕ → ℕ}
    (hg : ∀ n, g n ≤ q.eval n) (n : ℕ) : p.eval (g n) ≤ (p.comp q).eval n := by
  rw [Polynomial.eval_comp]; exact p.monotone_eval_nat (hg n)

end Polynomial

namespace Turing

open Computability StateTransition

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
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

namespace TM2.Stmt

/-- Syntactic upper bound on the number of `push` operations along any execution branch of a
`TM2.Stmt`. -/
def pushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.pushBound + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => q.pushBound
  | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
  | .goto _ | .halt => 0

/-- Definitional unfolding of `Turing.TM2.Stmt.pushBound`. -/
lemma pushBound_def {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (s : Stmt Γ Λ σ) :
    s.pushBound =
      match s with
      | .push _ _ q => q.pushBound + 1
      | .peek _ _ q | .pop _ _ q | .load _ q => q.pushBound
      | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
      | .goto _ | .halt => 0 := by cases s <;> rfl

/-- `pushBound` increments by `1` on a `Stmt.push` instruction. -/
@[simp, grind =]
lemma pushBound_push {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (f : σ → Γ k)
    (q : Stmt Γ Λ σ) : (Stmt.push k f q).pushBound = q.pushBound + 1 := by rfl

/-- `pushBound` is unchanged by a `Stmt.peek` instruction. -/
@[simp, grind =]
lemma pushBound_peek {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek k f q).pushBound = q.pushBound := by rfl

/-- `pushBound` is unchanged by a `Stmt.pop` instruction. -/
@[simp, grind =]
lemma pushBound_pop {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop k f q).pushBound = q.pushBound := by rfl

/-- `pushBound` is unchanged by a `Stmt.load` instruction. -/
@[simp, grind =]
lemma pushBound_load {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load a q).pushBound = q.pushBound := by rfl

/-- `pushBound` takes the maximum across the two arms of a `Stmt.branch` instruction. -/
@[simp, grind =]
lemma pushBound_branch {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (c : σ → Bool)
    (q₁ q₂ : Stmt Γ Λ σ) :
    (Stmt.branch c q₁ q₂).pushBound = max q₁.pushBound q₂.pushBound := by rfl

/-- `pushBound` is `0` on a `Stmt.goto` instruction. -/
@[simp, grind =]
lemma pushBound_goto {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (l : σ → Λ) :
    (Stmt.goto (Γ := Γ) l).pushBound = 0 := by rfl

/-- `pushBound` is `0` on `Stmt.halt`. -/
@[simp, grind =]
lemma pushBound_halt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    (Stmt.halt : Stmt Γ Λ σ).pushBound = 0 := by rfl

/-- Executing `TM2.stepAux s v S` increases the length of each stack `k` by at most
`s.pushBound`. -/
theorem length_stepAux_stk_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux s v S).stk k).length ≤ (S k).length + s.pushBound := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushBound_push]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => simpa only [TM2.stepAux, pushBound_peek] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushBound_pop]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | load a q ih => simpa only [TM2.stepAux, pushBound_load] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound_branch]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

end TM2.Stmt

namespace FinTM2

/-- Maximum syntactic `pushBound` across all labeled statements of a `FinTM2` machine. -/
def stepPushBound (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).pushBound

/-- Definitional unfolding of `Turing.FinTM2.stepPushBound`. -/
lemma stepPushBound_def (tm : FinTM2) :
    tm.stepPushBound = (let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).pushBound) := by rfl

/-- Every labeled statement `tm.m l` has `pushBound` at most `tm.stepPushBound`. -/
theorem pushBound_le_stepPushBound (tm : FinTM2) (l : tm.Λ) :
    (tm.m l).pushBound ≤ tm.stepPushBound := by
  let _ := tm.ΛFin; exact Finset.le_sup (f := fun l' ↦ (tm.m l').pushBound) (Finset.mem_univ l)

/-- A single step of `tm : FinTM2` increases the length of each stack `k` by at most
`tm.stepPushBound`. -/
theorem length_step_stk_le (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + tm.stepPushBound := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← Option.some.inj h]
    exact (TM2.Stmt.length_stepAux_stk_le (tm.m l) v S k).trans
      (Nat.add_le_add_left (tm.pushBound_le_stepPushBound l) _)

/-- Iterating `tm.step` for `t` steps increases the length of each stack `k` by at most
`t * tm.stepPushBound`. -/
theorem length_iterate_step_stk_le (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * tm.stepPushBound := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, iterate_bind_none] at h; cases h
    · rw [iterate_bind_some_step tm.step t hstep] at h
      have h₁ := tm.length_step_stk_le hstep k
      have h₂ := ih h
      rw [Nat.succ_mul]; omega

end FinTM2

private lemma length_initList_stk_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  simp only [initList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]

/-- Syntactic stack-growth bound: if `tm` outputs `L'` from input `L` in at most `m` steps, then
`L'.length ≤ L.length + m * tm.stepPushBound`. -/
theorem TM2OutputsInTime.length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
    L'.length ≤ L.length + m * tm.stepPushBound := by
  have hiter := tm.length_iterate_step_stk_le h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (length_initList_stk_le tm L tm.k₁)
    (Nat.mul_le_mul_right _ h.steps_le_m))

/-- Monotone weakening of step budgets for `TM2OutputsInTime`. -/
def TM2OutputsInTime.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : TM2OutputsInTime tm L L' m₁) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm L L' m₂ where
  toEvalsTo := h.toEvalsTo
  steps_le_m := h.steps_le_m.trans hm

/-- Monotone weakening of time functions for `TM2ComputableInTime`, replacing the bundled time
bound with any pointwise larger `T : ℕ → ℕ`. -/
def TM2ComputableInTime.mono {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInTime ea eb f) {T : ℕ → ℕ}
    (hT : ∀ n, h.time n ≤ T n) : TM2ComputableInTime ea eb f where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := T
  outputsFun a := (h.outputsFun a).mono (hT (ea a).length)

/-- Explicit polynomial `X + C h.tm.stepPushBound * h.time` bounding the output encoding length of
any polynomial-time multi-stack computation `h`. -/
noncomputable def TM2ComputableInPolyTime.outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C h.tm.stepPushBound * h.time

/-- Definitional unfolding of `Turing.TM2ComputableInPolyTime.outputBoundPoly`. -/
lemma TM2ComputableInPolyTime.outputBoundPoly_def {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) :
    h.outputBoundPoly = Polynomial.X + Polynomial.C h.tm.stepPushBound * h.time := by rfl

/-- Evaluation formula for `Turing.TM2ComputableInPolyTime.outputBoundPoly` at input length `n`. -/
@[simp, grind =]
lemma TM2ComputableInPolyTime.eval_outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (n : ℕ) :
    h.outputBoundPoly.eval n = n + h.tm.stepPushBound * h.time.eval n := by simp [outputBoundPoly]

/-- Every `h : TM2ComputableInPolyTime ea eb f` satisfies `(eb (f a)).length ≤
h.outputBoundPoly.eval (ea a).length` for all `a : α`. -/
theorem TM2ComputableInPolyTime.length_output_le {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ h.outputBoundPoly.eval (ea a).length := by
  have hout := (h.outputsFun a).length_le
  simp only [List.length_map] at hout
  rw [eval_outputBoundPoly, mul_comm]; exact hout

end Turing

namespace Computability

open Turing

/-- Canonical disjoint-sum list encoding of Cartesian pairs `(a, b) : α × β`, mapping symbols of
`ea a` via `Sum.inl` followed by symbols of `eb b` via `Sum.inr` (matching `encodingProd`). -/
def encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr

/-- Definitional unfolding of `Computability.encodeProdList`. -/
lemma encodeProdList_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    encodeProdList ea eb p = (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr := by rfl

/-- Evaluation of `Computability.encodeProdList` on a pair `(a, b)`. -/
@[simp, grind =]
lemma encodeProdList_apply {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (a : α) (b : β) :
    encodeProdList ea eb (a, b) = (ea a).map Sum.inl ++ (eb b).map Sum.inr := by rfl

/-- The length of `encodeProdList ea eb p` equals the sum of the component encoding lengths. -/
@[simp, grind =]
lemma length_encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (p : α × β) : (encodeProdList ea eb p).length = (ea p.1).length + (eb p.2).length := by
  simp [encodeProdList]

/-- `encodingProd ea eb` has `Computability.encodeProdList ea.encode eb.encode` as its encoding
map. -/
@[simp, grind =]
lemma encodingProd_encode_eq_encodeProdList {α β αΓ βΓ : Type}
    (ea : Encoding α αΓ) (eb : Encoding β βΓ) :
    (encodingProd ea eb).encode = encodeProdList ea.encode eb.encode := by rfl

/-- Deterministic time-$T$ computability ($\mathrm{FDTIME}_{e_\alpha, e_\beta}(T)$): a map
`f : α → β` is computable in time `T : ℕ → ℕ` relative to `(ea, eb)` if there exists a multi-stack
machine computing `f` whose step bound is pointwise at most `T`. -/
def ComputableInTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (T : ℕ → ℕ) (f : α → β) : Prop :=
  ∃ h : TM2ComputableInTime ea eb f, ∀ n, h.time n ≤ T n

/-- Definitional unfolding of `Computability.ComputableInTime`. -/
lemma computableInTime_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (T : ℕ → ℕ) (f : α → β) :
    ComputableInTime ea eb T f = (∃ h : TM2ComputableInTime ea eb f, ∀ n, h.time n ≤ T n) := by rfl

/-- Equivalence characterization of `Computability.ComputableInTime`. -/
@[simp, grind =]
lemma computableInTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {T : ℕ → ℕ} {f : α → β} :
    ComputableInTime ea eb T f ↔ ∃ h : TM2ComputableInTime ea eb f, ∀ n, h.time n ≤ T n := Iff.rfl

/-- Exact-bound characterization of `ComputableInTime`: `f` is computable in time `T` if and only
if there exists a `TM2ComputableInTime` witness whose bundled time function equals `T`. -/
theorem computableInTime_iff_exists_time_eq {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {T : ℕ → ℕ} {f : α → β} :
    ComputableInTime ea eb T f ↔ ∃ h : TM2ComputableInTime ea eb f, h.time = T :=
  ⟨fun ⟨h, hT⟩ ↦ ⟨h.mono hT, rfl⟩, fun ⟨h, hEq⟩ ↦ ⟨h, fun n ↦ by rw [hEq]⟩⟩

/-- Monotone weakening of time bounds for `ComputableInTime`. -/
theorem ComputableInTime.mono {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {T₁ T₂ : ℕ → ℕ} {f : α → β} (h : ComputableInTime ea eb T₁ f) (hT : ∀ n, T₁ n ≤ T₂ n) :
    ComputableInTime ea eb T₂ f :=
  let ⟨M, hM⟩ := h; ⟨M, fun n ↦ (hM n).trans (hT n)⟩

/-- Deterministic polynomial-time computability ($\mathrm{FP}_{e_\alpha, e_\beta}$): `f : α → β`
is computable in polynomial time relative to `(ea, eb)` if `TM2ComputableInPolyTime ea eb f` is
nonempty. -/
def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

/-- Definitional unfolding of `Computability.ComputableInPolyTime`. -/
lemma computableInPolyTime_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) :
    ComputableInPolyTime ea eb f = Nonempty (TM2ComputableInPolyTime ea eb f) := by rfl

/-- Equivalence characterization of `Computability.ComputableInPolyTime`. -/
@[simp, grind =]
lemma computableInPolyTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} :
    ComputableInPolyTime ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) := Iff.rfl

/-- Characterization of `ComputableInPolyTime` via `ComputableInTime` under a polynomial step
bound `p : Polynomial ℕ`. -/
theorem computableInPolyTime_iff_exists_poly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} :
    ComputableInPolyTime ea eb f ↔
      ∃ p : Polynomial ℕ, ComputableInTime ea eb (fun n ↦ p.eval n) f :=
  ⟨fun ⟨h⟩ ↦ ⟨h.time, h.toTM2ComputableInTime, fun _ ↦ le_rfl⟩,
   fun ⟨p, h, hp⟩ ↦ ⟨⟨h.toTM2ComputableAux, p, fun a ↦ (h.outputsFun a).mono (hp _)⟩⟩⟩

/-- Every polynomial-time computable function admits a polynomial bound on its output encoding
length in terms of its input encoding length. -/
theorem ComputableInPolyTime.exists_output_length_poly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length :=
  let ⟨h⟩ := hf; ⟨h.outputBoundPoly, h.length_output_le⟩

end Computability
