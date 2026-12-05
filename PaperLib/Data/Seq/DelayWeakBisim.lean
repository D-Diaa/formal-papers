module

public import Mathlib.Data.Seq.Defs
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Option.Basic
import Mathlib.Data.Seq.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Use

/-!
# Capretta's Delay Monad, Weak Bisimilarity, and Elgot–Goncharov Guarded Iteration

This module develops Capretta's coinductive delay monad `DelayComputation` directly as Mathlib's
`Computation`, establishes its equivalence with `Option`-stepped `Stream'.Seq` sequences, connects
strong bisimilarity (`Computation.IsBisimulation`) to equality, develops operational
termination-sensitive weak bisimilarity (`WeakDelayBisim`), proves it coincides with
`Computation.Equiv` (`~`) as an equivalence and bind congruence, and constructs Elgot–Goncharov
guarded iteration (`guardedFeedback`) with unfolding, strong uniqueness, naturality, and sharpness
witnesses under standard Lean axioms.

## Main declarations

* `PaperLib.Data.Seq.DelayWeakBisim.DelayComputation`, `now`, `later`, `laterN`, `never`,
  `step`, `corec`, `map`, `bind`, `delayComputationEquivSum`: delay operations and coalgebraic
  isomorphism directly over `Computation`.
* `PaperLib.Data.Seq.DelayWeakBisim.IsDelaySeq`, `DelaySeq`, `delayComputationEquivSeq`:
  isomorphism between `Computation` and `Option`-stepped `Stream'.Seq` sequences.
* `PaperLib.Data.Seq.DelayWeakBisim.IsStrongDelayBisim`, `StrongDelayBisim`,
  `strongDelayBisim_iff_eq`: coinductive strong bisimilarity via `Computation.IsBisimulation`
  and strong monad laws.
* `PaperLib.Data.Seq.DelayWeakBisim.ConvergesTo`, `IsWeakDelayBisim`, `WeakDelayBisim`,
  `weakDelayBisim_iff_convergesTo`, `weakDelayBisim_iff_equiv`,
  `weakDelayBisim_isEquivalence_bindCongr`: termination-sensitive weak bisimilarity, coincidence
  with `Computation.Equiv`, equivalence, and Kleisli-bind congruence.
* `PaperLib.Data.Seq.DelayWeakBisim.IsGuardedStep`, `guardedFeedback`, `guardedFeedback_unfold`,
  `guardedFeedback_uniqueUpToStrongBisim`, `guardedFeedback_map`, `guardedFeedback_bind`,
  `guardedFeedback_uniform`, `guardedFeedback_weakDelayBisim_congr`: Elgot–Goncharov guarded
  iteration, naturality, and weak-bisimilarity congruence.

## References

* V. Capretta, *General Recursion via Coinductive Types*, Logical Methods in Computer Science 1
  (2:1), 2005, doi:10.2168/lmcs-1(2:1)2005, arXiv:cs/0505037.
* T. Altenkirch, N. A. Danielsson, and N. Kraus, *Partiality, Revisited: The Partiality Monad as
  a Quotient Inductive-Inductive Type*, 2016, doi:10.48550/arxiv.1610.09254, arXiv:1610.09254.
* S. Goncharov, L. Schröder, C. Rauch, and J. Jakob, *Unguarded Recursion on Coinductive
  Resumptions*, Logical Methods in Computer Science 14 (3:10), 2018,
  doi:10.23638/lmcs-14(3:10)2018, arXiv:1405.0854.
* S. L. Bloom and Z. Ésik, *Iteration Theories*, EATCS Monographs on Theoretical Computer Science,
  Springer-Verlag, Berlin, 1993, doi:10.1007/978-3-642-78034-9.
-/

public section

namespace PaperLib.Data.Seq.DelayWeakBisim

open scoped Computation

universe u v w

/-! ## Core delay monad aliases and coalgebraic operations over `Computation` -/

/-- Capretta's delay monad `DelayComputation α`, realized directly by Mathlib's coinductive
`Computation α`. -/
abbrev DelayComputation (α : Type u) : Type u := Computation α

theorem delayComputation_def (α : Type u) :
    DelayComputation α = Computation α := by rfl

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Immediate termination at `a : α`. -/
abbrev now (a : α) : DelayComputation α := Computation.pure a

/-- Prepend a single silent delay step. -/
abbrev later (d : DelayComputation α) : DelayComputation α := Computation.think d

/-- Prepend `n` silent delay steps. -/
abbrev laterN (n : ℕ) (d : DelayComputation α) : DelayComputation α :=
  Computation.thinkN d n

/-- Non-terminating computation consisting solely of infinitely many delay steps. -/
abbrev never : DelayComputation α := Computation.empty α

/-- One-step coalgebraic observation of a delay computation. -/
abbrev step (d : DelayComputation α) : α ⊕ DelayComputation α :=
  Computation.destruct d

/-- Coalgebraic corecursor into `Computation α`. -/
abbrev corec (f : β → α ⊕ β) (b : β) : DelayComputation α :=
  Computation.corec f b

/-- Functorial action on delay computations. -/
abbrev map (f : α → β) (d : DelayComputation α) : DelayComputation β :=
  Computation.map f d

/-- Sequential composition (`bind`) on delay computations. -/
abbrev bind (d : Computation α) (f : α → Computation β) :
    DelayComputation β :=
  Computation.bind d f

theorem now_def (a : α) : now a = Computation.pure a := by rfl

theorem later_def (d : Computation α) : later d = Computation.think d := by rfl

theorem laterN_def (n : ℕ) (d : Computation α) : laterN n d = Computation.thinkN d n := by rfl

theorem never_def : (never : Computation α) = Computation.empty α := by rfl

theorem step_def (d : Computation α) : step d = Computation.destruct d := by rfl

theorem corec_def (f : β → α ⊕ β) (b : β) : corec f b = Computation.corec f b := by rfl

theorem map_def (f : α → β) (d : Computation α) : map f d = Computation.map f d := by rfl

theorem bind_def (d : Computation α) (f : α → Computation β) :
    bind d f = Computation.bind d f := by rfl

theorem step_now (a : α) : step (now a) = Sum.inl a := Computation.destruct_pure a

theorem step_later (d : Computation α) : step (later d) = Sum.inr d :=
  Computation.destruct_think d

theorem step_never : step (never : Computation α) = Sum.inr never := Computation.destruct_empty

theorem step_corec (f : β → α ⊕ β) (b : β) :
    step (corec f b) = Sum.map id (corec f) (f b) := by
  rw [step_def, corec_def, Computation.corec_eq]
  cases f b <;> rfl

theorem corec_inl {f : β → α ⊕ β} {b : β} {a : α} (h : f b = Sum.inl a) :
    corec f b = now a := by
  apply Computation.destruct_eq_pure
  simp [h]

theorem corec_inr {f : β → α ⊕ β} {b b' : β} (h : f b = Sum.inr b') :
    corec f b = later (corec f b') := by
  apply Computation.destruct_eq_think
  simp [h]

theorem now_eq_of_step {d : Computation α} {a : α} (h : step d = Sum.inl a) :
    d = now a :=
  Computation.destruct_eq_pure h

theorem later_eq_of_step {d d' : Computation α} (h : step d = Sum.inr d') :
    d = later d' :=
  Computation.destruct_eq_think h

theorem step_injective : Function.Injective (@step α) := by
  intro d₁ d₂ h
  rcases h₁ : step d₁ with a | d₁'
  · rw [now_eq_of_step h₁, now_eq_of_step (h.symm.trans h₁)]
  · rw [later_eq_of_step h₁, later_eq_of_step (h.symm.trans h₁)]

@[scoped simp, scoped grind =]
theorem step_eq_step {d₁ d₂ : Computation α} : step d₁ = step d₂ ↔ d₁ = d₂ :=
  step_injective.eq_iff

@[scoped simp, scoped grind =]
theorem now_inj {a₁ a₂ : α} : now a₁ = now a₂ ↔ a₁ = a₂ := by
  rw [← step_eq_step, step_now, step_now]; exact Sum.inl_injective.eq_iff

@[scoped simp, scoped grind =]
theorem later_inj {d₁ d₂ : Computation α} : later d₁ = later d₂ ↔ d₁ = d₂ := by
  rw [← step_eq_step, step_later, step_later]; exact Sum.inr_injective.eq_iff

@[scoped simp]
theorem now_ne_later {a : α} {d : Computation α} : now a ≠ later d := by
  intro h; apply_fun step at h; simp at h

@[scoped simp]
theorem later_ne_now {d : Computation α} {a : α} : later d ≠ now a := now_ne_later.symm

theorem never_eq_later_never : (never : Computation α) = later never :=
  Computation.think_empty

/-- Coalgebraic isomorphism `Computation α ≃ α ⊕ Computation α`. -/
def delayComputationEquivSum : Computation α ≃ α ⊕ Computation α where
  toFun := Computation.destruct
  invFun := Sum.elim Computation.pure Computation.think
  left_inv d := by
    rcases h : Computation.destruct d with a | d'
    · exact (Computation.destruct_eq_pure h).symm
    · exact (Computation.destruct_eq_think h).symm
  right_inv x := by cases x <;> simp

@[simp, grind =]
theorem delayComputationEquivSum_apply (d : Computation α) :
    delayComputationEquivSum d = Computation.destruct d := by rfl

@[simp, grind =]
theorem delayComputationEquivSum_symm_apply (x : α ⊕ Computation α) :
    delayComputationEquivSum.symm x = Sum.elim Computation.pure Computation.think x := by rfl

@[scoped simp, scoped grind =]
theorem laterN_zero (d : Computation α) : laterN 0 d = d := by rfl

@[scoped simp, scoped grind =]
theorem laterN_succ (n : ℕ) (d : Computation α) :
    laterN (n + 1) d = later (laterN n d) := by rfl

private theorem laterN_eq_iterate (n : ℕ) (d : Computation α) :
    laterN n d = later^[n] d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [laterN_succ, ih, Function.iterate_succ_apply']

theorem laterN_add (m n : ℕ) (d : Computation α) :
    laterN (m + n) d = laterN m (laterN n d) := by
  simp only [laterN_eq_iterate, Function.iterate_add_apply]

@[scoped simp, scoped grind =]
theorem laterN_never (n : ℕ) : laterN n (never : Computation α) = never := by
  rw [laterN_eq_iterate]; exact Function.iterate_fixed never_eq_later_never.symm n

theorem map_now (f : α → β) (a : α) : map f (now a) = now (f a) := Computation.map_pure f a

theorem map_later (f : α → β) (d : Computation α) :
    map f (later d) = later (map f d) := Computation.map_think f d

@[scoped simp, scoped grind =]
theorem map_laterN (f : α → β) (n : ℕ) (d : Computation α) :
    map f (laterN n d) = laterN n (map f d) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[scoped simp, scoped grind =]
theorem map_never (f : α → β) : map f (never : Computation α) = never := by
  apply Computation.eq_empty_of_not_terminates
  intro h
  exact Computation.not_terminates_empty ((Computation.terminates_map_iff f _).1 h)

theorem bind_now (a : α) (f : α → Computation β) : bind (now a) f = f a :=
  Computation.ret_bind a f

theorem bind_later (d : Computation α) (f : α → Computation β) :
    bind (later d) f = later (bind d f) := Computation.think_bind d f

@[scoped simp, scoped grind =]
theorem bind_laterN (n : ℕ) (d : Computation α) (f : α → Computation β) :
    bind (laterN n d) f = laterN n (bind d f) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[scoped simp, scoped grind =]
theorem bind_never (f : α → Computation β) :
    bind (never : Computation α) f = never := by
  apply Computation.eq_empty_of_not_terminates
  rintro ⟨b, hb⟩
  rcases Computation.exists_of_mem_bind hb with ⟨a, ha, _⟩
  exact Computation.notMem_empty a ha

theorem bind_pure_eq (d : Computation α) : bind d now = d := Computation.bind_pure' d

theorem bind_assoc_eq (d : Computation α) (f : α → Computation β) (g : β → Computation γ) :
    bind (bind d f) g = bind d fun a => bind (f a) g := Computation.bind_assoc d f g

theorem map_eq_bind_now (f : α → β) (d : Computation α) :
    map f d = bind d (now ∘ f) := (Computation.bind_pure f d).symm

theorem bind_map_left (f : α → β) (d : Computation α) (g : β → Computation γ) :
    bind (map f d) g = bind d (g ∘ f) := by
  rw [map_eq_bind_now, bind_assoc_eq]
  congr 1; funext a; exact bind_now (f a) g

theorem map_bind_right (g : β → γ) (d : Computation α) (f : α → Computation β) :
    map g (bind d f) = bind d (fun a => map g (f a)) := by
  rw [map_eq_bind_now, bind_assoc_eq]
  congr 1; funext a; exact (map_eq_bind_now g (f a)).symm

/-! ## Isomorphism with `Option`-stepped `Stream'.Seq` -/

/-- A sequence `s : Stream'.Seq (Option α)` represents a delay computation when it is
nonempty, never terminates right after a `none` tick, and terminates immediately after the
first `some a` value. -/
def IsDelaySeq {α : Type u} (s : Stream'.Seq (Option α)) : Prop :=
  (s.get? 0).isSome ∧
    (∀ n : ℕ, s.get? n = some none → (s.get? (n + 1)).isSome) ∧
      ∀ (n : ℕ) (a : α), s.get? n = some (some a) → s.get? (n + 1) = none

theorem isDelaySeq_def {s : Stream'.Seq (Option α)} :
    IsDelaySeq s ↔
      (s.get? 0).isSome ∧
        (∀ n : ℕ, s.get? n = some none → (s.get? (n + 1)).isSome) ∧
          ∀ (n : ℕ) (a : α), s.get? n = some (some a) → s.get? (n + 1) = none := Iff.rfl

/-- Subtype of `Stream'.Seq (Option α)` satisfying `IsDelaySeq`. -/
@[expose]
def DelaySeq (α : Type u) : Type u :=
  { s : Stream'.Seq (Option α) // IsDelaySeq s }

theorem delaySeq_def (α : Type u) :
    DelaySeq α = { s : Stream'.Seq (Option α) // IsDelaySeq s } := by rfl

@[ext]
theorem delaySeq_ext {s₁ s₂ : DelaySeq α} (h : ∀ n, s₁.1.get? n = s₂.1.get? n) :
    s₁ = s₂ := Subtype.ext (Stream'.Seq.ext h)

/-- Immediate value as an `Option`-stepped sequence `[some a]`. -/
def delaySeqNow (a : α) : DelaySeq α :=
  ⟨Stream'.Seq.cons (some a) Stream'.Seq.nil, by
    refine ⟨rfl, fun n hn => ?_, fun n b hn => ?_⟩
    · cases n <;> simp at hn
    · cases n with | zero => rfl | succ n => simp at hn⟩

/-- Prepend a silent `none` tick to a `DelaySeq α`. -/
def delaySeqLater (s : DelaySeq α) : DelaySeq α :=
  ⟨Stream'.Seq.cons none s.1, by
    refine ⟨rfl, fun n hn => ?_, fun n b hn => ?_⟩
    · cases n with | zero => exact s.2.1 | succ n => exact s.2.2.1 n hn
    · cases n with | zero => simp at hn | succ n => exact s.2.2.2 n b hn⟩

/-- Non-terminating `DelaySeq α` emitting `none` at every step. -/
def delaySeqNever : DelaySeq α :=
  ⟨Stream'.Seq.ofStream (Stream'.const none), by
    refine ⟨rfl, fun _ _ => rfl, fun n b hn => ?_⟩
    have h0 : (Stream'.Seq.ofStream (Stream'.const (none : Option α))).get? n = some none := rfl
    rw [h0] at hn; cases hn⟩

theorem isDelaySeq_tail_of_head_none {s : Stream'.Seq (Option α)}
    (hs : IsDelaySeq s) (h0 : s.get? 0 = some none) : IsDelaySeq s.tail :=
  ⟨by simpa using hs.2.1 0 h0, fun n hn => hs.2.1 (n + 1) hn,
    fun n a hn => hs.2.2 (n + 1) a hn⟩

/-- One-step observation on `DelaySeq α`. -/
def delaySeqStep (s : DelaySeq α) : α ⊕ DelaySeq α :=
  match h : s.1.get? 0 with
  | none => absurd h (Option.isSome_iff_ne_none.1 s.2.1)
  | some (some a) => Sum.inl a
  | some none => Sum.inr ⟨s.1.tail, isDelaySeq_tail_of_head_none s.2 h⟩

@[simp, grind =]
theorem delaySeqStep_now (a : α) : delaySeqStep (delaySeqNow a) = Sum.inl a := by
  dsimp [delaySeqStep, delaySeqNow]

@[simp, grind =]
theorem delaySeqStep_later (s : DelaySeq α) : delaySeqStep (delaySeqLater s) = Sum.inr s := by
  dsimp [delaySeqStep, delaySeqLater]; congr 1

@[simp, grind =]
theorem delaySeqStep_never :
    delaySeqStep (delaySeqNever : DelaySeq α) = Sum.inr delaySeqNever := by
  dsimp [delaySeqStep, delaySeqNever]
  have h0 : (Stream'.Seq.ofStream (Stream'.const (none : Option α))).get? 0 = some none := rfl
  split <;> rename_i heq
  · rw [h0] at heq; cases heq
  · rw [h0] at heq; cases heq
  · congr 1

theorem delaySeqNever_eq_later :
    (delaySeqNever : DelaySeq α) = delaySeqLater delaySeqNever := by
  ext n; cases n <;> rfl

theorem delaySeqNow_terminates (a : α) :
    ∃ h : (delaySeqNow a).1.Terminates, (delaySeqNow a).1.length h = 1 := by
  have h : (delaySeqNow a).1.Terminates := ⟨1, by simp [delaySeqNow, Stream'.Seq.TerminatedAt]⟩
  refine ⟨h, ?_⟩
  change (Stream'.Seq.cons (some a) Stream'.Seq.nil).length h = 1
  rw [Stream'.Seq.length_cons Stream'.Seq.terminates_nil, Stream'.Seq.length_nil]

theorem delaySeqNever_not_terminates : ¬ (delaySeqNever : DelaySeq α).1.Terminates := by
  rw [Stream'.Seq.not_terminates_iff]; intro n; rfl

private def delayCorecStep (x : Option (Computation α)) :
    Option (Option α × Option (Computation α)) :=
  match x with
  | none => none
  | some d =>
    match step d with
    | Sum.inl a => some (some a, none)
    | Sum.inr d' => some (none, some d')

private def toSeqFun (d : Computation α) : Stream'.Seq (Option α) :=
  Stream'.Seq.corec delayCorecStep (some d)

private theorem toSeqFun_now (a : α) :
    toSeqFun (now a) = Stream'.Seq.cons (some a) Stream'.Seq.nil := by
  apply Stream'.Seq.destruct_eq_cons
  dsimp [toSeqFun]; rw [Stream'.Seq.corec_eq]
  have hnone : Stream'.Seq.corec (@delayCorecStep α) none = Stream'.Seq.nil :=
    Stream'.Seq.corec_nil _ _ rfl
  simp only [delayCorecStep, step_now, Stream'.Seq.omap, hnone]; rfl

private theorem toSeqFun_later (d : Computation α) :
    toSeqFun (later d) = Stream'.Seq.cons none (toSeqFun d) := by
  apply Stream'.Seq.destruct_eq_cons
  dsimp [toSeqFun]; rw [Stream'.Seq.corec_eq]
  simp only [delayCorecStep, step_later, Stream'.Seq.omap]; rfl

private theorem isDelaySeq_toSeqFun (d : Computation α) : IsDelaySeq (toSeqFun d) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases h : step d with a | d'
    · rw [now_eq_of_step h, toSeqFun_now]; rfl
    · rw [later_eq_of_step h, toSeqFun_later]; rfl
  · intro n hn
    induction n generalizing d with
    | zero =>
      rcases h : step d with a | d'
      · rw [now_eq_of_step h, toSeqFun_now] at hn; simp at hn
      · rw [later_eq_of_step h, toSeqFun_later, Stream'.Seq.get?_cons_succ]
        rcases h' : step d' with a' | d''
        · rw [now_eq_of_step h', toSeqFun_now]; rfl
        · rw [later_eq_of_step h', toSeqFun_later]; rfl
    | succ n ih =>
      rcases h : step d with a | d'
      · rw [now_eq_of_step h, toSeqFun_now] at hn; simp at hn
      · rw [later_eq_of_step h, toSeqFun_later, Stream'.Seq.get?_cons_succ] at hn ⊢
        exact ih d' hn
  · intro n a hn
    induction n generalizing d with
    | zero =>
      rcases h : step d with b | d'
      · rw [now_eq_of_step h, toSeqFun_now]; simp
      · rw [later_eq_of_step h, toSeqFun_later] at hn; simp at hn
    | succ n ih =>
      rcases h : step d with b | d'
      · rw [now_eq_of_step h, toSeqFun_now] at hn; simp at hn
      · rw [later_eq_of_step h, toSeqFun_later, Stream'.Seq.get?_cons_succ] at hn ⊢
        exact ih d' hn

private def toDelaySeq (d : Computation α) : DelaySeq α :=
  ⟨toSeqFun d, isDelaySeq_toSeqFun d⟩

private def ofDelaySeq (s : DelaySeq α) : Computation α := corec delaySeqStep s

private theorem delaySeqStep_toDelaySeq_now (a : α) :
    delaySeqStep (toDelaySeq (now a)) = Sum.inl a := by
  simp only [delaySeqStep, toDelaySeq]
  have h0 : (toSeqFun (now a)).get? 0 = some (some a) := by rw [toSeqFun_now]; rfl
  split <;> rename_i heq
  · rw [h0] at heq; cases heq
  · rw [h0] at heq; cases Option.some_injective _ (Option.some_injective _ heq); rfl
  · rw [h0] at heq; cases heq

private theorem delaySeqStep_toDelaySeq_later (d : Computation α) :
    delaySeqStep (toDelaySeq (later d)) = Sum.inr (toDelaySeq d) := by
  have hseq : toDelaySeq (later d) = delaySeqLater (toDelaySeq d) := by
    ext n; cases n <;> simp [toDelaySeq, toSeqFun_later, delaySeqLater]
  rw [hseq, delaySeqStep_later]

private theorem ofDelaySeq_toDelaySeq (d : Computation α) :
    ofDelaySeq (toDelaySeq d) = d := by
  apply Computation.eq_of_bisim
    (fun c₁ c₂ => ∃ d'' : Computation α, c₁ = ofDelaySeq (toDelaySeq d'') ∧ c₂ = d'')
    _ ⟨d, rfl, rfl⟩
  rintro _ d' ⟨d'', rfl, rfl⟩
  rcases h : step d' with a | d''
  · have hd' := now_eq_of_step h; subst hd'
    have hstep1 : step (ofDelaySeq (toDelaySeq (now a))) = Sum.inl a := by
      simp [ofDelaySeq, delaySeqStep_toDelaySeq_now]
    rw [now_eq_of_step hstep1]; simp
  · have hd' := later_eq_of_step h; subst hd'
    have hstep1 : step (ofDelaySeq (toDelaySeq (later d''))) =
        Sum.inr (ofDelaySeq (toDelaySeq d'')) := by
      simp [ofDelaySeq, delaySeqStep_toDelaySeq_later]
    rw [later_eq_of_step hstep1]
    simp only [Computation.destruct_think, Computation.BisimO]
    exact ⟨d'', rfl, rfl⟩

private theorem toDelaySeq_ofDelaySeq (s : DelaySeq α) :
    toDelaySeq (ofDelaySeq s) = s := by
  apply Subtype.ext
  apply Stream'.Seq.eq_of_bisim_strong
    (fun s₁ s₂ => ∃ s' : DelaySeq α, s₁ = toSeqFun (ofDelaySeq s') ∧ s₂ = s'.1) ⟨s, rfl, rfl⟩
  rintro _ _ ⟨s', rfl, rfl⟩
  rcases h0 : s'.1.get? 0 with _ | o
  · exact False.elim (Option.isSome_iff_ne_none.1 s'.2.1 h0)
  · cases o with
    | none =>
      right
      let s'' : DelaySeq α := ⟨s'.1.tail, isDelaySeq_tail_of_head_none s'.2 h0⟩
      have hstep : delaySeqStep s' = Sum.inr s'' := by
        simp only [delaySeqStep]
        split <;> rename_i heq
        · rw [h0] at heq; cases heq
        · rw [h0] at heq; cases heq
        · rfl
      have hleft : toSeqFun (ofDelaySeq s') =
          Stream'.Seq.cons none (toSeqFun (ofDelaySeq s'')) := by
        rw [show ofDelaySeq s' = later (ofDelaySeq s'') from corec_inr hstep, toSeqFun_later]
      exact ⟨none, toSeqFun (ofDelaySeq s''), s''.1, hleft,
        Stream'.Seq.head_eq_some h0, ⟨s'', rfl, rfl⟩⟩
    | some a =>
      left
      have hstep : delaySeqStep s' = Sum.inl a := by
        simp only [delaySeqStep]
        split <;> rename_i heq
        · rw [h0] at heq; cases heq
        · rw [h0] at heq; cases heq; rfl
        · rw [h0] at heq; cases heq
      have hleft : toSeqFun (ofDelaySeq s') = Stream'.Seq.cons (some a) Stream'.Seq.nil := by
        rw [show ofDelaySeq s' = now a from corec_inl hstep, toSeqFun_now]
      have htail : s'.1.tail = Stream'.Seq.nil := by
        rw [← Stream'.Seq.get?_zero_eq_none, Stream'.Seq.get?_tail]; exact s'.2.2.2 0 a h0
      rw [hleft, Stream'.Seq.head_eq_some h0, htail]

/-- Equivalence between `Computation α` and `Option`-stepped `Stream'.Seq` values
`DelaySeq α`. -/
def delayComputationEquivSeq : Computation α ≃ DelaySeq α where
  toFun := toDelaySeq
  invFun := ofDelaySeq
  left_inv := ofDelaySeq_toDelaySeq
  right_inv := toDelaySeq_ofDelaySeq

@[simp, grind =]
theorem delayComputationEquivSeq_now (a : α) :
    delayComputationEquivSeq (now a) = delaySeqNow a :=
  Subtype.ext (toSeqFun_now a)

@[simp, grind =]
theorem delayComputationEquivSeq_later (d : Computation α) :
    delayComputationEquivSeq (later d) = delaySeqLater (delayComputationEquivSeq d) :=
  Subtype.ext (toSeqFun_later d)

@[simp, grind =]
theorem delayComputationEquivSeq_never :
    delayComputationEquivSeq (never : Computation α) = delaySeqNever := by
  apply Subtype.ext
  apply Stream'.Seq.eq_of_bisim
    (fun s₁ s₂ => s₁ = toSeqFun (never : Computation α) ∧ s₂ = (delaySeqNever : DelaySeq α).1)
    _ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  have h1 : toSeqFun (never : Computation α) =
      Stream'.Seq.cons none (toSeqFun (never : Computation α)) := by
    conv_lhs => rw [never_eq_later_never, toSeqFun_later]
  have h2 : (delaySeqNever : DelaySeq α).1 =
      Stream'.Seq.cons none (delaySeqNever : DelaySeq α).1 :=
    congrArg Subtype.val (delaySeqNever_eq_later (α := α))
  rw [h1, h2]
  simp only [Stream'.Seq.BisimO, Stream'.Seq.destruct_cons, true_and]
  exact ⟨h1, h2⟩

@[simp, grind =]
theorem delaySeqStep_delayComputationEquivSeq (d : Computation α) :
    delaySeqStep (delayComputationEquivSeq d) =
      Sum.map id delayComputationEquivSeq (step d) := by
  rcases h : step d with a | d'
  · rw [now_eq_of_step h]; simp
  · rw [later_eq_of_step h]; simp

@[simp, grind =]
theorem step_delayComputationEquivSeq_symm (s : DelaySeq α) :
    step (delayComputationEquivSeq.symm s) =
      Sum.map id delayComputationEquivSeq.symm (delaySeqStep s) := by
  have hs := delaySeqStep_delayComputationEquivSeq (delayComputationEquivSeq.symm s)
  rw [Equiv.apply_symm_apply] at hs
  have hs' := congrArg (Equiv.sumCongr (Equiv.refl α) delayComputationEquivSeq.symm) hs
  cases hstep : step (delayComputationEquivSeq.symm s) with
  | inl a => rw [hstep] at hs'; simpa using hs'.symm
  | inr d => rw [hstep] at hs'; simpa using hs'.symm

@[simp, grind =]
theorem delayComputationEquivSeq_symm_now (a : α) :
    delayComputationEquivSeq.symm (delaySeqNow a) = now a := by
  rw [Equiv.symm_apply_eq, delayComputationEquivSeq_now]

@[simp, grind =]
theorem delayComputationEquivSeq_symm_later (s : DelaySeq α) :
    delayComputationEquivSeq.symm (delaySeqLater s) =
      later (delayComputationEquivSeq.symm s) := by
  rw [Equiv.symm_apply_eq, delayComputationEquivSeq_later, Equiv.apply_symm_apply]

@[simp, grind =]
theorem delayComputationEquivSeq_symm_never :
    delayComputationEquivSeq.symm (delaySeqNever : DelaySeq α) = never := by
  rw [Equiv.symm_apply_eq, delayComputationEquivSeq_never]

/-! ## Strong bisimilarity and monad laws -/

/-- A relation `R` on `Computation α` is a strong bisimulation when it is a
`Computation.IsBisimulation`. -/
abbrev IsStrongDelayBisim (R : Computation α → Computation α → Prop) : Prop :=
  Computation.IsBisimulation R

theorem isStrongDelayBisim_def (R : Computation α → Computation α → Prop) :
    IsStrongDelayBisim R ↔ Computation.IsBisimulation R := Iff.rfl

/-- Strong bisimilarity on `Computation α`. -/
def StrongDelayBisim (d₁ d₂ : Computation α) : Prop :=
  ∃ R, Computation.IsBisimulation R ∧ R d₁ d₂

theorem strongDelayBisim_def (d₁ d₂ : Computation α) :
    StrongDelayBisim d₁ d₂ ↔ ∃ R, Computation.IsBisimulation R ∧ R d₁ d₂ := Iff.rfl

theorem isStrongDelayBisim_eq :
    IsStrongDelayBisim (fun d₁ d₂ : Computation α => d₁ = d₂) := by
  rintro d₁ d₂ rfl; cases Computation.destruct d₁ <;> simp

theorem strongDelayBisim_refl (d : Computation α) : StrongDelayBisim d d := by
  use fun d₁ d₂ => d₁ = d₂
  exact ⟨isStrongDelayBisim_eq, rfl⟩

theorem strongDelayBisim_of_eq {d₁ d₂ : Computation α} (h : d₁ = d₂) :
    StrongDelayBisim d₁ d₂ := h ▸ strongDelayBisim_refl d₁

/-- Coinduction principle: strong bisimilarity on `Computation α` coincides with equality. -/
@[simp, grind =]
theorem strongDelayBisim_iff_eq {d₁ d₂ : Computation α} :
    StrongDelayBisim d₁ d₂ ↔ d₁ = d₂ :=
  ⟨fun ⟨R, hR, hd⟩ => Computation.eq_of_bisim R hR hd, strongDelayBisim_of_eq⟩

theorem isStrongDelayBisim_strongDelayBisim : IsStrongDelayBisim (@StrongDelayBisim α) := by
  intro d₁ d₂ h; rw [strongDelayBisim_iff_eq] at h; subst h
  cases Computation.destruct d₁ <;> simp

theorem bind_now_strongDelayBisim (a : α) (f : α → Computation β) :
    StrongDelayBisim (bind (now a) f) (f a) := strongDelayBisim_of_eq (bind_now a f)

theorem bind_later_strongDelayBisim (d : Computation α) (f : α → Computation β) :
    StrongDelayBisim (bind (later d) f) (later (bind d f)) :=
  strongDelayBisim_of_eq (bind_later d f)

theorem bind_pure_strongDelayBisim (d : Computation α) :
    StrongDelayBisim (bind d now) d := strongDelayBisim_of_eq (bind_pure_eq d)

theorem bind_assoc_strongDelayBisim (d : Computation α) (f : α → Computation β)
    (g : β → Computation γ) :
    StrongDelayBisim (bind (bind d f) g) (bind d fun a => bind (f a) g) :=
  strongDelayBisim_of_eq (bind_assoc_eq d f g)

/-! ## Termination-sensitive weak bisimilarity -/

/-- `ConvergesTo d a` holds when `d` terminates with value `a` after finitely many `later`
steps. -/
def ConvergesTo (d : Computation α) (a : α) : Prop := ∃ n : ℕ, d = laterN n (now a)

theorem convergesTo_def (d : Computation α) (a : α) :
    ConvergesTo d a ↔ ∃ n : ℕ, d = laterN n (now a) := Iff.rfl

theorem convergesTo_iff_mem {d : Computation α} {a : α} :
    ConvergesTo d a ↔ a ∈ d := by
  constructor
  · rintro ⟨n, rfl⟩; exact (Computation.thinkN_mem n).2 (Computation.ret_mem a)
  · intro ha
    refine ⟨@Computation.length _ d (Computation.terminates_of_mem ha), ?_⟩
    exact Computation.eq_thinkN
      (@Computation.results_of_terminates' _ d (Computation.terminates_of_mem ha) a ha)

theorem convergesTo_iff_reflTransGen {d : Computation α} {a : α} :
    ConvergesTo d a ↔
      Relation.ReflTransGen (fun x y : Computation α => x = later y) d (now a) := by
  constructor
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih => exact Relation.ReflTransGen.head rfl ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hx _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, by rw [hx, hn]; rfl⟩

@[simp, grind =]
theorem convergesTo_now (a b : α) : ConvergesTo (now a) b ↔ a = b := by
  rw [convergesTo_iff_mem, now_def, Computation.mem_pure_iff, eq_comm]

@[simp, grind =]
theorem convergesTo_later (d : Computation α) (a : α) :
    ConvergesTo (later d) a ↔ ConvergesTo d a := by
  simp only [convergesTo_iff_mem, later_def]
  exact ⟨Computation.of_think_mem, Computation.think_mem⟩

@[simp, grind =]
theorem convergesTo_laterN (n : ℕ) (d : Computation α) (a : α) :
    ConvergesTo (laterN n d) a ↔ ConvergesTo d a := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
theorem not_convergesTo_never (a : α) : ¬ ConvergesTo (never : Computation α) a := by
  rw [convergesTo_iff_mem, never_def]; exact Computation.notMem_empty a

theorem convergesTo_unique {d : Computation α} {a b : α}
    (ha : ConvergesTo d a) (hb : ConvergesTo d b) : a = b := by
  rw [convergesTo_iff_mem] at ha hb; exact Computation.mem_unique ha hb

theorem convergesTo_of_step_inl {d : Computation α} {a : α} (h : step d = Sum.inl a) :
    ConvergesTo d a := by rw [now_eq_of_step h, convergesTo_now]

theorem convergesTo_bind_iff {d : Computation α} {f : α → Computation β} {b : β} :
    ConvergesTo (bind d f) b ↔ ∃ a, ConvergesTo d a ∧ ConvergesTo (f a) b := by
  simp only [convergesTo_iff_mem, bind_def]
  exact ⟨fun hb => Computation.exists_of_mem_bind hb,
    fun ⟨_, ha, hfa⟩ => Computation.mem_bind ha hfa⟩

theorem convergesTo_map_iff {f : α → β} {d : Computation α} {b : β} :
    ConvergesTo (map f d) b ↔ ∃ a, ConvergesTo d a ∧ f a = b := by
  simp only [convergesTo_iff_mem, map_def]
  exact ⟨Computation.exists_of_mem_map, fun ⟨_, ha, hab⟩ => hab ▸ Computation.mem_map f ha⟩

/-- A relation `R` on `Computation α` is a termination-sensitive weak bisimulation when an
immediate `now a` on either side implies convergence `ConvergesTo` to `a` on the other side, and
paired `later` steps preserve `R`. -/
def IsWeakDelayBisim (R : Computation α → Computation α → Prop) : Prop :=
  ∀ ⦃d₁ d₂⦄, R d₁ d₂ →
    (∀ a, step d₁ = Sum.inl a → ConvergesTo d₂ a) ∧
    (∀ a, step d₂ = Sum.inl a → ConvergesTo d₁ a) ∧
    (∀ d₁' d₂', step d₁ = Sum.inr d₁' → step d₂ = Sum.inr d₂' → R d₁' d₂')

theorem isWeakDelayBisim_def (R : Computation α → Computation α → Prop) :
    IsWeakDelayBisim R ↔
      ∀ ⦃d₁ d₂⦄, R d₁ d₂ →
        (∀ a, step d₁ = Sum.inl a → ConvergesTo d₂ a) ∧
        (∀ a, step d₂ = Sum.inl a → ConvergesTo d₁ a) ∧
        (∀ d₁' d₂', step d₁ = Sum.inr d₁' → step d₂ = Sum.inr d₂' → R d₁' d₂') := Iff.rfl

/-- Capretta's operational termination-sensitive weak bisimilarity on `Computation α`. -/
def WeakDelayBisim (d₁ d₂ : Computation α) : Prop :=
  ∃ R, IsWeakDelayBisim R ∧ R d₁ d₂

theorem weakDelayBisim_def (d₁ d₂ : Computation α) :
    WeakDelayBisim d₁ d₂ ↔ ∃ R, IsWeakDelayBisim R ∧ R d₁ d₂ := Iff.rfl

theorem isWeakDelayBisim_weakDelayBisim : IsWeakDelayBisim (@WeakDelayBisim α) := by
  rintro d₁ d₂ ⟨R, hR, hd⟩
  exact ⟨(hR hd).1, (hR hd).2.1, fun d₁' d₂' h₁ h₂ => ⟨R, hR, (hR hd).2.2 d₁' d₂' h₁ h₂⟩⟩

private theorem convergesTo_of_isWeakDelayBisim {R : Computation α → Computation α → Prop}
    (hR : IsWeakDelayBisim R) {d₁ d₂ : Computation α} (hd : R d₁ d₂)
    {a : α} {n : ℕ} (hn : d₁ = laterN n (now a)) : ConvergesTo d₂ a := by
  induction n generalizing d₁ d₂ with
  | zero => rw [laterN_zero] at hn; subst hn; exact (hR hd).1 a (step_now a)
  | succ n ih =>
    rw [laterN_succ] at hn
    have hstep1 : step d₁ = Sum.inr (laterN n (now a)) := by rw [hn, step_later]
    rcases hstep2 : step d₂ with b | d₂'
    · have hab := convergesTo_unique ⟨n + 1, hn⟩ ((hR hd).2.1 b hstep2)
      subst hab; exact convergesTo_of_step_inl hstep2
    · rw [later_eq_of_step hstep2, convergesTo_later]
      exact ih ((hR hd).2.2 _ _ hstep1 hstep2) rfl

private theorem isWeakDelayBisim_swap {R : Computation α → Computation α → Prop}
    (hR : IsWeakDelayBisim R) : IsWeakDelayBisim (fun x y => R y x) := fun _ _ hd =>
  ⟨(hR hd).2.1, (hR hd).1, fun _ _ h₁ h₂ => (hR hd).2.2 _ _ h₂ h₁⟩

/-- Operational weak bisimilarity characterizes exact agreement on convergent outcomes. -/
theorem weakDelayBisim_iff_convergesTo {d₁ d₂ : Computation α} :
    WeakDelayBisim d₁ d₂ ↔ ∀ a, ConvergesTo d₁ a ↔ ConvergesTo d₂ a := by
  constructor
  · rintro ⟨R, hR, hd⟩ a
    exact ⟨fun ⟨_, hn⟩ => convergesTo_of_isWeakDelayBisim hR hd hn,
      fun ⟨_, hn⟩ => convergesTo_of_isWeakDelayBisim (isWeakDelayBisim_swap hR) hd hn⟩
  · intro h
    refine ⟨fun x y => ∀ a, ConvergesTo x a ↔ ConvergesTo y a, ?_, h⟩
    intro x y hxy
    refine ⟨fun a hx => (hxy a).1 (convergesTo_of_step_inl hx),
      fun a hy => (hxy a).2 (convergesTo_of_step_inl hy), fun x' y' hx hy a => ?_⟩
    rw [later_eq_of_step hx, later_eq_of_step hy] at hxy
    simp only [convergesTo_later] at hxy
    exact hxy a

/-- Operational coinductive weak bisimilarity `WeakDelayBisim` coincides with Mathlib's
extensional `Computation.Equiv` (`~`). -/
theorem weakDelayBisim_iff_equiv {d₁ d₂ : Computation α} :
    WeakDelayBisim d₁ d₂ ↔ d₁ ~ d₂ := by
  rw [weakDelayBisim_iff_convergesTo]
  exact forall_congr' fun _ => iff_congr convergesTo_iff_mem convergesTo_iff_mem

@[simp, grind =]
theorem weakDelayBisim_later_left (d₁ d₂ : Computation α) :
    WeakDelayBisim (later d₁) d₂ ↔ WeakDelayBisim d₁ d₂ := by
  simp only [weakDelayBisim_iff_equiv]
  exact ⟨fun h => (Computation.think_equiv d₁).symm.trans h,
    fun h => (Computation.think_equiv d₁).trans h⟩

@[simp, grind =]
theorem weakDelayBisim_later_right (d₁ d₂ : Computation α) :
    WeakDelayBisim d₁ (later d₂) ↔ WeakDelayBisim d₁ d₂ := by
  simp only [weakDelayBisim_iff_equiv]
  exact ⟨fun h => h.trans (Computation.think_equiv d₂),
    fun h => h.trans (Computation.think_equiv d₂).symm⟩

@[simp, grind =]
theorem weakDelayBisim_laterN_left (n : ℕ) (d₁ d₂ : Computation α) :
    WeakDelayBisim (laterN n d₁) d₂ ↔ WeakDelayBisim d₁ d₂ := by
  simp only [weakDelayBisim_iff_equiv]
  exact ⟨fun h => (Computation.thinkN_equiv d₁ n).symm.trans h,
    fun h => (Computation.thinkN_equiv d₁ n).trans h⟩

@[simp, grind =]
theorem weakDelayBisim_laterN_right (n : ℕ) (d₁ d₂ : Computation α) :
    WeakDelayBisim d₁ (laterN n d₂) ↔ WeakDelayBisim d₁ d₂ := by
  simp only [weakDelayBisim_iff_equiv]
  exact ⟨fun h => h.trans (Computation.thinkN_equiv d₂ n),
    fun h => h.trans (Computation.thinkN_equiv d₂ n).symm⟩

theorem weakDelayBisim_equivalence : Equivalence (@WeakDelayBisim α) :=
  ⟨fun d => weakDelayBisim_iff_equiv.2 (Computation.Equiv.equivalence.1 d),
    fun h => weakDelayBisim_iff_equiv.2
      (Computation.Equiv.equivalence.2 (weakDelayBisim_iff_equiv.1 h)),
    fun h₁₂ h₂₃ => weakDelayBisim_iff_equiv.2
      (Computation.Equiv.equivalence.3
        (weakDelayBisim_iff_equiv.1 h₁₂) (weakDelayBisim_iff_equiv.1 h₂₃))⟩

theorem weakDelayBisim_refl (d : Computation α) : WeakDelayBisim d d :=
  weakDelayBisim_equivalence.refl d

theorem weakDelayBisim_symm {d₁ d₂ : Computation α} (h : WeakDelayBisim d₁ d₂) :
    WeakDelayBisim d₂ d₁ := weakDelayBisim_equivalence.symm h

theorem weakDelayBisim_trans {d₁ d₂ d₃ : Computation α}
    (h₁₂ : WeakDelayBisim d₁ d₂) (h₂₃ : WeakDelayBisim d₂ d₃) : WeakDelayBisim d₁ d₃ :=
  weakDelayBisim_equivalence.trans h₁₂ h₂₃

theorem weakDelayBisim_of_strongDelayBisim {d₁ d₂ : Computation α}
    (h : StrongDelayBisim d₁ d₂) : WeakDelayBisim d₁ d₂ := by
  rw [strongDelayBisim_iff_eq] at h; subst h; exact weakDelayBisim_refl d₁

theorem weakDelayBisim_bind_congr {d₁ d₂ : Computation α}
    {f₁ f₂ : α → Computation β}
    (hd : WeakDelayBisim d₁ d₂) (hf : ∀ a, WeakDelayBisim (f₁ a) (f₂ a)) :
    WeakDelayBisim (bind d₁ f₁) (bind d₂ f₂) :=
  weakDelayBisim_iff_equiv.2
    (Computation.bind_congr (weakDelayBisim_iff_equiv.1 hd)
      fun a => weakDelayBisim_iff_equiv.1 (hf a))

theorem weakDelayBisim_map_congr {d₁ d₂ : Computation α} (f : α → β)
    (hd : WeakDelayBisim d₁ d₂) : WeakDelayBisim (map f d₁) (map f d₂) :=
  weakDelayBisim_iff_equiv.2 (Computation.map_congr (weakDelayBisim_iff_equiv.1 hd))

theorem weakDelayBisim_isEquivalence_bindCongr {α β : Type u} :
    Equivalence (@WeakDelayBisim α) ∧
      ∀ {d₁ d₂ : Computation α} {f₁ f₂ : α → Computation β},
        WeakDelayBisim d₁ d₂ →
        (∀ a, WeakDelayBisim (f₁ a) (f₂ a)) →
        WeakDelayBisim (d₁ >>= f₁) (d₂ >>= f₂) :=
  ⟨weakDelayBisim_equivalence, fun hd hf => weakDelayBisim_bind_congr hd hf⟩

/-! ## Elgot–Goncharov guarded iteration -/

/-- A coalgebraic Kleisli arrow `f : β → Computation (α ⊕ β)` is guarded when it never
immediately returns a recursive continuation `now (Sum.inr b')` without taking at least one
`later` step. -/
def IsGuardedStep {α : Type u} {β : Type v} (f : β → Computation (α ⊕ β)) : Prop :=
  ∀ b b', f b ≠ now (Sum.inr b')

theorem isGuardedStep_def {f : β → Computation (α ⊕ β)} :
    IsGuardedStep f ↔ ∀ b b', f b ≠ now (Sum.inr b') := Iff.rfl

private def guardedCorecStep {α : Type u} {β : Type v}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f) :
    { d : Computation (α ⊕ β) // ∀ b', d ≠ now (Sum.inr b') } →
      α ⊕ { d : Computation (α ⊕ β) // ∀ b', d ≠ now (Sum.inr b') }
  | ⟨d, hd⟩ =>
    match h : step d with
    | Sum.inl (Sum.inl a) => Sum.inl a
    | Sum.inl (Sum.inr b') => absurd (now_eq_of_step h) (hd b')
    | Sum.inr d' =>
      match h' : step d' with
      | Sum.inl (Sum.inr b') => Sum.inr ⟨f b', hf b'⟩
      | Sum.inl (Sum.inl _) =>
        Sum.inr ⟨d', fun b'' hb'' => by rw [hb'', step_now] at h'; cases h'⟩
      | Sum.inr _ =>
        Sum.inr ⟨d', fun b'' hb'' => by rw [hb'', step_now] at h'; cases h'⟩

private def guardedFeedbackAux {α : Type u} {β : Type v}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f) :
    { d : Computation (α ⊕ β) // ∀ b', d ≠ now (Sum.inr b') } → Computation α :=
  corec (guardedCorecStep f hf)

/-- Canonical Elgot–Goncharov guarded iteration operator `guardedFeedback`, built via `corec`
on `{ d : Computation (α ⊕ β) // ∀ b', d ≠ now (Sum.inr b') }`. -/
def guardedFeedback {α : Type u} {β : Type v}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f) (b : β) : Computation α :=
  guardedFeedbackAux f hf ⟨f b, hf b⟩

private theorem step_guardedFeedbackAux_inl {α : Type u} {β : Type v}
    {f : β → Computation (α ⊕ β)} {hf : IsGuardedStep f}
    {d : Computation (α ⊕ β)} {hd : ∀ b', d ≠ now (Sum.inr b')} {a : α}
    (h : step d = Sum.inl (Sum.inl a)) :
    step (guardedFeedbackAux f hf ⟨d, hd⟩) = Sum.inl a := by
  rw [guardedFeedbackAux, step_corec]; dsimp [guardedCorecStep]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

private theorem step_guardedFeedbackAux_inr_inr {α : Type u} {β : Type v}
    {f : β → Computation (α ⊕ β)} {hf : IsGuardedStep f}
    {d d' : Computation (α ⊕ β)} {hd : ∀ b', d ≠ now (Sum.inr b')} {b' : β}
    (h : step d = Sum.inr d') (h' : step d' = Sum.inl (Sum.inr b')) :
    step (guardedFeedbackAux f hf ⟨d, hd⟩) =
      Sum.inr (guardedFeedbackAux f hf ⟨f b', hf b'⟩) := by
  rw [guardedFeedbackAux, step_corec]; dsimp [guardedCorecStep]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  split <;> rename_i heq' <;> rw [h'] at heq' <;> cases heq'; rfl

private theorem step_guardedFeedbackAux_inr_other {α : Type u} {β : Type v}
    {f : β → Computation (α ⊕ β)} {hf : IsGuardedStep f}
    {d d' : Computation (α ⊕ β)} {hd : ∀ b', d ≠ now (Sum.inr b')}
    (h : step d = Sum.inr d') (hd' : ∀ b'', d' ≠ now (Sum.inr b'')) :
    step (guardedFeedbackAux f hf ⟨d, hd⟩) = Sum.inr (guardedFeedbackAux f hf ⟨d', hd'⟩) := by
  rw [guardedFeedbackAux, step_corec]; dsimp [guardedCorecStep]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  split <;> rename_i heq'
  · exact False.elim (hd' _ (now_eq_of_step heq'))
  · rfl
  · rfl

private theorem guardedFeedbackAux_eq_bind {α : Type u} {β : Type v}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f)
    (s : { d : Computation (α ⊕ β) // ∀ b', d ≠ now (Sum.inr b') }) :
    guardedFeedbackAux f hf s = bind s.1 (Sum.elim now (guardedFeedback f hf)) := by
  rw [← strongDelayBisim_iff_eq]
  refine ⟨fun x y => x = y ∨
      ∃ s' : { d : Computation (α ⊕ β) // ∀ b', d ≠ now (Sum.inr b') },
        x = guardedFeedbackAux f hf s' ∧ y = bind s'.1 (Sum.elim now (guardedFeedback f hf)),
    ?_, Or.inr ⟨s, rfl, rfl⟩⟩
  rintro x y (rfl | ⟨⟨d, hd⟩, rfl, rfl⟩)
  · cases Computation.destruct x <;> simp
  rcases h : step d with ab | d'
  · cases ab with
    | inl a =>
      have hs1 := step_guardedFeedbackAux_inl (f := f) (hf := hf) (hd := hd) h
      have hs2 : step (bind d (Sum.elim now (guardedFeedback f hf))) = Sum.inl a := by
        rw [now_eq_of_step h, bind_now, Sum.elim_inl, step_now]
      change Computation.BisimO _ (step _) (step _)
      rw [hs1, hs2]; rfl
    | inr b' => exact False.elim (hd b' (now_eq_of_step h))
  · have hs2 : step (bind d (Sum.elim now (guardedFeedback f hf))) =
        Sum.inr (bind d' (Sum.elim now (guardedFeedback f hf))) := by
      rw [later_eq_of_step h, bind_later, step_later]
    rcases h' : step d' with ab' | d''
    · cases ab' with
      | inl a =>
        have hd' : ∀ b'', d' ≠ now (Sum.inr b'') := fun b'' hb'' => by
          rw [hb'', step_now] at h'; cases h'
        change Computation.BisimO _ (step _) (step _)
        rw [step_guardedFeedbackAux_inr_other h hd', hs2]
        exact Or.inr ⟨_, rfl, rfl⟩
      | inr b' =>
        change Computation.BisimO _ (step _) (step _)
        rw [step_guardedFeedbackAux_inr_inr h h', hs2, now_eq_of_step h', bind_now, Sum.elim_inr]
        exact Or.inl rfl
    · have hd' : ∀ b'', d' ≠ now (Sum.inr b'') := fun b'' hb'' => by
        rw [hb'', step_now] at h'; cases h'
      change Computation.BisimO _ (step _) (step _)
      rw [step_guardedFeedbackAux_inr_other h hd', hs2]
      exact Or.inr ⟨_, rfl, rfl⟩

theorem guardedFeedback_unfold_bind {α : Type u} {β : Type v}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f) (b : β) :
    guardedFeedback f hf b = bind (f b) (Sum.elim now (guardedFeedback f hf)) :=
  guardedFeedbackAux_eq_bind f hf ⟨f b, hf b⟩

/-- Fixed-point unfolding equation for guarded iteration. -/
theorem guardedFeedback_unfold {α β : Type u}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f) (b : β) :
    guardedFeedback f hf b = (f b) >>= Sum.elim now (guardedFeedback f hf) :=
  guardedFeedback_unfold_bind f hf b

theorem guardedFeedback_unfold_strongDelayBisim {α β : Type u}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f) (b : β) :
    StrongDelayBisim (guardedFeedback f hf b) ((f b) >>= Sum.elim now (guardedFeedback f hf)) :=
  strongDelayBisim_of_eq (guardedFeedback_unfold f hf b)

theorem guardedFeedback_unfold_weakDelayBisim {α β : Type u}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f) (b : β) :
    WeakDelayBisim (guardedFeedback f hf b) ((f b) >>= Sum.elim now (guardedFeedback f hf)) :=
  weakDelayBisim_of_strongDelayBisim (guardedFeedback_unfold_strongDelayBisim f hf b)

theorem guardedFeedback_uniqueUpToStrongBisim_bind {α : Type u} {β : Type v}
    {f : β → Computation (α ⊕ β)} (hf : IsGuardedStep f)
    {h : β → Computation α}
    (hh : ∀ b, StrongDelayBisim (h b) (bind (f b) (Sum.elim now h))) :
    ∀ b, StrongDelayBisim (h b) (guardedFeedback f hf b) := by
  have hh_eq : ∀ b, h b = bind (f b) (Sum.elim now h) := fun b =>
    (strongDelayBisim_iff_eq).1 (hh b)
  intro b
  refine ⟨fun x y => ∃ s' : { d : Computation (α ⊕ β) // ∀ b', d ≠ now (Sum.inr b') },
      x = bind s'.1 (Sum.elim now h) ∧ y = guardedFeedbackAux f hf s',
    ?_, ⟨⟨f b, hf b⟩, hh_eq b, rfl⟩⟩
  rintro _ _ ⟨⟨d, hd⟩, rfl, rfl⟩
  rcases hstep : step d with ab | d'
  · cases ab with
    | inl a =>
      have hs1 : step (bind d (Sum.elim now h)) = Sum.inl a := by
        rw [now_eq_of_step hstep, bind_now, Sum.elim_inl, step_now]
      change Computation.BisimO _ (step _) (step _)
      rw [hs1, step_guardedFeedbackAux_inl hstep]; rfl
    | inr b' => exact False.elim (hd b' (now_eq_of_step hstep))
  · have hs1 : step (bind d (Sum.elim now h)) = Sum.inr (bind d' (Sum.elim now h)) := by
      rw [later_eq_of_step hstep, bind_later, step_later]
    rcases hstep' : step d' with ab' | d''
    · cases ab' with
      | inl a =>
        have hd' : ∀ b'', d' ≠ now (Sum.inr b'') := fun b'' hb'' => by
          rw [hb'', step_now] at hstep'; cases hstep'
        change Computation.BisimO _ (step _) (step _)
        rw [hs1, step_guardedFeedbackAux_inr_other hstep hd']
        exact ⟨_, rfl, rfl⟩
      | inr b' =>
        change Computation.BisimO _ (step _) (step _)
        rw [hs1, step_guardedFeedbackAux_inr_inr hstep hstep', now_eq_of_step hstep',
          bind_now, Sum.elim_inr]
        exact ⟨⟨f b', hf b'⟩, hh_eq b', rfl⟩
    · have hd' : ∀ b'', d' ≠ now (Sum.inr b'') := fun b'' hb'' => by
        rw [hb'', step_now] at hstep'; cases hstep'
      change Computation.BisimO _ (step _) (step _)
      rw [hs1, step_guardedFeedbackAux_inr_other hstep hd']
      exact ⟨_, rfl, rfl⟩

/-- Elgot–Goncharov uniqueness: any solution to the guarded unfolding equation up to
`StrongDelayBisim` agrees with `guardedFeedback` up to `StrongDelayBisim`. -/
theorem guardedFeedback_uniqueUpToStrongBisim {α β : Type u}
    {f : β → Computation (α ⊕ β)} (hf : IsGuardedStep f)
    {h : β → Computation α}
    (hh : ∀ b, StrongDelayBisim (h b) ((f b) >>= Sum.elim now h)) :
    ∀ b, StrongDelayBisim (h b) (guardedFeedback f hf b) :=
  guardedFeedback_uniqueUpToStrongBisim_bind hf hh

theorem isGuardedStep_map_left {α : Type u} {β : Type v} {γ : Type w}
    {f : β → Computation (α ⊕ β)} (hf : IsGuardedStep f) (g : α → γ) :
    IsGuardedStep (fun b => map (Sum.map g id) (f b)) := by
  intro b b' h; dsimp only at h
  rcases hf_step : step (f b) with ab | d'
  · cases ab with
    | inl a => rw [now_eq_of_step hf_step, map_now] at h; simp at h
    | inr b'' => exact hf b b'' (now_eq_of_step hf_step)
  · rw [later_eq_of_step hf_step, map_later] at h; exact later_ne_now h

/-- Left functorial naturality for guarded iteration. -/
theorem guardedFeedback_map {α : Type u} {β : Type v} {γ : Type w}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f) (g : α → γ) (b : β) :
    map g (guardedFeedback f hf b) =
      guardedFeedback (fun x => map (Sum.map g id) (f x))
        (isGuardedStep_map_left hf g) b := by
  let h : β → Computation γ := fun x => map g (guardedFeedback f hf x)
  have hh : ∀ x, StrongDelayBisim (h x)
      (bind (map (Sum.map g id) (f x)) (Sum.elim now h)) := by
    intro x; apply strongDelayBisim_of_eq
    change map g (guardedFeedback f hf x) =
      bind (map (Sum.map g id) (f x)) (Sum.elim now h)
    conv_lhs => rw [guardedFeedback_unfold_bind f hf x, map_bind_right]
    rw [bind_map_left]
    congr 1; funext s; cases s <;> simp [h]
  exact (strongDelayBisim_iff_eq).1
    (guardedFeedback_uniqueUpToStrongBisim_bind (isGuardedStep_map_left hf g) hh b)

theorem guardedFeedback_map_strongDelayBisim {α : Type u} {β : Type v} {γ : Type w}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f) (g : α → γ) (b : β) :
    StrongDelayBisim (map g (guardedFeedback f hf b))
      (guardedFeedback (fun x => map (Sum.map g id) (f x))
        (isGuardedStep_map_left hf g) b) :=
  strongDelayBisim_of_eq (guardedFeedback_map f hf g b)

theorem guardedFeedback_map_weakDelayBisim {α : Type u} {β : Type v} {γ : Type w}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f) (g : α → γ) (b : β) :
    WeakDelayBisim (map g (guardedFeedback f hf b))
      (guardedFeedback (fun x => map (Sum.map g id) (f x))
        (isGuardedStep_map_left hf g) b) :=
  weakDelayBisim_of_strongDelayBisim (guardedFeedback_map_strongDelayBisim f hf g b)

theorem isGuardedStep_bind_left {α : Type u} {β : Type v} {γ : Type w}
    {f : β → Computation (α ⊕ β)} (hf : IsGuardedStep f) (g : α → Computation γ) :
    IsGuardedStep (fun b =>
      bind (f b) (Sum.elim (fun a => map Sum.inl (g a)) (fun b' => now (Sum.inr b')))) := by
  intro b b' h; dsimp only at h
  rcases hfb : step (f b) with ab | d'
  · cases ab with
    | inl a =>
      rw [now_eq_of_step hfb, bind_now, Sum.elim_inl] at h
      rcases hga : step (g a) with c | ga'
      · rw [now_eq_of_step hga, map_now] at h; simp at h
      · rw [later_eq_of_step hga, map_later] at h; exact later_ne_now h
    | inr b'' => exact hf b b'' (now_eq_of_step hfb)
  · rw [later_eq_of_step hfb, bind_later] at h; exact later_ne_now h

/-- Elgot Kleisli naturality for guarded iteration. -/
theorem guardedFeedback_bind {α : Type u} {β : Type v} {γ : Type w}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f)
    (g : α → Computation γ) (b : β) :
    bind (guardedFeedback f hf b) g =
      guardedFeedback
        (fun x =>
          bind (f x) (Sum.elim (fun a => map Sum.inl (g a)) (fun b' => now (Sum.inr b'))))
        (isGuardedStep_bind_left hf g) b := by
  let h : β → Computation γ := fun x => bind (guardedFeedback f hf x) g
  have hh : ∀ x, StrongDelayBisim (h x)
      (bind (bind (f x) (Sum.elim (fun a => map Sum.inl (g a))
        (fun b' => now (Sum.inr b')))) (Sum.elim now h)) := by
    intro x; apply strongDelayBisim_of_eq
    change bind (guardedFeedback f hf x) g = _
    conv_lhs => rw [guardedFeedback_unfold_bind f hf x, bind_assoc_eq]
    rw [bind_assoc_eq]
    congr 1; funext s
    cases s with
    | inl a =>
      simp only [Sum.elim_inl, bind_now, bind_map_left]
      have hcomp : Sum.elim now h ∘ Sum.inl = now := rfl
      rw [hcomp, bind_pure_eq]
    | inr b' => simp [h]
  exact (strongDelayBisim_iff_eq).1
    (guardedFeedback_uniqueUpToStrongBisim_bind (isGuardedStep_bind_left hf g) hh b)

theorem guardedFeedback_bind_strongDelayBisim {α : Type u} {β : Type v} {γ : Type w}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f)
    (g : α → Computation γ) (b : β) :
    StrongDelayBisim (bind (guardedFeedback f hf b) g)
      (guardedFeedback
        (fun x =>
          bind (f x) (Sum.elim (fun a => map Sum.inl (g a)) (fun b' => now (Sum.inr b'))))
        (isGuardedStep_bind_left hf g) b) :=
  strongDelayBisim_of_eq (guardedFeedback_bind f hf g b)

theorem guardedFeedback_bind_weakDelayBisim {α : Type u} {β : Type v} {γ : Type w}
    (f : β → Computation (α ⊕ β)) (hf : IsGuardedStep f)
    (g : α → Computation γ) (b : β) :
    WeakDelayBisim (bind (guardedFeedback f hf b) g)
      (guardedFeedback
        (fun x =>
          bind (f x) (Sum.elim (fun a => map Sum.inl (g a)) (fun b' => now (Sum.inr b'))))
        (isGuardedStep_bind_left hf g) b) :=
  weakDelayBisim_of_strongDelayBisim (guardedFeedback_bind_strongDelayBisim f hf g b)

/-- Right naturality (uniformity) for guarded iteration under a simulation `k : γ → β`. -/
theorem guardedFeedback_uniform {α : Type u} {β : Type v} {γ : Type w}
    {f' : γ → Computation (α ⊕ γ)} (hf' : IsGuardedStep f')
    {f : β → Computation (α ⊕ β)} (hf : IsGuardedStep f)
    (k : γ → β) (hk : ∀ c, map (Sum.map id k) (f' c) = f (k c)) (c : γ) :
    guardedFeedback f' hf' c = guardedFeedback f hf (k c) := by
  let h : γ → Computation α := fun x => guardedFeedback f hf (k x)
  have hh : ∀ x, StrongDelayBisim (h x) (bind (f' x) (Sum.elim now h)) := by
    intro x; apply strongDelayBisim_of_eq
    change guardedFeedback f hf (k x) = bind (f' x) (Sum.elim now h)
    rw [guardedFeedback_unfold_bind f hf (k x), ← hk x, bind_map_left]
    congr 1; funext s; cases s <;> rfl
  exact ((strongDelayBisim_iff_eq).1
    (guardedFeedback_uniqueUpToStrongBisim_bind hf' hh c)).symm

private theorem guardedFeedback_convergesTo_fwd {α : Type u} {β : Type v}
    {f₁ f₂ : β → Computation (α ⊕ β)}
    (hf₁ : IsGuardedStep f₁) (hf₂ : IsGuardedStep f₂)
    (hsim : ∀ b, WeakDelayBisim (f₁ b) (f₂ b))
    {n : ℕ} {b : β} {a : α} (hconv : guardedFeedback f₁ hf₁ b = laterN n (now a)) :
    ConvergesTo (guardedFeedback f₂ hf₂ b) a := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    have hc : ConvergesTo (guardedFeedback f₁ hf₁ b) a := ⟨n, hconv⟩
    rw [guardedFeedback_unfold_bind f₁ hf₁ b, convergesTo_bind_iff] at hc
    rcases hc with ⟨ab, hab, htail⟩
    cases ab with
    | inl a' =>
      rw [Sum.elim_inl, convergesTo_now] at htail; subst htail
      have hab₂ := ((weakDelayBisim_iff_convergesTo.1 (hsim b)) (Sum.inl a')).1 hab
      rw [guardedFeedback_unfold_bind f₂ hf₂ b, convergesTo_bind_iff]
      exact ⟨Sum.inl a', hab₂, by simp⟩
    | inr b' =>
      rw [Sum.elim_inr] at htail
      rcases hab with ⟨m, hm⟩; rcases htail with ⟨k, hk⟩
      have hm_pos : 0 < m := by
        by_contra! hm0
        rw [Nat.eq_zero_of_le_zero hm0, laterN_zero] at hm
        exact hf₁ b b' hm
      have hmnk : laterN n (now a) = laterN (m + k) (now a) := by
        rw [← hconv, guardedFeedback_unfold_bind f₁ hf₁ b, hm, bind_laterN,
          bind_now, Sum.elim_inr, hk, laterN_add]
      have hn_eq : n = m + k := by
        have hres1 : Computation.Results (laterN n (now a)) a n :=
          Computation.results_thinkN_pure a n
        have hres2 : Computation.Results (laterN (m + k) (now a)) a (m + k) :=
          Computation.results_thinkN_pure a (m + k)
        rw [hmnk] at hres1; exact hres1.len_unique hres2
      have hc2 := ih k (by rw [hn_eq]; omega) hk
      have hab₂ := ((weakDelayBisim_iff_convergesTo.1 (hsim b)) (Sum.inr b')).1 ⟨m, hm⟩
      rw [guardedFeedback_unfold_bind f₂ hf₂ b, convergesTo_bind_iff]
      exact ⟨Sum.inr b', hab₂, hc2⟩

/-- Congruence of `guardedFeedback` with respect to termination-sensitive weak bisimilarity. -/
theorem guardedFeedback_weakDelayBisim_congr {α : Type u} {β : Type v}
    {f₁ f₂ : β → Computation (α ⊕ β)}
    (hf₁ : IsGuardedStep f₁) (hf₂ : IsGuardedStep f₂)
    (hsim : ∀ b, WeakDelayBisim (f₁ b) (f₂ b)) (b : β) :
    WeakDelayBisim (guardedFeedback f₁ hf₁ b) (guardedFeedback f₂ hf₂ b) := by
  rw [weakDelayBisim_iff_convergesTo]; intro a
  exact ⟨fun ⟨_, hn⟩ => guardedFeedback_convergesTo_fwd hf₁ hf₂ hsim hn,
    fun ⟨_, hn⟩ => guardedFeedback_convergesTo_fwd hf₂ hf₁
      (fun x => weakDelayBisim_symm (hsim x)) hn⟩

/-! ## Concrete non-vacuity and sharpness witnesses -/

/-- Concrete guarded wait arrow `fun _ => later (now (Sum.inr PUnit.unit))` that diverges under
feedback. -/
private def guardedWaitArrow : PUnit.{1} → Computation (ℕ ⊕ PUnit.{1}) :=
  fun _ => later (now (Sum.inr PUnit.unit))

private theorem isGuardedStep_guardedWaitArrow : IsGuardedStep guardedWaitArrow :=
  fun _ _ h => later_ne_now h

/-- Concrete guarded countdown arrow on `ℕ` terminating at `0` or stepping down by `1`. -/
private def countdownArrow : ℕ → Computation (ℕ ⊕ ℕ)
  | 0 => now (Sum.inl 0)
  | k + 1 => later (now (Sum.inr k))

private theorem countdownArrow_zero : countdownArrow 0 = now (Sum.inl 0) := by rfl

private theorem countdownArrow_succ (k : ℕ) :
    countdownArrow (k + 1) = later (now (Sum.inr k)) := by rfl

private theorem isGuardedStep_countdownArrow : IsGuardedStep countdownArrow := by
  intro k _ h
  cases k with
  | zero => rw [countdownArrow_zero, now_inj] at h; cases h
  | succ _ => rw [countdownArrow_succ] at h; exact later_ne_now h

/-- `later (later (now 42))` is weakly bisimilar to `now 42`, but not strongly bisimilar. -/
private theorem witness_later_later_now_weak_not_strong :
    WeakDelayBisim (later (later (now (42 : ℕ)))) (now 42) ∧
      ¬ StrongDelayBisim (later (later (now (42 : ℕ)))) (now 42) := by
  refine ⟨by simp [weakDelayBisim_refl], ?_⟩
  rw [strongDelayBisim_iff_eq]; exact later_ne_now

/-- Divergent `never` is not weakly bisimilar to `now 0`. -/
private theorem witness_never_not_weakDelayBisim_now :
    ¬ WeakDelayBisim (never : Computation ℕ) (now 0) := by
  intro h
  rw [weakDelayBisim_iff_convergesTo] at h
  have h0 : ConvergesTo (never : Computation ℕ) 0 :=
    (h 0).2 ((convergesTo_now 0 0).2 rfl)
  exact not_convergesTo_never 0 h0

/-- Sharpness witness for guardedness: the unguarded arrow `f () = now (Sum.inr ())` fails
`IsGuardedStep` and admits distinct strong fixed points `now 0` and `never`. -/
private theorem witness_unguarded_nonunique :
    let f : PUnit → Computation (ℕ ⊕ PUnit) := fun _ => now (Sum.inr PUnit.unit)
    ¬ IsGuardedStep f ∧
      (∀ b, StrongDelayBisim (now (0 : ℕ)) ((f b) >>= Sum.elim now (fun _ => now 0))) ∧
      (∀ b, StrongDelayBisim (never : Computation ℕ)
        ((f b) >>= Sum.elim now (fun _ => never))) ∧
      (now (0 : ℕ) : Computation ℕ) ≠ never := by
  intro f
  refine ⟨?_, fun _ => by simp [f, Computation.has_bind_eq_bind],
    fun _ => by simp [f, Computation.has_bind_eq_bind],
    fun h => by apply_fun step at h; simp at h⟩
  dsimp [IsGuardedStep]; push Not
  exact ⟨PUnit.unit, PUnit.unit, rfl⟩

/-- Sharpness witness showing guardedness does not force uniqueness up to `WeakDelayBisim`:
`guardedWaitArrow () = later (now (Sum.inr ()))` is guarded, yet both `now 0` and
`guardedFeedback guardedWaitArrow isGuardedStep_guardedWaitArrow ()` satisfy the unfolding
equation up to `WeakDelayBisim` while failing to be weakly bisimilar. -/
private theorem witness_guarded_weak_nonunique :
    (∀ b, WeakDelayBisim (now (0 : ℕ))
      ((guardedWaitArrow b) >>= Sum.elim now (fun _ => now 0))) ∧
    (∀ b, WeakDelayBisim
      (guardedFeedback guardedWaitArrow isGuardedStep_guardedWaitArrow b)
      ((guardedWaitArrow b) >>=
        Sum.elim now (guardedFeedback guardedWaitArrow isGuardedStep_guardedWaitArrow))) ∧
    ¬ WeakDelayBisim (now (0 : ℕ))
      (guardedFeedback guardedWaitArrow isGuardedStep_guardedWaitArrow PUnit.unit) := by
  refine ⟨fun _ => by simp [guardedWaitArrow, Computation.has_bind_eq_bind, weakDelayBisim_refl],
    fun b => guardedFeedback_unfold_weakDelayBisim
      guardedWaitArrow isGuardedStep_guardedWaitArrow b, ?_⟩
  have hnever : ∀ b, StrongDelayBisim (never : Computation ℕ)
      ((guardedWaitArrow b) >>= Sum.elim now (fun _ => never)) := fun _ => by
    simp [guardedWaitArrow, Computation.has_bind_eq_bind, never_eq_later_never.symm]
  have huniq := (strongDelayBisim_iff_eq).1
    (guardedFeedback_uniqueUpToStrongBisim
      isGuardedStep_guardedWaitArrow hnever PUnit.unit)
  rw [← huniq]
  intro hweak
  exact witness_never_not_weakDelayBisim_now (weakDelayBisim_symm hweak)

/-- Concrete terminating guarded recursion witness: `countdownArrow` on `ℕ` converges to `0`
in `2` steps from state `2`. -/
private theorem witness_guardedFeedback_countdown :
    guardedFeedback countdownArrow isGuardedStep_countdownArrow 2 = laterN 2 (now 0) ∧
      WeakDelayBisim (guardedFeedback countdownArrow isGuardedStep_countdownArrow 2)
        (now 0) := by
  have heq : guardedFeedback countdownArrow isGuardedStep_countdownArrow 2 =
      laterN 2 (now 0) := by
    rw [guardedFeedback_unfold countdownArrow isGuardedStep_countdownArrow 2,
      countdownArrow_succ, Computation.has_bind_eq_bind, Computation.think_bind,
      Computation.ret_bind, Sum.elim_inr,
      guardedFeedback_unfold countdownArrow isGuardedStep_countdownArrow 1,
      countdownArrow_succ, Computation.has_bind_eq_bind, Computation.think_bind,
      Computation.ret_bind, Sum.elim_inr,
      guardedFeedback_unfold countdownArrow isGuardedStep_countdownArrow 0,
      countdownArrow_zero, Computation.has_bind_eq_bind, Computation.ret_bind, Sum.elim_inl]
    have hcount : (1 + 1 : ℕ) = 2 := by ring
    rw [← hcount, laterN_succ, laterN_succ, laterN_zero]
  exact ⟨heq, by rw [heq]; simp [weakDelayBisim_refl]⟩

end PaperLib.Data.Seq.DelayWeakBisim
