module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.NondetSpaceCompression
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Nondeterministic Structured Register Programs (`NRegProg`)

Formalization under standard Lean axioms of nondeterministic structured register programs
(`NRegProg`), extending `RegProg` with binary nondeterministic choice (`ndBranch`) and dead-end
rejection (`abort`), together with compilation to `MultiTapeTM`, bounded-space and unbounded-space
execution relations (`ExecBound`, `ExecAny`), introduction and inversion lemmas, deterministic
uniqueness, and semantic bridges to `MultiTapeTM.AcceptsInSpace` / `MultiTapeTM.Accepts`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.NRegProg`,
  `PaperLib.Computability.SchaeferHolantKernel.RegProg.toNRegProg`,
  `PaperLib.Computability.SchaeferHolantKernel.NRegProg.toMultiTapeTM`,
  `PaperLib.Computability.SchaeferHolantKernel.NRegProg.ExecBound`,
  `PaperLib.Computability.SchaeferHolantKernel.NRegProg.ExecAny`.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.NRegProg.ExecBound.acceptsInSpace`,
  `PaperLib.Computability.SchaeferHolantKernel.NRegProg.accepts_imp_execAny`,
  `PaperLib.Computability.SchaeferHolantKernel.NRegProg.execAny_ofDet_unique`.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 4, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! ### Section 2: Nondeterministic Structured Register Programs (`NRegProg`) -/

/-- Nondeterministic structured control-flow DSL with finite register `σ`, extending `RegProg`
with binary nondeterministic choice `ndBranch` and dead-end rejection `abort`. -/
inductive NRegProg (σ : Type) (k : ℕ) (αΓ : Type u) (Γ : Type v) : Type (max u v) where
  | skip | abort | act (f : RegTapeAction σ k αΓ Γ)
  | ndBranch (p₁ p₂ : NRegProg σ k αΓ Γ) | seq (p₁ p₂ : NRegProg σ k αΓ Γ)
  | ite (cond : RegTapeTest σ k αΓ Γ) (p₁ p₂ : NRegProg σ k αΓ Γ)
  | whileLoop (cond : RegTapeTest σ k αΓ Γ) (body : NRegProg σ k αΓ Γ)

/-- Embed a deterministic `RegProg` into `NRegProg`. -/
@[expose] def RegProg.toNRegProg {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v} :
    RegProg σ k αΓ Γ → NRegProg σ k αΓ Γ
  | .skip => .skip | .act f => .act f | .seq p₁ p₂ => .seq p₁.toNRegProg p₂.toNRegProg
  | .ite c p₁ p₂ => .ite c p₁.toNRegProg p₂.toNRegProg | .whileLoop c b => .whileLoop c b.toNRegProg

namespace NRegProg

variable {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v}

/-- Finite control-location type induced recursively by `NRegProg` syntax. -/
@[expose] def Loc : NRegProg σ k αΓ Γ → Type
  | .skip => Empty | .abort | .act _ => Unit
  | .ndBranch p₁ p₂ | .ite _ p₁ p₂ => Unit ⊕ (p₁.Loc ⊕ p₂.Loc)
  | .seq p₁ p₂ => p₁.Loc ⊕ p₂.Loc | .whileLoop _ b => Unit ⊕ b.Loc

instance instFintypeLoc : (p : NRegProg σ k αΓ Γ) → Fintype p.Loc
  | .skip => inferInstanceAs (Fintype Empty) | .abort | .act _ => inferInstanceAs (Fintype Unit)
  | .ndBranch p₁ p₂ | .ite _ p₁ p₂ =>
    let _ := p₁.instFintypeLoc; let _ := p₂.instFintypeLoc
    inferInstanceAs (Fintype (Unit ⊕ (p₁.Loc ⊕ p₂.Loc)))
  | .seq p₁ p₂ =>
    let _ := p₁.instFintypeLoc; let _ := p₂.instFintypeLoc
    inferInstanceAs (Fintype (p₁.Loc ⊕ p₂.Loc))
  | .whileLoop _ b => let _ := b.instFintypeLoc; inferInstanceAs (Fintype (Unit ⊕ b.Loc))

instance instDecidableEqLoc : (p : NRegProg σ k αΓ Γ) → DecidableEq p.Loc
  | .skip => inferInstanceAs (DecidableEq Empty)
  | .abort | .act _ => inferInstanceAs (DecidableEq Unit)
  | .ndBranch p₁ p₂ | .ite _ p₁ p₂ =>
    let _ := p₁.instDecidableEqLoc; let _ := p₂.instDecidableEqLoc
    inferInstanceAs (DecidableEq (Unit ⊕ (p₁.Loc ⊕ p₂.Loc)))
  | .seq p₁ p₂ =>
    let _ := p₁.instDecidableEqLoc; let _ := p₂.instDecidableEqLoc
    inferInstanceAs (DecidableEq (p₁.Loc ⊕ p₂.Loc))
  | .whileLoop _ b => let _ := b.instDecidableEqLoc; inferInstanceAs (DecidableEq (Unit ⊕ b.Loc))

/-- Optional entry control location of `p`. -/
@[expose] def entry : (p : NRegProg σ k αΓ Γ) → Option p.Loc
  | .skip => none | .abort | .act _ => some ()
  | .ndBranch _ _ | .ite _ _ _ | .whileLoop _ _ => some (.inl ())
  | .seq p₁ p₂ => match p₁.entry with | some q => some (.inl q) | none => p₂.entry.map .inr

@[simp] lemma entry_skip : (NRegProg.skip (σ := σ) (k := k) (αΓ := αΓ) (Γ := Γ)).entry = none := rfl

@[simp] lemma entry_abort :
    (NRegProg.abort (σ := σ) (k := k) (αΓ := αΓ) (Γ := Γ)).entry = some () := rfl

@[simp] lemma entry_act (f : RegTapeAction σ k αΓ Γ) : (NRegProg.act f).entry = some () := rfl

@[simp] lemma entry_ndBranch (p₁ p₂ : NRegProg σ k αΓ Γ) :
    (p₁.ndBranch p₂).entry = some (.inl ()) := rfl

@[simp] lemma entry_ite (c : RegTapeTest σ k αΓ Γ) (p₁ p₂ : NRegProg σ k αΓ Γ) :
    (NRegProg.ite c p₁ p₂).entry = some (.inl ()) := rfl

@[simp] lemma entry_whileLoop (c : RegTapeTest σ k αΓ Γ) (b : NRegProg σ k αΓ Γ) :
    (NRegProg.whileLoop c b).entry = some (.inl ()) := rfl

/-- Local nondeterministic transition set at `(loc, r)` of `p` on scanned symbols. -/
@[expose] def stepLocSet : (p : NRegProg σ k αΓ Γ) → p.Loc → σ → Option αΓ → (Fin k → Option Γ) →
    Set (Option p.Loc × σ × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
  | .skip, q, _, _, _ => Empty.elim q | .abort, (), _, _, _ => ∅
  | .act f, (), r, a, w => {(none, (f r a w).1, (f r a w).2)}
  | .ndBranch p₁ p₂, .inl (), r, a, w =>
    {(p₁.entry.map (.inr ∘ .inl), r, TapeAction.noop a w),
     (p₂.entry.map (.inr ∘ .inr), r, TapeAction.noop a w)}
  | .ndBranch p₁ _, .inr (.inl q₁), r, a, w | .ite _ p₁ _, .inr (.inl q₁), r, a, w =>
    (fun t ↦ (t.1.map (.inr ∘ .inl), t.2)) '' p₁.stepLocSet q₁ r a w
  | .ndBranch _ p₂, .inr (.inr q₂), r, a, w | .ite _ _ p₂, .inr (.inr q₂), r, a, w =>
    (fun t ↦ (t.1.map (.inr ∘ .inr), t.2)) '' p₂.stepLocSet q₂ r a w
  | .seq p₁ p₂, .inl q₁, r, a, w =>
    (fun t ↦ (match t.1 with | some q₁' => some (.inl q₁') | none => p₂.entry.map .inr, t.2)) ''
      p₁.stepLocSet q₁ r a w
  | .seq _ p₂, .inr q₂, r, a, w => (fun t ↦ (t.1.map .inr, t.2)) '' p₂.stepLocSet q₂ r a w
  | .ite c p₁ p₂, .inl (), r, a, w =>
    {(if c r a w then p₁.entry.map (.inr ∘ .inl) else p₂.entry.map (.inr ∘ .inr),
      r, TapeAction.noop a w)}
  | .whileLoop c b, .inl (), r, a, w =>
    {(if c r a w then match b.entry with | some q => some (.inr q) | none => some (.inl ())
      else none, r, TapeAction.noop a w)}
  | .whileLoop _ b, .inr q, r, a, w =>
    (fun t ↦ (match t.1 with | some q' => some (.inr q') | none => some (.inl ()), t.2)) ''
      b.stepLocSet q r a w

/-- Compile an `NRegProg` with initial register `r₀` and accepting test `acceptCond` into a
nondeterministic `MultiTapeTM k αΓ Γ`. -/
@[expose] def toMultiTapeTM [Fintype σ] [DecidableEq σ] (p : NRegProg σ k αΓ Γ) (r₀ : σ)
    (acceptCond : RegTapeTest σ k αΓ Γ) : MultiTapeTM k αΓ Γ where
  Q := (Option p.Loc × σ) ⊕ Bool; qFin := inferInstance; qDec := inferInstance
  q₀ := .inl (p.entry, r₀); accept := {.inr true}; reject := {.inr false}
  disjoint_accept_reject := by simp
  transSet q a w := match q with
    | .inl (some loc, r) => (fun t ↦ (.inl (t.1, t.2.1), t.2.2)) '' p.stepLocSet loc r a w
    | .inl (none, r) => {(.inr (acceptCond r a w), TapeAction.noop a w)}
    | .inr _ => ∅

/-- Single unrestricted operational step of `NRegProg`. -/
@[expose] def StepAny (p : NRegProg σ k αΓ Γ) (input : List αΓ)
    (st₁ st₂ : Option p.Loc × RegState σ k αΓ Γ input) : Prop :=
  ∃ (loc : p.Loc) (res : Option p.Loc × σ × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)),
    st₁.1 = some loc ∧ res ∈ p.stepLocSet loc st₁.2.1 (input[st₁.2.2.inPos]?)
      (fun i ↦ st₁.2.2.work i (st₁.2.2.workPos i)) ∧
    st₂ = (res.1, res.2.1,
      ⟨res.2.2.2.1.moveNat st₁.2.2.inPos input.length, HeadMove.moveNat_le st₁.2.2.inPos_le _,
        fun i ↦ Function.update (st₁.2.2.work i) (st₁.2.2.workPos i) (res.2.2.1 i),
        fun i ↦ st₁.2.2.workPos i + (res.2.2.2.2 i).toInt⟩)

/-- Single space-bounded operational step of `NRegProg`. -/
@[expose] def StepWithin (p : NRegProg σ k αΓ Γ) (input : List αΓ) (bound : ℕ)
    (st₁ st₂ : Option p.Loc × RegState σ k αΓ Γ input) : Prop :=
  st₁.2.2.UsesSpace bound ∧ st₂.2.2.UsesSpace bound ∧ p.StepAny input st₁ st₂

/-- Space-bounded nondeterministic execution relation for `NRegProg`. -/
@[expose] def ExecBound (p : NRegProg σ k αΓ Γ) (input : List αΓ)
    (rs₁ rs₂ : RegState σ k αΓ Γ input) (bound : ℕ) : Prop :=
  Relation.ReflTransGen (p.StepWithin input bound) (p.entry, rs₁) (none, rs₂)

/-- Unrestricted-space nondeterministic execution relation for `NRegProg`. -/
@[expose] def ExecAny (p : NRegProg σ k αΓ Γ) (input : List αΓ)
    (rs₁ rs₂ : RegState σ k αΓ Γ input) : Prop :=
  Relation.ReflTransGen (p.StepAny input) (p.entry, rs₁) (none, rs₂)

@[reducible] private def optEmb {α β : Type} (emb : α → β) (exitLoc : Option β) (x : Option α) :
    Option β := match x with | some l => some (emb l) | none => exitLoc

private lemma optEmb_none {α β : Type} (emb : α → β) (x : Option α) :
    optEmb emb none x = x.map emb := by cases x <;> rfl

private lemma stepAny_noop_eq {p : NRegProg σ k αΓ Γ} {input : List αΓ}
    {loc' : Option p.Loc} {rs : RegState σ k αΓ Γ input} :
    (loc', rs.1,
      ⟨HeadMove.moveNat rs.2.inPos input.length .stay, HeadMove.moveNat_le rs.2.inPos_le _,
        fun i ↦ Function.update (rs.2.work i) (rs.2.workPos i) (rs.2.work i (rs.2.workPos i)),
        fun i ↦ rs.2.workPos i + HeadMove.stay.toInt⟩) = (loc', rs) :=
  Prod.ext rfl (Prod.ext rfl (TapeState.apply_noop rs.2))

private lemma stepAny_noop {p : NRegProg σ k αΓ Γ} {input : List αΓ} {loc : p.Loc}
    {loc' : Option p.Loc} {rs : RegState σ k αΓ Γ input}
    (hmem : (loc', rs.1, TapeAction.noop (input[rs.2.inPos]?)
      (fun i ↦ rs.2.work i (rs.2.workPos i))) ∈ p.stepLocSet loc rs.1 (input[rs.2.inPos]?)
      (fun i ↦ rs.2.work i (rs.2.workPos i))) : p.StepAny input (some loc, rs) (loc', rs) :=
  ⟨loc, _, rfl, hmem, stepAny_noop_eq.symm⟩

private lemma execBound_map {p q : NRegProg σ k αΓ Γ} {input : List αΓ} {bound : ℕ}
    (emb : p.Loc → q.Loc) (exitLoc : Option q.Loc)
    (hstep : ∀ loc r a w t, t ∈ p.stepLocSet loc r a w →
      (optEmb emb exitLoc t.1, t.2) ∈ q.stepLocSet (emb loc) r a w)
    {rs₁ rs₂ : RegState σ k αΓ Γ input} (he : p.ExecBound input rs₁ rs₂ bound) :
    Relation.ReflTransGen (q.StepWithin input bound)
      (optEmb emb exitLoc p.entry, rs₁) (exitLoc, rs₂) :=
  Relation.ReflTransGen.lift (fun st : Option p.Loc × RegState σ k αΓ Γ input ↦
      (optEmb emb exitLoc st.1, st.2))
    (fun _ _ ⟨h1, h2, loc, res, hloc, hres, hst⟩ ↦ by
      subst hst
      exact ⟨h1, h2, emb loc, _, by dsimp only; rw [hloc], hstep loc _ _ _ res hres, rfl⟩)
    _ _ he

private lemma execBound_map_none {p q : NRegProg σ k αΓ Γ} {input : List αΓ} {bound : ℕ}
    (emb : p.Loc → q.Loc) (hstep : ∀ loc r a w t, t ∈ p.stepLocSet loc r a w →
      (t.1.map emb, t.2) ∈ q.stepLocSet (emb loc) r a w)
    {rs₁ rs₂ : RegState σ k αΓ Γ input} (he : p.ExecBound input rs₁ rs₂ bound) :
    Relation.ReflTransGen (q.StepWithin input bound) (p.entry.map emb, rs₁) (none, rs₂) := by
  rw [← optEmb_none]
  exact execBound_map emb none (fun l r a w t ht ↦ by rw [optEmb_none]; exact hstep l r a w t ht) he

private lemma execAny_map {p q : NRegProg σ k αΓ Γ} {input : List αΓ}
    (emb : p.Loc → q.Loc) (exitLoc : Option q.Loc)
    (hstep : ∀ loc r a w t, t ∈ p.stepLocSet loc r a w →
      (optEmb emb exitLoc t.1, t.2) ∈ q.stepLocSet (emb loc) r a w)
    {rs₁ rs₂ : RegState σ k αΓ Γ input} (he : p.ExecAny input rs₁ rs₂) :
    Relation.ReflTransGen (q.StepAny input) (optEmb emb exitLoc p.entry, rs₁) (exitLoc, rs₂) :=
  Relation.ReflTransGen.lift (fun st : Option p.Loc × RegState σ k αΓ Γ input ↦
      (optEmb emb exitLoc st.1, st.2))
    (fun _ _ ⟨loc, res, hloc, hres, hst⟩ ↦ by
      subst hst; exact ⟨emb loc, _, by dsimp only; rw [hloc], hstep loc _ _ _ res hres, rfl⟩)
    _ _ he

private lemma execAny_map_none {p q : NRegProg σ k αΓ Γ} {input : List αΓ}
    (emb : p.Loc → q.Loc) (hstep : ∀ loc r a w t, t ∈ p.stepLocSet loc r a w →
      (t.1.map emb, t.2) ∈ q.stepLocSet (emb loc) r a w)
    {rs₁ rs₂ : RegState σ k αΓ Γ input} (he : p.ExecAny input rs₁ rs₂) :
    Relation.ReflTransGen (q.StepAny input) (p.entry.map emb, rs₁) (none, rs₂) := by
  rw [← optEmb_none]
  exact execAny_map emb none (fun l r a w t ht ↦ by rw [optEmb_none]; exact hstep l r a w t ht) he

private lemma stepAny_none_eq {p : NRegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ : RegState σ k αΓ Γ input}
    (h : Relation.ReflTransGen (p.StepAny input) (none, rs₁) (none, rs₂)) : rs₁ = rs₂ := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact congrArg Prod.snd heq
  | inr hs => rcases hs with ⟨_, ⟨_, _, hl, _, _⟩, _⟩; cases hl

private lemma reachesExact_split {p q : NRegProg σ k αΓ Γ} {input : List αΓ}
    (emb : q.Loc → p.Loc) (exitLoc : Option p.Loc)
    (hinv : ∀ loc r a w t, t ∈ p.stepLocSet (emb loc) r a w →
      ∃ t' ∈ q.stepLocSet loc r a w, t = (optEmb emb exitLoc t'.1, t'.2)) :
    ∀ (n : ℕ) (loc₀ : Option q.Loc) (rs₁ rs₂ : RegState σ k αΓ Γ input),
      Relation.ReachesExact (p.StepAny input) n (optEmb emb exitLoc loc₀, rs₁) (none, rs₂) →
      ∃ m ≤ n, ∃ rs', Relation.ReflTransGen (q.StepAny input) (loc₀, rs₁) (none, rs') ∧
        Relation.ReachesExact (p.StepAny input) (n - m) (exitLoc, rs') (none, rs₂) := by
  intro n; induction n with
  | zero =>
    rintro (_ | loc) rs₁ rs₂ h
    · exact ⟨0, le_rfl, rs₁, .refl, h⟩
    · simp only [Relation.reachesExact_zero, optEmb, Prod.mk.injEq, reduceCtorEq, false_and] at h
  | succ n ih =>
    rintro (_ | loc) rs₁ rs₂ h
    · exact ⟨0, Nat.zero_le _, rs₁, .refl, h⟩
    · rcases h with ⟨_, ⟨_, res, hloc, hres, rfl⟩, hrest⟩; cases hloc
      rcases hinv loc _ _ _ res hres with ⟨t', ht', rfl⟩
      rcases ih t'.1 _ rs₂ hrest with ⟨m, hm, rs', hrq, hrp⟩
      exact ⟨m + 1, Nat.succ_le_succ hm, rs', .head ⟨loc, t', rfl, ht', rfl⟩ hrq,
        by simpa [Nat.succ_sub_succ] using hrp⟩

private lemma execAny_of_emb {p q : NRegProg σ k αΓ Γ} {input : List αΓ} (emb : q.Loc → p.Loc)
    (hinv : ∀ loc r a w t, t ∈ p.stepLocSet (emb loc) r a w →
      ∃ t' ∈ q.stepLocSet loc r a w, t = (t'.1.map emb, t'.2))
    {rs₁ rs₂ : RegState σ k αΓ Γ input}
    (h : Relation.ReflTransGen (p.StepAny input) (q.entry.map emb, rs₁) (none, rs₂)) :
    q.ExecAny input rs₁ rs₂ := by
  rcases Relation.reflTransGen_iff_exists_reachesExact.mp h with ⟨n, hn⟩
  rw [← optEmb_none emb q.entry] at hn
  rcases reachesExact_split emb none (fun loc r a w t ht ↦ by
      rcases hinv loc r a w t ht with ⟨t', ht', rfl⟩; exact ⟨t', ht', by rw [optEmb_none]⟩)
      n q.entry rs₁ rs₂ hn with ⟨_, _, rs', hrq, hrp⟩
  exact (stepAny_none_eq (Relation.reflTransGen_iff_exists_reachesExact.mpr ⟨_, hrp⟩)) ▸ hrq

/-- Space-bound monotonicity of `NRegProg.ExecBound`. -/
theorem ExecBound.mono {p : NRegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ : RegState σ k αΓ Γ input} {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂)
    (he : p.ExecBound input rs₁ rs₂ b₁) : p.ExecBound input rs₁ rs₂ b₂ :=
  Relation.ReflTransGen.lift id (fun _ _ ⟨h1, h2, hs⟩ ↦
    ⟨fun i ↦ ⟨(h1 i).1.trans (Int.ofNat_le.mpr hb), fun j hj ↦ (h1 i).2 j (by omega)⟩,
     fun i ↦ ⟨(h2 i).1.trans (Int.ofNat_le.mpr hb), fun j hj ↦ (h2 i).2 j (by omega)⟩, hs⟩) _ _ he

/-- Forgetting the space bound maps `ExecBound` to `ExecAny`. -/
theorem ExecBound.toExecAny {p : NRegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ : RegState σ k αΓ Γ input} {bound : ℕ} (he : p.ExecBound input rs₁ rs₂ bound) :
    p.ExecAny input rs₁ rs₂ := Relation.ReflTransGen.lift id (fun _ _ h ↦ h.2.2) _ _ he

/-- Execution rule for `NRegProg.skip`. -/
theorem ExecBound.skip {input : List αΓ} {rs : RegState σ k αΓ Γ input} {bound : ℕ} :
    (NRegProg.skip (σ := σ) (k := k)).ExecBound input rs rs bound := .refl

/-- Execution rule for an atomic register/tape action `NRegProg.act f`. -/
theorem ExecBound.act {f : RegTapeAction σ k αΓ Γ} {input : List αΓ} {r : σ}
    {s : TapeState k αΓ Γ input} {bound : ℕ} (hs : s.UsesSpace bound)
    (hs' : (s.apply (f.toTapeAction r)).UsesSpace bound) :
    (NRegProg.act f).ExecBound input (r, s) ((f r (input[s.inPos]?)
      (fun i ↦ s.work i (s.workPos i))).1, s.apply (f.toTapeAction r)) bound :=
  .single ⟨hs, hs', (), _, rfl, rfl, rfl⟩

/-- Left-branch execution rule for `NRegProg.ndBranch`. -/
theorem ExecBound.ndBranch_left {p₁ p₂ : NRegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ : RegState σ k αΓ Γ input} {bound : ℕ} (hs : rs₁.2.UsesSpace bound)
    (h₁ : p₁.ExecBound input rs₁ rs₂ bound) : (p₁.ndBranch p₂).ExecBound input rs₁ rs₂ bound :=
  .head ⟨hs, hs, stepAny_noop (p := p₁.ndBranch p₂) (Or.inl rfl)⟩
    (execBound_map_none (q := p₁.ndBranch p₂) (Sum.inr ∘ Sum.inl)
      (fun _ _ _ _ t ht ↦ ⟨t, ht, rfl⟩) h₁)

/-- Right-branch execution rule for `NRegProg.ndBranch`. -/
theorem ExecBound.ndBranch_right {p₁ p₂ : NRegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ : RegState σ k αΓ Γ input} {bound : ℕ} (hs : rs₁.2.UsesSpace bound)
    (h₂ : p₂.ExecBound input rs₁ rs₂ bound) : (p₁.ndBranch p₂).ExecBound input rs₁ rs₂ bound :=
  .head ⟨hs, hs, stepAny_noop (p := p₁.ndBranch p₂) (Or.inr rfl)⟩
    (execBound_map_none (q := p₁.ndBranch p₂) (Sum.inr ∘ Sum.inr)
      (fun _ _ _ _ t ht ↦ ⟨t, ht, rfl⟩) h₂)

/-- Sequential composition execution rule for `NRegProg.seq`. -/
theorem ExecBound.seq {p₁ p₂ : NRegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ rs₃ : RegState σ k αΓ Γ input} {bound : ℕ}
    (h₁ : p₁.ExecBound input rs₁ rs₂ bound) (h₂ : p₂.ExecBound input rs₂ rs₃ bound) :
    (p₁.seq p₂).ExecBound input rs₁ rs₃ bound := by
  have he : (p₁.seq p₂).entry = optEmb Sum.inl (p₂.entry.map Sum.inr) p₁.entry := by
    dsimp only [entry, optEmb]; cases p₁.entry <;> rfl
  rw [ExecBound, he]
  exact (execBound_map (q := p₁.seq p₂) Sum.inl (p₂.entry.map Sum.inr)
    (fun _ _ _ _ t ht ↦ ⟨t, ht, by rcases t with ⟨(_ | _), _⟩ <;> rfl⟩) h₁).trans
    (execBound_map_none (q := p₁.seq p₂) Sum.inr (fun _ _ _ _ t ht ↦ ⟨t, ht, rfl⟩) h₂)

/-- True-branch execution rule for `NRegProg.ite`. -/
theorem ExecBound.ite_true {cond : RegTapeTest σ k αΓ Γ} {p₁ p₂ : NRegProg σ k αΓ Γ}
    {input : List αΓ} {rs₁ rs₂ : RegState σ k αΓ Γ input} {bound : ℕ}
    (hs : rs₁.2.UsesSpace bound)
    (hc : cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) = true)
    (h₁ : p₁.ExecBound input rs₁ rs₂ bound) :
    (NRegProg.ite cond p₁ p₂).ExecBound input rs₁ rs₂ bound :=
  .head ⟨hs, hs, stepAny_noop (p := NRegProg.ite cond p₁ p₂) (by simp [stepLocSet, hc])⟩
    (execBound_map_none (q := NRegProg.ite cond p₁ p₂) (Sum.inr ∘ Sum.inl)
      (fun _ _ _ _ t ht ↦ ⟨t, ht, rfl⟩) h₁)

/-- False-branch execution rule for `NRegProg.ite`. -/
theorem ExecBound.ite_false {cond : RegTapeTest σ k αΓ Γ} {p₁ p₂ : NRegProg σ k αΓ Γ}
    {input : List αΓ} {rs₁ rs₂ : RegState σ k αΓ Γ input} {bound : ℕ}
    (hs : rs₁.2.UsesSpace bound)
    (hc : cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) = false)
    (h₂ : p₂.ExecBound input rs₁ rs₂ bound) :
    (NRegProg.ite cond p₁ p₂).ExecBound input rs₁ rs₂ bound :=
  .head ⟨hs, hs, stepAny_noop (p := NRegProg.ite cond p₁ p₂) (by simp [stepLocSet, hc])⟩
    (execBound_map_none (q := NRegProg.ite cond p₁ p₂) (Sum.inr ∘ Sum.inr)
      (fun _ _ _ _ t ht ↦ ⟨t, ht, rfl⟩) h₂)

/-- Exit execution rule for `NRegProg.whileLoop` when the guard evaluates to `false`. -/
theorem ExecBound.while_false {cond : RegTapeTest σ k αΓ Γ} {body : NRegProg σ k αΓ Γ}
    {input : List αΓ} {rs : RegState σ k αΓ Γ input} {bound : ℕ} (hs : rs.2.UsesSpace bound)
    (hc : cond rs.1 (input[rs.2.inPos]?) (fun i ↦ rs.2.work i (rs.2.workPos i)) = false) :
    (NRegProg.whileLoop cond body).ExecBound input rs rs bound :=
  .single ⟨hs, hs, stepAny_noop (p := NRegProg.whileLoop cond body) (by simp [stepLocSet, hc])⟩

/-- Unrolling execution rule for `NRegProg.whileLoop` when the guard evaluates to `true`. -/
theorem ExecBound.while_true {cond : RegTapeTest σ k αΓ Γ} {body : NRegProg σ k αΓ Γ}
    {input : List αΓ} {rs₁ rs₂ rs₃ : RegState σ k αΓ Γ input} {bound : ℕ}
    (hs : rs₁.2.UsesSpace bound)
    (hc : cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) = true)
    (hb : body.ExecBound input rs₁ rs₂ bound)
    (hl : (NRegProg.whileLoop cond body).ExecBound input rs₂ rs₃ bound) :
    (NRegProg.whileLoop cond body).ExecBound input rs₁ rs₃ bound :=
  .head ⟨hs, hs, stepAny_noop (p := NRegProg.whileLoop cond body)
      (by simp only [stepLocSet, hc, ↓reduceIte, Set.mem_singleton_iff]; cases body.entry <;> rfl)⟩
    ((execBound_map (q := NRegProg.whileLoop cond body) Sum.inr (some (Sum.inl ()))
      (fun _ _ _ _ t ht ↦ ⟨t, ht, by rcases t with ⟨(_ | _), _⟩ <;> rfl⟩) hb).trans hl)

private def detLocFun : (d : RegProg σ k αΓ Γ) → d.Loc → d.toNRegProg.Loc
  | .skip, q => Empty.elim q | .act _, () => ()
  | .seq p₁ _, .inl q₁ => .inl (detLocFun p₁ q₁) | .seq _ p₂, .inr q₂ => .inr (detLocFun p₂ q₂)
  | .ite _ _ _, .inl () | .whileLoop _ _, .inl () => .inl ()
  | .ite _ p₁ _, .inr (.inl q₁) => .inr (.inl (detLocFun p₁ q₁))
  | .ite _ _ p₂, .inr (.inr q₂) => .inr (.inr (detLocFun p₂ q₂))
  | .whileLoop _ b, .inr q => .inr (detLocFun b q)

private lemma detLocFun_entry : (d : RegProg σ k αΓ Γ) →
    d.entry.map (detLocFun d) = d.toNRegProg.entry
  | .skip | .act _ | .ite _ _ _ | .whileLoop _ _ => rfl
  | .seq p₁ p₂ => by
    dsimp only [RegProg.entry, RegProg.toNRegProg, entry]
    rw [← detLocFun_entry p₁, ← detLocFun_entry p₂]; cases p₁.entry <;> cases p₂.entry <;> rfl

private lemma detLocFun_stepLocSet : (d : RegProg σ k αΓ Γ) → ∀ loc r a w,
    d.toNRegProg.stepLocSet (detLocFun d loc) r a w =
      {((d.stepLoc loc r a w).1.map (detLocFun d), (d.stepLoc loc r a w).2)}
  | .skip, q, _, _, _ => Empty.elim q | .act _, (), _, _, _ => rfl
  | .seq p₁ p₂, .inl q₁, r, a, w => by
    dsimp only [RegProg.toNRegProg, detLocFun, stepLocSet, RegProg.stepLoc]
    rw [detLocFun_stepLocSet p₁, Set.image_singleton, ← detLocFun_entry p₂]
    cases (p₁.stepLoc q₁ r a w).1 <;> cases p₂.entry <;> rfl
  | .seq _ p₂, .inr q₂, r, a, w => by
    dsimp only [RegProg.toNRegProg, detLocFun, stepLocSet, RegProg.stepLoc]
    rw [detLocFun_stepLocSet p₂, Set.image_singleton]; cases (p₂.stepLoc q₂ r a w).1 <;> rfl
  | .ite c p₁ p₂, .inl (), r, a, w => by
    dsimp only [RegProg.toNRegProg, detLocFun, stepLocSet, RegProg.stepLoc]
    rw [← detLocFun_entry p₁, ← detLocFun_entry p₂]
    split_ifs <;> cases p₁.entry <;> cases p₂.entry <;> rfl
  | .ite _ p₁ _, .inr (.inl q₁), r, a, w => by
    dsimp only [RegProg.toNRegProg, detLocFun, stepLocSet, RegProg.stepLoc]
    rw [detLocFun_stepLocSet p₁, Set.image_singleton]; cases (p₁.stepLoc q₁ r a w).1 <;> rfl
  | .ite _ _ p₂, .inr (.inr q₂), r, a, w => by
    dsimp only [RegProg.toNRegProg, detLocFun, stepLocSet, RegProg.stepLoc]
    rw [detLocFun_stepLocSet p₂, Set.image_singleton]; cases (p₂.stepLoc q₂ r a w).1 <;> rfl
  | .whileLoop c b, .inl (), r, a, w => by
    dsimp only [RegProg.toNRegProg, detLocFun, stepLocSet, RegProg.stepLoc]
    rw [← detLocFun_entry b]; split_ifs <;> cases b.entry <;> rfl
  | .whileLoop _ b, .inr q, r, a, w => by
    dsimp only [RegProg.toNRegProg, detLocFun, stepLocSet, RegProg.stepLoc]
    rw [detLocFun_stepLocSet b, Set.image_singleton]; cases (b.stepLoc q r a w).1 <;> rfl

private lemma stepLocSet_ofDet_subsingleton : (d : RegProg σ k αΓ Γ) → ∀ loc r a w,
    (d.toNRegProg.stepLocSet loc r a w).Subsingleton
  | .skip, q, _, _, _ => Empty.elim q | .act _, (), _, _, _ => Set.subsingleton_singleton
  | .seq p₁ _, .inl q₁, r, a, w => (stepLocSet_ofDet_subsingleton p₁ q₁ r a w).image _
  | .seq _ p₂, .inr q₂, r, a, w => (stepLocSet_ofDet_subsingleton p₂ q₂ r a w).image _
  | .ite _ _ _, .inl (), _, _, _ | .whileLoop _ _, .inl (), _, _, _ => Set.subsingleton_singleton
  | .ite _ p₁ _, .inr (.inl q₁), r, a, w => (stepLocSet_ofDet_subsingleton p₁ q₁ r a w).image _
  | .ite _ _ p₂, .inr (.inr q₂), r, a, w => (stepLocSet_ofDet_subsingleton p₂ q₂ r a w).image _
  | .whileLoop _ b, .inr q, r, a, w => (stepLocSet_ofDet_subsingleton b q r a w).image _

/-- Embed any verified deterministic `RegProg.Exec` trace into `NRegProg.ExecBound`. -/
theorem ExecBound.ofDet {d : RegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ : RegState σ k αΓ Γ input} {t bound : ℕ} (he : d.Exec input rs₁ rs₂ t bound) :
    d.toNRegProg.ExecBound input rs₁ rs₂ bound := by
  have h : Relation.ReflTransGen (d.toNRegProg.StepWithin input bound)
      (d.entry.map (detLocFun d), rs₁) (none, rs₂) :=
    Relation.ReflTransGen.lift (fun st : Option d.Loc × RegState σ k αΓ Γ input ↦
        (st.1.map (detLocFun d), st.2))
      (fun _ _ ⟨h1, h2, loc, hloc, hst⟩ ↦ by
        subst hst; exact ⟨h1, h2, detLocFun d loc, _, by dsimp only; rw [hloc]; rfl,
          by rw [detLocFun_stepLocSet]; rfl, rfl⟩) _ _ he.reflTransGen
  rwa [detLocFun_entry] at h

/-- Inversion for `NRegProg.skip`. -/
theorem execAny_skip_iff {input : List αΓ} {rs₁ rs₂ : RegState σ k αΓ Γ input} :
    (NRegProg.skip (σ := σ) (k := k)).ExecAny input rs₁ rs₂ ↔ rs₁ = rs₂ :=
  ⟨stepAny_none_eq, fun h ↦ h ▸ .refl⟩

/-- Inversion for `NRegProg.abort`: never terminates. -/
theorem execAny_abort_false {input : List αΓ} {rs₁ rs₂ : RegState σ k αΓ Γ input} :
    ¬ (NRegProg.abort (σ := σ) (k := k)).ExecAny input rs₁ rs₂ := fun h ↦ by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => cases congrArg Prod.fst heq
  | inr hstep => rcases hstep with ⟨_, ⟨_, _, _, hres, _⟩, _⟩; exact hres

/-- Inversion for `NRegProg.act`. -/
theorem execAny_act_iff {f : RegTapeAction σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ : RegState σ k αΓ Γ input} :
    (NRegProg.act f).ExecAny input rs₁ rs₂ ↔
      rs₂ = ((f rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i))).1,
        rs₁.2.apply (f.toTapeAction rs₁.1)) := by
  constructor
  · intro h; cases Relation.ReflTransGen.cases_head h with
    | inl heq => cases congrArg Prod.fst heq
    | inr hstep =>
      rcases hstep with ⟨_, ⟨loc, res, _, hres, rfl⟩, hrest⟩; cases loc
      rcases Set.mem_singleton_iff.mp hres with rfl; exact (stepAny_none_eq hrest).symm
  · rintro rfl; exact .single ⟨(), _, rfl, rfl, rfl⟩

/-- Inversion for `NRegProg.ndBranch`. -/
theorem execAny_ndBranch_iff {p₁ p₂ : NRegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ : RegState σ k αΓ Γ input} :
    (p₁.ndBranch p₂).ExecAny input rs₁ rs₂ ↔
      p₁.ExecAny input rs₁ rs₂ ∨ p₂.ExecAny input rs₁ rs₂ := by
  constructor
  · intro h; cases Relation.ReflTransGen.cases_head h with
    | inl heq => cases congrArg Prod.fst heq
    | inr hstep =>
      rcases hstep with ⟨_, ⟨loc, res, hloc, hres, rfl⟩, hrest⟩; cases hloc
      rcases hres with rfl | rfl <;>
        (simp only [TapeAction.noop_apply] at hrest; rw [stepAny_noop_eq] at hrest)
      · exact Or.inl (execAny_of_emb (p := p₁.ndBranch p₂) (q := p₁) (Sum.inr ∘ Sum.inl)
          (fun _ _ _ _ _ ⟨t', ht', heq⟩ ↦ ⟨t', ht', heq.symm⟩) hrest)
      · exact Or.inr (execAny_of_emb (p := p₁.ndBranch p₂) (q := p₂) (Sum.inr ∘ Sum.inr)
          (fun _ _ _ _ _ ⟨t', ht', heq⟩ ↦ ⟨t', ht', heq.symm⟩) hrest)
  · rintro (h₁ | h₂)
    · exact .head (stepAny_noop (p := p₁.ndBranch p₂) (Or.inl rfl))
        (execAny_map_none (q := p₁.ndBranch p₂) (Sum.inr ∘ Sum.inl)
          (fun _ _ _ _ t ht ↦ ⟨t, ht, rfl⟩) h₁)
    · exact .head (stepAny_noop (p := p₁.ndBranch p₂) (Or.inr rfl))
        (execAny_map_none (q := p₁.ndBranch p₂) (Sum.inr ∘ Sum.inr)
          (fun _ _ _ _ t ht ↦ ⟨t, ht, rfl⟩) h₂)

/-- Inversion for `NRegProg.seq`. -/
theorem execAny_seq_iff {p₁ p₂ : NRegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₃ : RegState σ k αΓ Γ input} :
    (p₁.seq p₂).ExecAny input rs₁ rs₃ ↔
      ∃ rs₂, p₁.ExecAny input rs₁ rs₂ ∧ p₂.ExecAny input rs₂ rs₃ := by
  have he : (p₁.seq p₂).entry = optEmb Sum.inl (p₂.entry.map Sum.inr) p₁.entry := by
    dsimp only [entry, optEmb]; cases p₁.entry <;> rfl
  constructor
  · intro h; rcases Relation.reflTransGen_iff_exists_reachesExact.mp h with ⟨n, hn⟩; rw [he] at hn
    rcases reachesExact_split (p := p₁.seq p₂) (q := p₁) Sum.inl (p₂.entry.map Sum.inr)
        (fun _ _ _ _ _ ⟨t', ht', heq⟩ ↦ ⟨t', ht', heq.symm.trans (by
          rcases t' with ⟨(_ | _), _⟩ <;> rfl)⟩)
        n p₁.entry rs₁ rs₃ hn with ⟨_, _, rs₂, hr₁, hr₂⟩
    exact ⟨rs₂, hr₁, execAny_of_emb (p := p₁.seq p₂) (q := p₂) Sum.inr
      (fun _ _ _ _ _ ⟨t', ht', heq⟩ ↦ ⟨t', ht', heq.symm⟩)
      (Relation.reflTransGen_iff_exists_reachesExact.mpr ⟨_, hr₂⟩)⟩
  · rintro ⟨rs₂, h₁, h₂⟩; rw [ExecAny, he]
    exact (execAny_map (q := p₁.seq p₂) Sum.inl (p₂.entry.map Sum.inr)
      (fun _ _ _ _ t ht ↦ ⟨t, ht, by rcases t with ⟨(_ | _), _⟩ <;> rfl⟩) h₁).trans
      (execAny_map_none (q := p₁.seq p₂) Sum.inr (fun _ _ _ _ t ht ↦ ⟨t, ht, rfl⟩) h₂)

/-- Inversion for `NRegProg.ite`. -/
theorem execAny_ite_iff {cond : RegTapeTest σ k αΓ Γ} {p₁ p₂ : NRegProg σ k αΓ Γ}
    {input : List αΓ} {rs₁ rs₂ : RegState σ k αΓ Γ input} :
    (NRegProg.ite cond p₁ p₂).ExecAny input rs₁ rs₂ ↔
      if cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) then
        p₁.ExecAny input rs₁ rs₂
      else p₂.ExecAny input rs₁ rs₂ := by
  have hstep : ∀ (q : NRegProg σ k αΓ Γ) (emb : q.Loc → (NRegProg.ite cond p₁ p₂).Loc),
      (∀ loc r a w t, t ∈ (NRegProg.ite cond p₁ p₂).stepLocSet (emb loc) r a w →
        ∃ t' ∈ q.stepLocSet loc r a w, t = (t'.1.map emb, t'.2)) →
      (∀ loc r a w t, t ∈ q.stepLocSet loc r a w →
        (t.1.map emb, t.2) ∈ (NRegProg.ite cond p₁ p₂).stepLocSet (emb loc) r a w) →
      ((if cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) then
          p₁.entry.map (Sum.inr ∘ Sum.inl) else p₂.entry.map (Sum.inr ∘ Sum.inr)) :
          Option (NRegProg.ite cond p₁ p₂).Loc) =
        q.entry.map emb →
      ((NRegProg.ite cond p₁ p₂).ExecAny input rs₁ rs₂ ↔ q.ExecAny input rs₁ rs₂) :=
    fun q emb hinv hfwd hbr ↦ ⟨fun h ↦ by
      cases Relation.ReflTransGen.cases_head h with
      | inl heq => cases congrArg Prod.fst heq
      | inr hs =>
        rcases hs with ⟨_, ⟨loc, res, hloc, hres, rfl⟩, hrest⟩; cases hloc
        rcases Set.mem_singleton_iff.mp hres with rfl
        simp only [TapeAction.noop_apply] at hrest; rw [stepAny_noop_eq] at hrest
        have hrest' : Relation.ReflTransGen ((NRegProg.ite cond p₁ p₂).StepAny input)
            (q.entry.map emb, rs₁) (none, rs₂) := by
          convert hrest using 2
          exact hbr.symm
        exact execAny_of_emb emb hinv hrest',
      fun hq ↦ .head (stepAny_noop (p := NRegProg.ite cond p₁ p₂) (loc := Sum.inl ()) (by
          simp only [stepLocSet, Set.mem_singleton_iff]
          exact Prod.ext hbr.symm rfl))
        (execAny_map_none emb hfwd hq)⟩
  cases hc : cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i))
  · simpa [hc] using hstep p₂ (Sum.inr ∘ Sum.inr)
      (fun _ _ _ _ _ ⟨t', ht', heq⟩ ↦ ⟨t', ht', heq.symm⟩)
      (fun _ _ _ _ t ht ↦ ⟨t, ht, rfl⟩) (by simp only [hc, Bool.false_eq_true, ↓reduceIte])
  · simpa [hc] using hstep p₁ (Sum.inr ∘ Sum.inl)
      (fun _ _ _ _ _ ⟨t', ht', heq⟩ ↦ ⟨t', ht', heq.symm⟩)
      (fun _ _ _ _ t ht ↦ ⟨t, ht, rfl⟩) (by simp only [hc, ↓reduceIte])

/-- Induction principle for `NRegProg.whileLoop` under `ExecAny`. -/
theorem execAny_whileLoop_ind {cond : RegTapeTest σ k αΓ Γ} {body : NRegProg σ k αΓ Γ}
    {input : List αΓ} {P : RegState σ k αΓ Γ input → RegState σ k αΓ Γ input → Prop}
    (hfalse : ∀ rs, cond rs.1 (input[rs.2.inPos]?) (fun i ↦ rs.2.work i (rs.2.workPos i)) = false →
      P rs rs)
    (htrue : ∀ rs₁ rs₂ rs₃,
      cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) = true →
      body.ExecAny input rs₁ rs₂ → (NRegProg.whileLoop cond body).ExecAny input rs₂ rs₃ →
      P rs₂ rs₃ → P rs₁ rs₃) :
    ∀ {rs₁ rs₂}, (NRegProg.whileLoop cond body).ExecAny input rs₁ rs₂ → P rs₁ rs₂ := by
  intro rs₁ rs₂ h; rcases Relation.reflTransGen_iff_exists_reachesExact.mp h with ⟨n, hn⟩; clear h
  induction n using Nat.strong_induction_on generalizing rs₁ with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [Relation.reachesExact_zero, entry, Prod.mk.injEq, reduceCtorEq, false_and] at hn
    | succ n =>
      rcases hn with ⟨_, ⟨loc, res, hloc, hres, rfl⟩, hrest⟩; cases hloc
      rcases Set.mem_singleton_iff.mp hres with rfl
      simp only [TapeAction.noop_apply] at hrest; rw [stepAny_noop_eq] at hrest
      cases hc : cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i))
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrest
        exact (stepAny_none_eq (Relation.reflTransGen_iff_exists_reachesExact.mpr ⟨n, hrest⟩)) ▸
          hfalse rs₁ hc
      · simp only [hc, ↓reduceIte] at hrest
        have hrest' : Relation.ReachesExact ((NRegProg.whileLoop cond body).StepAny input) n
            (optEmb Sum.inr (some (Sum.inl ())) body.entry, rs₁) (none, rs₂) := by
          cases hb : body.entry <;> simpa [optEmb, hb] using hrest
        rcases reachesExact_split (p := NRegProg.whileLoop cond body) (q := body) Sum.inr
            (some (Sum.inl ())) (fun _ _ _ _ _ ⟨t', ht', heq⟩ ↦ ⟨t', ht', heq.symm.trans (by
              rcases t' with ⟨(_ | _), _⟩ <;> rfl)⟩)
            n body.entry rs₁ rs₂ hrest' with
          ⟨m, hm, rs', hbody, hloop⟩
        exact htrue rs₁ rs' rs₂ hc hbody
          (Relation.reflTransGen_iff_exists_reachesExact.mpr ⟨_, hloop⟩)
          (ih (n - m) (by omega) hloop)

/-- One-step case inversion for `NRegProg.whileLoop` under `ExecAny`. -/
theorem execAny_whileLoop_cases {cond : RegTapeTest σ k αΓ Γ} {body : NRegProg σ k αΓ Γ}
    {input : List αΓ} {rs₁ rs₂ : RegState σ k αΓ Γ input}
    (h : (NRegProg.whileLoop cond body).ExecAny input rs₁ rs₂) :
    (cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) = false ∧
      rs₁ = rs₂) ∨
    (cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) = true ∧
      ∃ rs', body.ExecAny input rs₁ rs' ∧ (NRegProg.whileLoop cond body).ExecAny input rs' rs₂) :=
  execAny_whileLoop_ind
    (P := fun a b ↦
      (cond a.1 (input[a.2.inPos]?) (fun i ↦ a.2.work i (a.2.workPos i)) = false ∧ a = b) ∨
      (cond a.1 (input[a.2.inPos]?) (fun i ↦ a.2.work i (a.2.workPos i)) = true ∧
        ∃ rs', body.ExecAny input a rs' ∧ (NRegProg.whileLoop cond body).ExecAny input rs' b))
    (fun _ hc ↦ Or.inl ⟨hc, rfl⟩) (fun _ rs' _ hc hb hl _ ↦ Or.inr ⟨hc, rs', hb, hl⟩) h

/-- Any terminating `ExecAny` run of a deterministic `d.toNRegProg` agrees with `d.Exec`. -/
theorem execAny_ofDet_unique {d : RegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ rs' : RegState σ k αΓ Γ input} {t bound : ℕ}
    (hd : d.Exec input rs₁ rs₂ t bound) (ha : d.toNRegProg.ExecAny input rs₁ rs') : rs' = rs₂ := by
  have hdet : ∀ st st₁ st₂, d.toNRegProg.StepAny input st st₁ →
      d.toNRegProg.StepAny input st st₂ → st₁ = st₂ := by
    rintro st _ _ ⟨l₁, r₁, hl₁, hr₁, rfl⟩ ⟨l₂, r₂, hl₂, hr₂, rfl⟩
    have hl : l₁ = l₂ := Option.some.inj (hl₁.symm.trans hl₂); subst hl
    rw [stepLocSet_ofDet_subsingleton d l₁ _ _ _ hr₁ hr₂]
  have huniq : ∀ {st a b}, Relation.ReflTransGen (d.toNRegProg.StepAny input) st (none, a) →
      Relation.ReflTransGen (d.toNRegProg.StepAny input) st (none, b) → a = b := by
    intro st a b h1 h2; induction h1 using Relation.ReflTransGen.head_induction_on with
    | refl => exact stepAny_none_eq h2
    | head hstep _ ih =>
      cases Relation.ReflTransGen.cases_head h2 with
      | inl heq => rcases heq ▸ hstep with ⟨_, _, hl, _, _⟩; cases hl
      | inr hs => rcases hs with ⟨_, hs', hr'⟩; exact ih ((hdet _ _ _ hstep hs') ▸ hr')
  exact huniq ha (ExecBound.ofDet hd).toExecAny

/-- Transfer an accepting `NRegProg.ExecBound` trace to `MultiTapeTM.AcceptsInSpace`. -/
theorem ExecBound.acceptsInSpace [Fintype σ] [DecidableEq σ] {p : NRegProg σ k αΓ Γ} {r₀ : σ}
    {acceptCond : RegTapeTest σ k αΓ Γ} {input : List αΓ}
    {s : TapeState k αΓ Γ input} {r : σ} {bound : ℕ} (hs : s.UsesSpace bound)
    (he : p.ExecBound input (r₀, ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩) (r, s) bound)
    (hacc : acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i)) = true) :
    (p.toMultiTapeTM r₀ acceptCond).AcceptsInSpace bound input := by
  let M := p.toMultiTapeTM r₀ acceptCond
  let toCfg : Option p.Loc × RegState σ k αΓ Γ input → M.Cfg input :=
    fun st ↦ ⟨.inl (st.1, st.2.1), st.2.2.inPos, st.2.2.inPos_le, st.2.2.work, st.2.2.workPos⟩
  have hrun : Relation.ReflTransGen (M.StepWithinSpace input bound) (M.initCfg input)
      (toCfg (none, r, s)) :=
    Relation.ReflTransGen.lift toCfg (fun _ _ ⟨h1, h2, loc, res, hloc, hres, hst⟩ ↦ by
      subst hst; exact ⟨h1, h2, by rintro ⟨⟩, by rintro ⟨⟩, _, _, _,
        by change _ ∈ M.transSet _ _ _; dsimp only [M, toMultiTapeTM, toCfg]
           rw [hloc]; exact ⟨res, hres, rfl⟩, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩) _ _ he
  refine ⟨⟨.inr true, s.inPos, s.inPos_le, s.work, s.workPos⟩, hrun.tail ?_, rfl⟩
  exact ⟨hs, hs, by rintro ⟨⟩, by rintro ⟨⟩, fun i ↦ s.work i (s.workPos i), .stay, fun _ ↦ .stay,
    by change _ ∈ M.transSet _ _ _; dsimp only [M, toMultiTapeTM, toCfg]; rw [hacc]; rfl,
    by simp [toCfg], fun _ ↦ by simp [toCfg], fun _ ↦ by simp [toCfg]⟩

/-- Unbounded acceptance of `p.toMultiTapeTM r₀ acceptCond` implies an accepting `NRegProg.ExecAny`
trace from the initial blank tape state. -/
theorem accepts_imp_execAny [Fintype σ] [DecidableEq σ] {p : NRegProg σ k αΓ Γ} {r₀ : σ}
    {acceptCond : RegTapeTest σ k αΓ Γ} {input : List αΓ}
    (hacc : (p.toMultiTapeTM r₀ acceptCond).Accepts input) :
    ∃ (r : σ) (s : TapeState k αΓ Γ input),
      p.ExecAny input (r₀, ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩) (r, s) ∧
      acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i)) = true := by
  let M := p.toMultiTapeTM r₀ acceptCond
  let s₀ : TapeState k αΓ Γ input := ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
  let Inv : M.Cfg input → Prop := fun c ↦ match c.q with
    | .inl (loc, r) => Relation.ReflTransGen (p.StepAny input) (p.entry, r₀, s₀)
        (loc, r, ⟨c.inPos, c.inPos_le, c.work, c.workPos⟩)
    | .inr true => ∃ (r : σ) (s : TapeState k αΓ Γ input), p.ExecAny input (r₀, s₀) (r, s) ∧
        acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i)) = true
    | .inr false => True
  have hinv : ∀ c, Relation.ReflTransGen (M.Step input) (M.initCfg input) c → Inv c := fun c hr ↦ by
    induction hr with
    | refl => exact .refl
    | @tail c₁ c₂ _ hstep ih =>
      rcases hstep with ⟨_, _, w', dIn, dW, htr, hin, hpos, hw⟩
      rcases hq₁ : c₁.q with ⟨loc | loc, r⟩ | b
      · rw [hq₁] at htr; have hq₂ : c₂.q = .inr (acceptCond r (input[c₁.inPos]?)
            (fun i ↦ c₁.work i (c₁.workPos i))) := congrArg Prod.fst (Set.mem_singleton_iff.mp htr)
        dsimp only [Inv]; rw [hq₂]
        cases hb : acceptCond r (input[c₁.inPos]?) (fun i ↦ c₁.work i (c₁.workPos i)) with
        | false => trivial
        | true => exact ⟨r, ⟨c₁.inPos, c₁.inPos_le, c₁.work, c₁.workPos⟩,
            by dsimp only [Inv] at ih; rw [hq₁] at ih; exact ih, hb⟩
      · rw [hq₁] at htr; rcases htr with ⟨res, hres, heq⟩
        have hq₂ : c₂.q = .inl (res.1, res.2.1) := (congrArg Prod.fst heq).symm
        have hw' : w' = res.2.2.1 := (congrArg (fun x ↦ x.2.1) heq).symm
        have hdin' : dIn = res.2.2.2.1 := (congrArg (fun x ↦ x.2.2.1) heq).symm
        have hdw' : dW = res.2.2.2.2 := (congrArg (fun x ↦ x.2.2.2) heq).symm
        have ih' : Relation.ReflTransGen (p.StepAny input) (p.entry, r₀, s₀)
            (some loc, r, ⟨c₁.inPos, c₁.inPos_le, c₁.work, c₁.workPos⟩) := by
          dsimp only [Inv] at ih; rw [hq₁] at ih; exact ih
        dsimp only [Inv]; rw [hq₂]
        refine ih'.tail ⟨loc, res, rfl, hres, Prod.ext rfl (Prod.ext rfl ?_)⟩
        exact TapeState.ext (by dsimp only; rw [hin, hdin'])
          (funext fun i ↦ by dsimp only; rw [hw i, hw'])
          (funext fun i ↦ by dsimp only; rw [hpos i, hdw'])
      · rw [hq₁] at htr; exact False.elim htr
  rcases hacc with ⟨c, hr, ha⟩; have hc := hinv c hr; dsimp only [Inv] at hc
  rw [show c.q = .inr true from ha] at hc; exact hc

end NRegProg

/-- Non-vacuity witness exercising both `exists_nondet_spaceTM_compress` and `NRegProg`. -/
private theorem witness_nondetSpaceCompression :
    ∃ M' : SpaceTM Bool, M'.AcceptsInSpace 0 [true] ∧ M'.Accepts [true] ∧ ¬ M'.Accepts [false] := by
  let f : RegTapeAction Bool 1 Bool Bool :=
    fun _ a w ↦ (match a with | some true => true | _ => false, w, .stay, fun _ ↦ .stay)
  let p : NRegProg Bool 1 Bool Bool := .ndBranch .abort (.act f)
  let M := p.toMultiTapeTM false fun r _ _ ↦ r
  rcases exists_nondet_spaceTM_compress M 2 1 with ⟨M', _, hfwd, hbwd⟩
  let s₀ : TapeState 1 Bool Bool [true] := ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
  have hs₀ : s₀.UsesSpace 0 := fun _ ↦ ⟨by simp [s₀], fun _ _ ↦ rfl⟩
  have hact := NRegProg.ExecBound.act (f := f) (r := false) hs₀ (fun _ ↦
    ⟨by simp [TapeState.apply_workPos, f, s₀], fun _ _ ↦ by simp [TapeState.apply_work, f, s₀]⟩)
  have haccM : M.AcceptsInSpace (2 * 0 + 1) [true] :=
    (NRegProg.ExecBound.ndBranch_right hs₀ hact).mono (Nat.zero_le 1) |>.acceptsInSpace
      (fun _ ↦ ⟨by simp [TapeState.apply_workPos, f, s₀],
        fun _ _ ↦ by simp [TapeState.apply_work, f, s₀]⟩) rfl
  have haccM' : M'.AcceptsInSpace 0 [true] := (hfwd 0 [true]).1 haccM
  refine ⟨M', haccM', SpaceTM.accepts_iff.mpr (by
      rcases SpaceTM.acceptsInSpace_iff.mp haccM' with ⟨c, hr, ha⟩
      exact ⟨c, Relation.ReflTransGen.lift id
        (fun _ _ h ↦ (SpaceTM.stepWithinSpace_iff.mp h).2.2) _ _ hr, ha⟩), fun hF ↦ ?_⟩
  rcases NRegProg.accepts_imp_execAny ((hbwd [false]).1 hF) with ⟨r, s, hex, hcond⟩
  rcases NRegProg.execAny_ndBranch_iff.mp hex with hab | ha
  · exact NRegProg.execAny_abort_false hab
  · rcases Prod.mk.inj (NRegProg.execAny_act_iff.mp ha) with ⟨rfl, _⟩; simp [f] at hcond

end PaperLib.Computability.SchaeferHolantKernel
