module

public import PaperLib.Computability.Complexity.SpaceComplexity
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigStepVerifier
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigTapeEncoding
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.NondetRegProg

import PaperLib.Computability.Complexity.MiddleStep
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigSpaceSetup
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigWordSubroutines
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nondeterministic Tape Primitives and `ExecSpec` for Immerman–Szelepcsényi

Formalization under standard Lean axioms of the control-flag register (`ImmFlags`, `ImmReg`),
unified forward/backward nondeterministic execution specification (`ExecSpec`), value-indexed
configuration-word tape invariants (`HasVal`, `ImmInv`, `PreservesBelow`), invariant-preserving
deterministic subroutine wrappers (`immCopy`, `immEq`, `immInc`, `immCheckStep`, `immIsAccept`),
and the nondeterministic configuration-word guesser (`guessCfgWord`, `execSpec_guessVal`) used to
implement the Turing-machine-level Immerman–Szelepcsényi theorem.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.ImmFlags`,
  `PaperLib.Computability.SchaeferHolantKernel.ImmReg`: finite control flags and combined register.
- `PaperLib.Computability.SchaeferHolantKernel.ExecSpec`: unified forward/backward specification
  combinator for nondeterministic register programs.
- `PaperLib.Computability.SchaeferHolantKernel.HasVal`,
  `PaperLib.Computability.SchaeferHolantKernel.ImmInv`,
  `PaperLib.Computability.SchaeferHolantKernel.PreservesBelow`: value-indexed tape invariants.
- `PaperLib.Computability.SchaeferHolantKernel.guessCfgWord`: nondeterministic configuration-word
  guesser.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.ExecSpec.whileLoop`: bounded loop induction rule.
- `PaperLib.Computability.SchaeferHolantKernel.immCopy`,
  `PaperLib.Computability.SchaeferHolantKernel.immEq`,
  `PaperLib.Computability.SchaeferHolantKernel.immInc`,
  `PaperLib.Computability.SchaeferHolantKernel.immCheckStep`,
  `PaperLib.Computability.SchaeferHolantKernel.immIsAccept`: invariant-preserving tape operations.
- `PaperLib.Computability.SchaeferHolantKernel.execSpec_guessVal`: forward/backward correctness of
  `guessCfgWord`.

## References

- N. Immerman, *Nondeterministic space is closed under complementation*, SIAM J. Comput. **17**
  (1988), 935–938, doi:10.1137/0217058.
- R. Szelepcsényi, *The method of forced enumeration for nondeterministic automata*, Acta Inform.
  **26** (1988), 279–284, doi:10.1007/BF00299636.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: Control Flags, Register Lifting, and Monadic `ExecSpec` -/

/-- Six finite-control Boolean flags coordinating Immerman–Szelepcsényi inductive counting. -/
@[ext] structure ImmFlags : Type where
  /-- True while no hit vertex has been counted in the current outer phase. -/
  firstHit : Bool
  /-- True when the current target vertex `v` is reachable from some verified vertex `u`. -/
  hit : Bool
  /-- True while no verified vertex `u` has been counted in the current inner scan. -/
  firstSeen : Bool
  /-- Loop-termination flag for the inner candidate vertex `u` scan. -/
  uDone : Bool
  /-- Loop-termination flag for the outer target vertex `v` scan. -/
  vDone : Bool
  /-- Loop-termination flag for the inductive depth `d` loop. -/
  dDone : Bool
  deriving DecidableEq

/-- Initial values of the six Immerman–Szelepcsényi control flags. -/
@[expose] def ImmFlags.init : ImmFlags := ⟨true, false, true, false, false, false⟩

/-- Finiteness of `ImmFlags`. -/
instance instFintypeImmFlags : Fintype ImmFlags :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Bool × Bool)
    ⟨fun t ↦ ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩,
     fun f ↦ (f.firstHit, f.hit, f.firstSeen, f.uDone, f.vDone, f.dDone),
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Combined finite-control register for the Immerman–Szelepcsényi machine. -/
abbrev ImmReg (M : SpaceTM Bool) (Q : Type) : Type := (CfgReg M × Q) × ImmFlags

section LiftAndExecSpec

universe u v

variable {σ σ₁ σ₂ : Type} {αΓ : Type u} {Γ : Type v} {k : ℕ}

/-- Lift a deterministic register program over `σ₁` to `σ₁ × σ₂`, preserving the right component. -/
@[expose] def liftRegLeft : RegProg σ₁ k αΓ Γ → RegProg (σ₁ × σ₂) k αΓ Γ
  | .skip => .skip
  | .act f => .act fun rq a w ↦ let res := f rq.1 a w; ((res.1, rq.2), res.2)
  | .seq p₁ p₂ => .seq (liftRegLeft p₁) (liftRegLeft p₂)
  | .ite c p₁ p₂ => .ite (fun rq a w ↦ c rq.1 a w) (liftRegLeft p₁) (liftRegLeft p₂)
  | .whileLoop c b => .whileLoop (fun rq a w ↦ c rq.1 a w) (liftRegLeft b)

private def liftRegLeftLoc : (p : RegProg σ₁ k αΓ Γ) → p.Loc → (liftRegLeft (σ₂ := σ₂) p).Loc
  | .skip, l | .act _, l => l
  | .seq p₁ _, .inl l => .inl (liftRegLeftLoc p₁ l)
  | .seq _ p₂, .inr l => .inr (liftRegLeftLoc p₂ l)
  | .ite _ _ _, .inl u | .whileLoop _ _, .inl u => .inl u
  | .ite _ p₁ _, .inr (.inl l) => .inr (.inl (liftRegLeftLoc p₁ l))
  | .ite _ _ p₂, .inr (.inr l) => .inr (.inr (liftRegLeftLoc p₂ l))
  | .whileLoop _ b, .inr l => .inr (liftRegLeftLoc b l)

private lemma liftRegLeft_entry (p : RegProg σ₁ k αΓ Γ) :
    (liftRegLeft (σ₂ := σ₂) p).entry = p.entry.map (liftRegLeftLoc p) := by
  induction p with
  | seq p₁ p₂ ih₁ ih₂ =>
    simp only [liftRegLeft, RegProg.entry_seq, ih₁, ih₂]
    cases p₁.entry with | none => cases p₂.entry <;> rfl | some _ => rfl
  | _ => rfl

private lemma liftRegLeft_stepLoc (p : RegProg σ₁ k αΓ Γ) (loc : p.Loc) (r : σ₁) (q : σ₂)
    (a : Option αΓ) (w : Fin k → Option Γ) :
    (liftRegLeft (σ₂ := σ₂) p).stepLoc (liftRegLeftLoc p loc) (r, q) a w =
      let res := p.stepLoc loc r a w; (res.1.map (liftRegLeftLoc p), (res.2.1, q), res.2.2) := by
  induction p generalizing r with
  | skip => cases loc
  | act _ => rfl
  | seq p₁ p₂ ih₁ ih₂ =>
    cases loc with
    | inl l₁ =>
      simp only [liftRegLeft, liftRegLeftLoc, RegProg.stepLoc_seq_inl, ih₁, liftRegLeft_entry]
      cases (p₁.stepLoc l₁ r a w).1 with | none => cases p₂.entry <;> rfl | some _ => rfl
    | inr l₂ =>
      simp only [liftRegLeft, liftRegLeftLoc, RegProg.stepLoc_seq_inr, ih₂]
      cases (p₂.stepLoc l₂ r a w).1 <;> rfl
  | ite c p₁ p₂ ih₁ ih₂ =>
    rcases loc with u | (l₁ | l₂)
    · cases u; simp only [liftRegLeft, liftRegLeftLoc, RegProg.stepLoc_ite_inl, liftRegLeft_entry]
      cases c r a w <;> [cases p₂.entry <;> rfl; cases p₁.entry <;> rfl]
    · simp only [liftRegLeft, liftRegLeftLoc, RegProg.stepLoc_ite_inr_inl, ih₁]
      cases (p₁.stepLoc l₁ r a w).1 <;> rfl
    · simp only [liftRegLeft, liftRegLeftLoc, RegProg.stepLoc_ite_inr_inr, ih₂]
      cases (p₂.stepLoc l₂ r a w).1 <;> rfl
  | whileLoop c b ih =>
    rcases loc with u | l
    · cases u
      simp only [liftRegLeft, liftRegLeftLoc, RegProg.stepLoc_whileLoop_inl, liftRegLeft_entry]
      cases c r a w <;> [rfl; cases b.entry <;> rfl]
    · simp only [liftRegLeft, liftRegLeftLoc, RegProg.stepLoc_whileLoop_inr, ih]
      cases (b.stepLoc l r a w).1 <;> rfl

/-- Execution specification for `liftRegLeft`. -/
theorem exec_liftRegLeft {p : RegProg σ₁ k αΓ Γ} {input : List αΓ} {r₁ r₂ : σ₁} {q : σ₂}
    {s₁ s₂ : TapeState k αΓ Γ input} {steps bound : ℕ}
    (he : p.Exec input (r₁, s₁) (r₂, s₂) steps bound) :
    (liftRegLeft (σ₂ := σ₂) p).Exec input ((r₁, q), s₁) ((r₂, q), s₂) steps bound := by
  rw [RegProg.exec_def] at he ⊢; rw [liftRegLeft_entry]
  refine Relation.ReachesExact.map (R' := (liftRegLeft (σ₂ := σ₂) p).StepWithin input bound)
    (fun st ↦ (st.1.map (liftRegLeftLoc p), (st.2.1, q), st.2.2))
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ ?_) he
  rcases h with ⟨h1, h2, loc, hloc, hst⟩
  refine ⟨h1, h2, liftRegLeftLoc p loc, by dsimp only at hloc ⊢; rw [hloc]; rfl, ?_⟩
  dsimp only at hst ⊢; rcases Prod.mk.inj hst with ⟨rfl, hst2⟩
  rcases Prod.mk.inj hst2 with ⟨rfl, rfl⟩; simp only [liftRegLeft_stepLoc]

/-- Unified forward (existence within `bound`) and backward (soundness over all runs) spec. -/
@[expose] def ExecSpec (fwd : Bool) (p : NRegProg σ k αΓ Γ) (input : List αΓ) (bound : ℕ)
    (rs : RegState σ k αΓ Γ input) (Post : RegState σ k αΓ Γ input → Prop) : Prop :=
  if fwd then ∃ rs', p.ExecBound input rs rs' bound ∧ Post rs'
  else ∀ rs', p.ExecAny input rs rs' → Post rs'

/-- `ExecSpec` rule for `NRegProg.skip`. -/
lemma ExecSpec.skip {fwd : Bool} {input : List αΓ} {bound : ℕ}
    {rs : RegState σ k αΓ Γ input} {Post : RegState σ k αΓ Γ input → Prop} (h : Post rs) :
    ExecSpec fwd (NRegProg.skip (σ := σ) (k := k) (αΓ := αΓ) (Γ := Γ)) input bound rs Post := by
  cases fwd
  · intro rs' ha; rwa [NRegProg.execAny_skip_iff.mp ha] at h
  · exact ⟨rs, NRegProg.ExecBound.skip, h⟩

/-- Sequential composition rule for `ExecSpec`. -/
lemma ExecSpec.seq {fwd : Bool} {p₁ p₂ : NRegProg σ k αΓ Γ} {input : List αΓ} {bound : ℕ}
    {rs : RegState σ k αΓ Γ input} {Mid Post : RegState σ k αΓ Γ input → Prop}
    (h₁ : ExecSpec fwd p₁ input bound rs Mid)
    (h₂ : ∀ rs₁, Mid rs₁ → ExecSpec fwd p₂ input bound rs₁ Post) :
    ExecSpec fwd (p₁.seq p₂) input bound rs Post := by
  cases fwd
  · intro rs₂ ha; rcases NRegProg.execAny_seq_iff.mp ha with ⟨rs₁, ha₁, ha₂⟩
    exact h₂ rs₁ (h₁ rs₁ ha₁) rs₂ ha₂
  · rcases h₁ with ⟨rs₁, he₁, hm⟩; rcases h₂ rs₁ hm with ⟨rs₂, he₂, hp⟩
    exact ⟨rs₂, he₁.seq he₂, hp⟩

/-- Conditional branching rule for `ExecSpec`. -/
lemma ExecSpec.ite {fwd : Bool} {c : RegTapeTest σ k αΓ Γ} {p₁ p₂ : NRegProg σ k αΓ Γ}
    {input : List αΓ} {bound : ℕ} {rs : RegState σ k αΓ Γ input}
    {Post : RegState σ k αΓ Γ input → Prop} (hsp : rs.2.UsesSpace bound)
    (h₁ : c rs.1 (input[rs.2.inPos]?) (fun i ↦ rs.2.work i (rs.2.workPos i)) = true →
      ExecSpec fwd p₁ input bound rs Post)
    (h₂ : c rs.1 (input[rs.2.inPos]?) (fun i ↦ rs.2.work i (rs.2.workPos i)) = false →
      ExecSpec fwd p₂ input bound rs Post) :
    ExecSpec fwd (.ite c p₁ p₂) input bound rs Post := by
  cases fwd
  · intro rs' ha; rw [NRegProg.execAny_ite_iff] at ha
    cases hc : c rs.1 (input[rs.2.inPos]?) (fun i ↦ rs.2.work i (rs.2.workPos i))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ha; exact h₂ hc rs' ha
    · simp only [hc, ↓reduceIte] at ha; exact h₁ hc rs' ha
  · cases hc : c rs.1 (input[rs.2.inPos]?) (fun i ↦ rs.2.work i (rs.2.workPos i))
    · rcases h₂ hc with ⟨rs', he, hp⟩; exact ⟨rs', NRegProg.ExecBound.ite_false hsp hc he, hp⟩
    · rcases h₁ hc with ⟨rs', he, hp⟩; exact ⟨rs', NRegProg.ExecBound.ite_true hsp hc he, hp⟩

/-- Bounded while-loop induction rule for `ExecSpec`. -/
lemma ExecSpec.whileLoop {fwd : Bool} {c : RegTapeTest σ k αΓ Γ} {body : NRegProg σ k αΓ Γ}
    {input : List αΓ} {bound limit : ℕ} (Inv : ℕ → RegState σ k αΓ Γ input → Prop)
    (hsp : ∀ m ≤ limit, ∀ rs, Inv m rs → rs.2.UsesSpace bound)
    (hcond : ∀ m ≤ limit, ∀ rs, Inv m rs →
      c rs.1 (input[rs.2.inPos]?) (fun i ↦ rs.2.work i (rs.2.workPos i)) = decide (m < limit))
    (hbody : ∀ m < limit, ∀ rs, Inv m rs → ExecSpec fwd body input bound rs (Inv (m + 1)))
    {rs₀ : RegState σ k αΓ Γ input} (h0 : Inv 0 rs₀) :
    ExecSpec fwd (.whileLoop c body) input bound rs₀ (Inv limit) := by
  cases fwd
  · intro rsFin ha
    exact NRegProg.execAny_whileLoop_ind
      (P := fun ra rb ↦ ∀ m ≤ limit, Inv m ra → Inv limit rb)
      (fun ra hfalse m hm hIm ↦ by
        have hc := hcond m hm ra hIm; rw [hfalse] at hc
        obtain rfl : m = limit := by
          have : ¬ (m < limit) := by simpa [decide_eq_false_iff_not] using hc.symm
          omega
        exact hIm)
      (fun ra rm rb htrue hb _ ih m hm hIm ↦ by
        have hc := hcond m hm ra hIm; rw [htrue] at hc
        have hlt : m < limit := by simpa [decide_eq_true_iff] using hc.symm
        exact ih (m + 1) (by omega) (hbody m hlt ra hIm rm hb)) ha 0 (Nat.zero_le _) h0
  · have hrem : ∀ (rem m : ℕ), m + rem = limit → ∀ rs, Inv m rs →
        ∃ rs', (NRegProg.whileLoop c body).ExecBound input rs rs' bound ∧ Inv limit rs' := by
      intro rem; induction rem with
      | zero =>
        intro m hm rs hIm; obtain rfl : m = limit := by omega
        exact ⟨rs, NRegProg.ExecBound.while_false (hsp m le_rfl rs hIm)
          (by rw [hcond m le_rfl rs hIm]; simp), hIm⟩
      | succ rem ih =>
        intro m hm rs hIm; have hlt : m < limit := by omega
        rcases hbody m hlt rs hIm with ⟨rs₁, heb, hI1⟩
        rcases ih (m + 1) (by omega) rs₁ hI1 with ⟨rs', htail, hFin⟩
        exact ⟨rs', NRegProg.ExecBound.while_true (hsp m (by omega) rs hIm)
          (by rw [hcond m (by omega) rs hIm, decide_eq_true hlt]) heb htail, hFin⟩
    exact hrem limit 0 (Nat.zero_add _) rs₀ h0

end LiftAndExecSpec

section ImmPrimitives

variable {M : SpaceTM Bool} {Q : Type} {k : ℕ}

/-- Lift a deterministic `CfgReg M` register program into `NRegProg (ImmReg M Q)`. -/
def liftDet (Q : Type) (p : RegProg (CfgReg M) k Bool (CfgSym M)) :
    NRegProg (ImmReg M Q) k Bool (CfgSym M) :=
  (liftRegLeft (σ₂ := ImmFlags) (liftCfgReg (Q := Q) p)).toNRegProg

/-- Forward bounded execution of `liftDet`. -/
lemma execBound_liftDet {p : RegProg (CfgReg M) k Bool (CfgSym M)} {input : List Bool}
    {r₁ r₂ : CfgReg M} {q : Q} {fl : ImmFlags} {s₁ s₂ : TapeState k Bool (CfgSym M) input}
    {steps bound : ℕ} (he : p.Exec input (r₁, s₁) (r₂, s₂) steps bound) :
    (liftDet Q p).ExecBound input (((r₁, q), fl), s₁) (((r₂, q), fl), s₂) bound :=
  NRegProg.ExecBound.ofDet (exec_liftRegLeft (exec_liftCfgReg he))

/-- Backward deterministic uniqueness of `liftDet`. -/
lemma execAny_liftDet_unique {p : RegProg (CfgReg M) k Bool (CfgSym M)} {input : List Bool}
    {r₁ r₂ : CfgReg M} {q : Q} {fl : ImmFlags} {s₁ s₂ : TapeState k Bool (CfgSym M) input}
    {rs' : RegState (ImmReg M Q) k Bool (CfgSym M) input} {steps bound : ℕ}
    (he : p.Exec input (r₁, s₁) (r₂, s₂) steps bound)
    (ha : (liftDet Q p).ExecAny input (((r₁, q), fl), s₁) rs') : rs' = (((r₂, q), fl), s₂) :=
  NRegProg.execAny_ofDet_unique (exec_liftRegLeft (exec_liftCfgReg he)) ha

/-- Register-only nondeterministic action updating `ImmFlags`. -/
def setFlags (f : CfgReg M → ImmFlags → ImmFlags) :
    NRegProg (ImmReg M Q) k Bool (CfgSym M) :=
  .act fun rq _ w ↦ ((rq.1, f rq.1.1 rq.2), w, .stay, fun _ ↦ .stay)

/-- Guard aborting unless the register predicate `c` holds. -/
def assertFlag (c : ImmReg M Q → Bool) : NRegProg (ImmReg M Q) k Bool (CfgSym M) :=
  .ite (fun rq _ _ ↦ c rq) .skip .abort

/-- Lift a deterministic `RegProg` execution into `ExecSpec` for `liftDet`. -/
lemma ExecSpec.ofDet {fwd : Bool} {d : RegProg (CfgReg M) k Bool (CfgSym M)}
    {input : List Bool} {r₁ r₂ : CfgReg M} {q : Q} {fl : ImmFlags}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} {steps bound : ℕ}
    {Post : RegState (ImmReg M Q) k Bool (CfgSym M) input → Prop}
    (he : d.Exec input (r₁, s₁) (r₂, s₂) steps bound) (hp : Post (((r₂, q), fl), s₂)) :
    ExecSpec fwd (liftDet Q d) input bound (((r₁, q), fl), s₁) Post := by
  cases fwd
  · intro rs' ha; rwa [execAny_liftDet_unique he ha]
  · exact ⟨_, execBound_liftDet he, hp⟩

/-- Compose a deterministic prefix step with a continuation `ExecSpec`. -/
lemma ExecSpec.seq_det {fwd : Bool} {d : RegProg (CfgReg M) k Bool (CfgSym M)}
    {p : NRegProg (ImmReg M Q) k Bool (CfgSym M)} {input : List Bool} {r₁ r₂ : CfgReg M} {q : Q}
    {fl : ImmFlags} {s₁ s₂ : TapeState k Bool (CfgSym M) input} {steps bound : ℕ}
    {Post : RegState (ImmReg M Q) k Bool (CfgSym M) input → Prop}
    (he : d.Exec input (r₁, s₁) (r₂, s₂) steps bound)
    (hcont : ExecSpec fwd p input bound (((r₂, q), fl), s₂) Post) :
    ExecSpec fwd ((liftDet Q d).seq p) input bound (((r₁, q), fl), s₁) Post :=
  (ExecSpec.ofDet he rfl).seq fun _ h ↦ h ▸ hcont

/-- `ExecSpec` rule for `setFlags`. -/
lemma ExecSpec.setFlags {fwd : Bool} (f : CfgReg M → ImmFlags → ImmFlags) {input : List Bool}
    {r : CfgReg M} {q : Q} {fl : ImmFlags} {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    {Post : RegState (ImmReg M Q) k Bool (CfgSym M) input → Prop} (hsp : st.UsesSpace bound)
    (hp : Post (((r, q), f r fl), st)) :
    ExecSpec fwd (setFlags (Q := Q) f) input bound (((r, q), fl), st) Post := by
  let act : RegTapeAction (ImmReg M Q) k Bool (CfgSym M) :=
    fun rq _ w ↦ ((rq.1, f rq.1.1 rq.2), w, HeadMove.stay, fun _ ↦ HeadMove.stay)
  have hnoop : st.apply (act.toTapeAction ((r, q), fl)) = st :=
    TapeState.ext (by simp [act]) (by funext j z; simp [act]) (by funext j; simp [act])
  cases fwd
  · intro rs' ha
    rw [PaperLib.Computability.SchaeferHolantKernel.setFlags, NRegProg.execAny_act_iff] at ha
    change rs' = (((r, q), f r fl), st.apply (act.toTapeAction ((r, q), fl))) at ha
    rw [hnoop] at ha; rwa [ha]
  · have hact := NRegProg.ExecBound.act (f := act) (r := ((r, q), fl)) hsp
      (by rw [hnoop]; exact hsp)
    rw [hnoop] at hact; exact ⟨_, hact, hp⟩

/-- Compose `setFlags` with a continuation `ExecSpec`. -/
lemma ExecSpec.seq_setFlags {fwd : Bool} (f : CfgReg M → ImmFlags → ImmFlags)
    {p : NRegProg (ImmReg M Q) k Bool (CfgSym M)} {input : List Bool} {r : CfgReg M} {q : Q}
    {fl : ImmFlags} {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    {Post : RegState (ImmReg M Q) k Bool (CfgSym M) input → Prop} (hsp : st.UsesSpace bound)
    (hcont : ExecSpec fwd p input bound (((r, q), f r fl), st) Post) :
    ExecSpec fwd ((SchaeferHolantKernel.setFlags (Q := Q) f).seq p) input bound
      (((r, q), fl), st) Post :=
  (ExecSpec.setFlags f hsp rfl).seq fun _ h ↦ h ▸ hcont

/-- `ExecSpec` rule for `assertFlag`. -/
lemma ExecSpec.assertFlag {fwd : Bool} {c : ImmReg M Q → Bool} {input : List Bool}
    {rq : ImmReg M Q} {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    {Post : RegState (ImmReg M Q) k Bool (CfgSym M) input → Prop} (hsp : st.UsesSpace bound)
    (hc : fwd = true → c rq = true) (hp : c rq = true → Post (rq, st)) :
    ExecSpec fwd (SchaeferHolantKernel.assertFlag c) input bound (rq, st) Post := by
  cases fwd
  · intro rs' ha
    rw [SchaeferHolantKernel.assertFlag, NRegProg.execAny_ite_iff] at ha
    cases h : c rq
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at ha
      exact False.elim (NRegProg.execAny_abort_false ha)
    · simp only [h, ↓reduceIte] at ha; rw [← NRegProg.execAny_skip_iff.mp ha]; exact hp h
  · exact ⟨(rq, st), NRegProg.ExecBound.ite_true hsp (hc rfl) NRegProg.ExecBound.skip, hp (hc rfl)⟩

/-- Compose `assertFlag` with a continuation `ExecSpec`. -/
lemma ExecSpec.seq_assertFlag {fwd : Bool} {c : ImmReg M Q → Bool}
    {p : NRegProg (ImmReg M Q) k Bool (CfgSym M)} {input : List Bool} {rq : ImmReg M Q}
    {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    {Post : RegState (ImmReg M Q) k Bool (CfgSym M) input → Prop} (hsp : st.UsesSpace bound)
    (hc : fwd = true → c rq = true)
    (hcont : c rq = true → ExecSpec fwd p input bound (rq, st) Post) :
    ExecSpec fwd ((SchaeferHolantKernel.assertFlag c).seq p) input bound (rq, st) Post :=
  (ExecSpec.assertFlag (Post := fun rs ↦ c rq = true ∧ rs = (rq, st)) hsp hc
    fun h ↦ ⟨h, rfl⟩).seq fun _ ⟨h1, h2⟩ ↦ h2 ▸ hcont h1

/-! ### Section 2: Value-Indexed Tapes, Invariants, and `guessCfgWord` -/

/-- Predicate asserting tape `i` holds some configuration word of length `L`. -/
@[expose] def HasWordLen {input : List Bool} (st : TapeState k Bool (CfgSym M) input)
    (i : Fin k) (L : ℕ) : Prop :=
  ∃ w : List (CfgCell M), w.length = L ∧ HasCfgWordAt st i w

/-- Predicate asserting tape `i` holds the length-`L` base-`cfgBase M` encoding of `n`. -/
@[expose] def HasVal {input : List Bool} (st : TapeState k Bool (CfgSym M) input)
    (i : Fin k) (L n : ℕ) : Prop :=
  HasCfgWordAt st i (cfgNatToWord M L n)

/-- A value-indexed tape of length `L` satisfies `HasWordLen`. -/
lemma hasVal_to_len {input : List Bool} {st : TapeState k Bool (CfgSym M) input}
    {i : Fin k} {L n : ℕ} (h : HasVal st i L n) : HasWordLen st i L :=
  ⟨cfgNatToWord M L n, length_cfgNatToWord M L n, h⟩

/-- Base-`cfgBase M` encoding of `0` is the all-zero cell word. -/
@[simp] lemma cfgNatToWord_zero (M : SpaceTM Bool) (L : ℕ) :
    cfgNatToWord M L 0 = List.replicate L (cfgZeroCell M) := by
  apply cfgWordToNat_inj_of_length_eq
  · rw [length_cfgNatToWord, List.length_replicate]
  · rw [cfgWordToNat_cfgNatToWord M L 0 (pow_pos (by have := two_le_cfgBase M; omega) L),
      cfgWordToNat_replicate_zero]

/-- Incrementing `cfgNatToWord M L n` advances to `n + 1` below `(cfgBase M) ^ L`. -/
lemma incCfgWordAux_cfgNatToWord (M : SpaceTM Bool) (L n : ℕ) (hn : n < (cfgBase M) ^ L) :
    incCfgWordAux M (cfgNatToWord M L n) =
      if n + 1 < (cfgBase M) ^ L then cfgNatToWord M L (n + 1) else cfgNatToWord M L 0 := by
  have hval := cfgWordToNat_incCfgWordAux M (cfgNatToWord M L n)
  rw [length_cfgNatToWord, cfgWordToNat_cfgNatToWord M L n hn] at hval
  apply cfgWordToNat_inj_of_length_eq
  · rw [length_incCfgWordAux, length_cfgNatToWord]; split_ifs <;> rw [length_cfgNatToWord]
  · rw [hval]; split_ifs with h
    · rw [cfgWordToNat_cfgNatToWord M L (n + 1) h]
    · rw [cfgWordToNat_cfgNatToWord M L 0 (pow_pos (by have := two_le_cfgBase M; omega) L)]

/-- Round-trip value of `cfgWordToFin` applied to `cfgNatToWord`. -/
lemma cfgWordToFin_cfgNatToWord (M : SpaceTM Bool) (L n : ℕ) (hn : n < (cfgBase M) ^ L) :
    cfgWordToFin M (cfgNatToWord M L n) (length_cfgNatToWord M L n) = ⟨n, hn⟩ := by
  apply Fin.ext
  have h := congrArg (cfgWordToNat M)
    (cfgNatToWord_cfgWordToFin M (cfgNatToWord M L n) (length_cfgNatToWord M L n))
  rw [cfgWordToNat_cfgNatToWord M L _ (Fin.isLt _), cfgWordToNat_cfgNatToWord M L n hn] at h
  exact h

/-- Injectivity of `cfgNatToWord M L` below `(cfgBase M) ^ L`. -/
lemma cfgNatToWord_eq_iff (M : SpaceTM Bool) (L a b : ℕ)
    (ha : a < (cfgBase M) ^ L) (hb : b < (cfgBase M) ^ L) :
    cfgNatToWord M L a = cfgNatToWord M L b ↔ a = b :=
  ⟨fun h ↦ by
    have := congrArg (cfgWordToNat M) h
    rwa [cfgWordToNat_cfgNatToWord M L a ha, cfgWordToNat_cfgNatToWord M L b hb] at this,
   fun h ↦ h ▸ rfl⟩

/-- The encoded initial configuration word satisfies `HasVal` at `initCfgIdx`. -/
lemma hasVal_src {input : List Bool} {st : TapeState k Bool (CfgSym M) input} {i : Fin k}
    {s : ℕ} (h : HasCfgWordAt st i (cfgEncode M input s (M.initSpaceCfg input s))) :
    HasVal st i (2 * s + 1) (initCfgIdx M input s).val := by
  have heq : cfgNatToWord M (2 * s + 1) (initCfgIdx M input s).val =
      cfgEncode M input s (M.initSpaceCfg input s) := by
    rw [initCfgIdx_eq]; exact cfgNatToWord_cfgWordToFin M _ _
  rwa [HasVal, heq]

/-- The all-zero configuration word satisfies `HasVal` at `0`. -/
lemma hasVal_zero {input : List Bool} {st : TapeState k Bool (CfgSym M) input} {i : Fin k}
    {L : ℕ} (h : HasCfgWordAt st i (List.replicate L (cfgZeroCell M))) : HasVal st i L 0 := by
  rwa [HasVal, cfgNatToWord_zero]

/-- Structural tape invariant maintained across all Immerman–Szelepcsényi subroutines. -/
structure ImmInv (t : Fin 14 → Fin k) (input : List Bool) (s bound : ℕ)
    (st : TapeState k Bool (CfgSym M) input) : Prop where
  /-- All work tapes stay within workspace `bound`. -/
  usesSpace : st.UsesSpace bound
  /-- The read-only input head rests at position `0`. -/
  inPos0 : st.inPos = 0
  /-- Tape `t 0` stores the binary encoding of the space bound `s`. -/
  sBin : HasSimBinAt st (t 0) (natToBits s)
  /-- Tape `t 1` stores the binary encoding of `input.length`. -/
  nBin : HasSimBinAt st (t 1) (natToBits input.length)
  /-- Tape `t 2` is an empty binary scratch tape. -/
  tmpBin : HasSimBinAt st (t 2) []
  /-- Tape `t 3` stores the constant initial configuration word. -/
  srcW : HasCfgWordAt st (t 3) (cfgEncode M input s (M.initSpaceCfg input s))
  /-- Tape `t 4` stores the constant all-zero configuration word. -/
  zeroW : HasCfgWordAt st (t 4) (List.replicate (2 * s + 1) (cfgZeroCell M))
  /-- Tapes `t 5` through `t 13` each hold a well-formed word of length `2 * s + 1`. -/
  words : ∀ i : Fin 14, 5 ≤ i.val → HasWordLen st (t i) (2 * s + 1)

/-- Frame condition asserting tapes `t i` with `i < m` are unchanged between `s₁` and `s₂`. -/
@[expose] def PreservesBelow (t : Fin 14 → Fin k) (m : ℕ) {input : List Bool}
    (s₁ s₂ : TapeState k Bool (CfgSym M) input) : Prop :=
  ∀ i : Fin 14, i.val < m → s₂.work (t i) = s₁.work (t i) ∧ s₂.workPos (t i) = s₁.workPos (t i)

/-- Transitivity of `PreservesBelow`. -/
lemma PreservesBelow.trans {t : Fin 14 → Fin k} {m : ℕ} {input : List Bool}
    {s₁ s₂ s₃ : TapeState k Bool (CfgSym M) input}
    (h₁ : PreservesBelow t m s₁ s₂) (h₂ : PreservesBelow t m s₂ s₃) : PreservesBelow t m s₁ s₃ :=
  fun i hi ↦ ⟨(h₂ i hi).1.trans (h₁ i hi).1, (h₂ i hi).2.trans (h₁ i hi).2⟩

/-- Antitonicity of `PreservesBelow` in the threshold index `m`. -/
lemma PreservesBelow.mono {t : Fin 14 → Fin k} {m₁ m₂ : ℕ} {input : List Bool}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} (hm : m₁ ≤ m₂) (h : PreservesBelow t m₂ s₁ s₂) :
    PreservesBelow t m₁ s₁ s₂ := fun i hi ↦ h i (lt_of_lt_of_le hi hm)

/-- Transport `HasVal` across `PreservesBelow`. -/
lemma PreservesBelow.hasVal {t : Fin 14 → Fin k} {m : ℕ} {input : List Bool}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} (h : PreservesBelow t m s₁ s₂)
    {i : Fin 14} (hi : i.val < m) {L n : ℕ} (hv : HasVal s₁ (t i) L n) : HasVal s₂ (t i) L n :=
  ⟨(h i hi).2.trans hv.1, (h i hi).1.trans hv.2⟩

/-- Modifying tape `t j` preserves all tapes `t i` with `i < m ≤ j`. -/
lemma OnlyModifies.preservesBelow {t : Fin 14 → Fin k} (ht : Function.Injective t)
    (m : ℕ) {j : Fin 14} (hm : m ≤ j.val) {input : List Bool}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} (h : OnlyModifies (t j) s₁ s₂) :
    PreservesBelow t m s₁ s₂ :=
  fun i hi ↦ h.2 (t i) (ht.ne (by intro heq; subst heq; omega))

/-- Transport `HasVal` on an unmodified tape across `OnlyModifies`. -/
lemma OnlyModifies.hasVal_ne {input : List Bool} {j i : Fin k}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} {L n : ℕ} (h : OnlyModifies j s₁ s₂)
    (hne : i ≠ j) (hv : HasVal s₁ i L n) : HasVal s₂ i L n :=
  ⟨(h.2 i hne).2.trans hv.1, (h.2 i hne).1.trans hv.2⟩

/-- Preserve `ImmInv` across a single-tape update on tape `t j` (`5 ≤ j`). -/
lemma ImmInv.of_onlyModifies {t : Fin 14 → Fin k} (ht : Function.Injective t)
    {j : Fin 14} (hj : 5 ≤ j.val) {input : List Bool} {s bound : ℕ}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} (hI : ImmInv t input s bound s₁)
    (hm : OnlyModifies (t j) s₁ s₂) (hsp : s₂.UsesSpace bound)
    (hwj : HasWordLen s₂ (t j) (2 * s + 1)) : ImmInv t input s bound s₂ := by
  have hp5 := hm.preservesBelow ht 5 hj
  refine ⟨hsp, hm.1.trans hI.inPos0,
    ⟨(hp5 0 (by decide)).2.trans hI.sBin.1, (hp5 0 (by decide)).1.trans hI.sBin.2⟩,
    ⟨(hp5 1 (by decide)).2.trans hI.nBin.1, (hp5 1 (by decide)).1.trans hI.nBin.2⟩,
    ⟨(hp5 2 (by decide)).2.trans hI.tmpBin.1, (hp5 2 (by decide)).1.trans hI.tmpBin.2⟩,
    ⟨(hp5 3 (by decide)).2.trans hI.srcW.1, (hp5 3 (by decide)).1.trans hI.srcW.2⟩,
    ⟨(hp5 4 (by decide)).2.trans hI.zeroW.1, (hp5 4 (by decide)).1.trans hI.zeroW.2⟩,
    fun i hi ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; exact hwj
  · rcases hI.words i hi with ⟨w, hl, hcw⟩
    have hne := hm.2 (t i) (ht.ne hij); exact ⟨w, hl, hne.2.trans hcw.1, hne.1.trans hcw.2⟩

/-- Preserve `ImmInv` when all 14 indexed tapes and input head position are unchanged. -/
lemma ImmInv.of_preservesAll {t : Fin 14 → Fin k} {input : List Bool} {s bound : ℕ}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} (hI : ImmInv t input s bound s₁)
    (hsp : s₂.UsesSpace bound) (hin0 : s₂.inPos = 0) (hp : PreservesBelow t 14 s₁ s₂) :
    ImmInv t input s bound s₂ :=
  ⟨hsp, hin0,
   ⟨(hp 0 (by decide)).2.trans hI.sBin.1, (hp 0 (by decide)).1.trans hI.sBin.2⟩,
   ⟨(hp 1 (by decide)).2.trans hI.nBin.1, (hp 1 (by decide)).1.trans hI.nBin.2⟩,
   ⟨(hp 2 (by decide)).2.trans hI.tmpBin.1, (hp 2 (by decide)).1.trans hI.tmpBin.2⟩,
   ⟨(hp 3 (by decide)).2.trans hI.srcW.1, (hp 3 (by decide)).1.trans hI.srcW.2⟩,
   ⟨(hp 4 (by decide)).2.trans hI.zeroW.1, (hp 4 (by decide)).1.trans hI.zeroW.2⟩,
   fun i hi ↦ by
     rcases hI.words i hi with ⟨w, hl, hcw⟩
     exact ⟨w, hl, (hp i i.isLt).2.trans hcw.1, (hp i i.isLt).1.trans hcw.2⟩⟩

/-- Invariant-preserving copy between two value-indexed configuration-word tapes. -/
lemma immCopy {t : Fin 14 → Fin k} (ht : Function.Injective t) (src dst : Fin 14)
    (hne : src ≠ dst) (hdst : 5 ≤ dst.val) {input : List Bool} {s bound a : ℕ} {r : CfgReg M}
    {st : TapeState k Bool (CfgSym M) input} (hb : 2 * s + 2 ≤ bound)
    (hI : ImmInv t input s bound st) (hsrc : HasVal st (t src) (2 * s + 1) a) :
    ∃ st' steps, (copyCfgWord (t src) (t dst)).Exec input (r, st) (r, st') steps bound ∧
      ImmInv t input s bound st' ∧ HasVal st' (t dst) (2 * s + 1) a ∧
      OnlyModifies (t dst) st st' := by
  rcases hI.words dst hdst with ⟨wOld, hwOldLen, hwOld⟩
  rcases exec_copyCfgWord (t src) (t dst) (ht.ne hne) (by rw [length_cfgNatToWord]; exact hb)
      hI.usesSpace hsrc hwOld.1 (fun z hz ↦ by
        rw [hwOld.2]; exact encodeCfgWord_none_of_out wOld
          (by rwa [hwOldLen, ← length_cfgNatToWord M (2 * s + 1) a])) (r := r) with
    ⟨st', steps, he, hsrc', hdst', hm2, hsp'⟩
  have hm1 : OnlyModifies (t dst) st st' := ⟨hm2.1, fun j hj ↦ by
    by_cases hjs : j = t src
    · subst hjs; exact ⟨hsrc'.2.trans hsrc.2.symm, hsrc'.1.trans hsrc.1.symm⟩
    · exact hm2.2 j hjs hj⟩
  exact ⟨st', steps, he, hI.of_onlyModifies ht hdst hm1 hsp' (hasVal_to_len hdst'), hdst', hm1⟩

/-- Invariant-preserving equality test between two value-indexed tapes. -/
lemma immEq {t : Fin 14 → Fin k} (ht : Function.Injective t) (i₁ i₂ : Fin 14)
    (hne : i₁ ≠ i₂) {input : List Bool} {s bound a b : ℕ} {r : CfgReg M}
    {st : TapeState k Bool (CfgSym M) input}
    (ha : a < (cfgBase M) ^ (2 * s + 1)) (hb_lt : b < (cfgBase M) ^ (2 * s + 1))
    (hb : 2 * s + 2 ≤ bound) (hI : ImmInv t input s bound st)
    (h1 : HasVal st (t i₁) (2 * s + 1) a) (h2 : HasVal st (t i₂) (2 * s + 1) b) :
    ∃ steps, (eqCfgWord (t i₁) (t i₂)).Exec input (r, st)
      ({ r with sim := { r.sim with ok := decide (a = b) } }, st) steps bound := by
  rcases exec_eqCfgWord (t i₁) (t i₂) (ht.ne hne) (by rw [length_cfgNatToWord, length_cfgNatToWord])
      (by rw [length_cfgNatToWord]; exact hb) hI.usesSpace h1 h2 (r := r) with ⟨st', steps, he, rfl⟩
  rw [decide_eq_decide.mpr (cfgNatToWord_eq_iff M (2 * s + 1) a b ha hb_lt)] at he
  exact ⟨steps, he⟩

/-- Invariant-preserving base-`cfgBase M` increment on a value-indexed tape `t j` (`5 ≤ j`). -/
lemma immInc {t : Fin 14 → Fin k} (ht : Function.Injective t) (j : Fin 14) (hj : 5 ≤ j.val)
    {input : List Bool} {s bound a : ℕ} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    (ha : a < (cfgBase M) ^ (2 * s + 1)) (hb : 2 * s + 2 ≤ bound)
    (hI : ImmInv t input s bound st) (hw : HasVal st (t j) (2 * s + 1) a) :
    ∃ st' steps, (incCfgWord (M := M) (t j)).Exec input (r, st)
        ({ r with sim := { r.sim with ok := decide (a + 1 < (cfgBase M) ^ (2 * s + 1)) } }, st')
        steps bound ∧
      ImmInv t input s bound st' ∧
      HasVal st' (t j) (2 * s + 1) (if a + 1 < (cfgBase M) ^ (2 * s + 1) then a + 1 else 0) ∧
      OnlyModifies (t j) st st' := by
  rcases exec_incCfgWord (t j) (by rw [length_cfgNatToWord]; exact hb) hI.usesSpace hw (r := r) with
    ⟨st', steps, he, hw', hmod, hsp'⟩
  rw [length_cfgNatToWord, cfgWordToNat_cfgNatToWord M (2 * s + 1) a ha] at he
  rw [incCfgWordAux_cfgNatToWord M (2 * s + 1) a ha] at hw'
  have hval' : HasVal st' (t j) (2 * s + 1)
      (if a + 1 < (cfgBase M) ^ (2 * s + 1) then a + 1 else 0) := by
    split_ifs at hw' ⊢ <;> exact hw'
  exact ⟨st', steps, he, hI.of_onlyModifies ht hj hmod hsp' (hasVal_to_len hval'), hval', hmod⟩

/-- Invariant-preserving check of equality or one-step transition between two value tapes. -/
lemma immCheckStep {t : Fin 14 → Fin k} (ht : Function.Injective t) (j₁ j₂ : Fin 14)
    (hj₁ : 5 ≤ j₁.val) (hj₂ : 5 ≤ j₂.val) (hne : j₁ ≠ j₂) {input : List Bool} {s bound a b : ℕ}
    {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    (ha : a < (cfgBase M) ^ (2 * s + 1)) (hb_lt : b < (cfgBase M) ^ (2 * s + 1))
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) (hb : 2 * s + 2 ≤ bound)
    (hI : ImmInv t input s bound st)
    (h1 : HasVal st (t j₁) (2 * s + 1) a) (h2 : HasVal st (t j₂) (2 * s + 1) b) :
    ∃ r' st' steps, (checkEqOrStepCfgWord (t 1) (t 2) (t j₁) (t j₂)).Exec input (r, st)
        (r', st') steps bound ∧
      r'.sim.ok = (by
        classical
        exact decide ((⟨a, ha⟩ : Fin ((cfgBase M) ^ (2 * s + 1))) = ⟨b, hb_lt⟩ ∨
          (wordDigraph M input s).Adj ⟨a, ha⟩ ⟨b, hb_lt⟩)) ∧
      ImmInv t input s bound st' ∧ PreservesBelow t 14 st st' := by
  classical
  rcases exec_checkEqOrStepCfgWord (t 1) (t 2) (t j₁) (t j₂)
      (ht.ne (by intro h; subst h; omega)) (ht.ne (by intro h; subst h; omega))
      (ht.ne (by intro h; subst h; omega)) (ht.ne hne)
      (ht.ne (by decide)) (ht.ne (by intro h; subst h; omega))
      (length_cfgNatToWord M (2 * s + 1) a) (length_cfgNatToWord M (2 * s + 1) b)
      hlog hb hI.usesSpace hI.inPos0 hI.nBin hI.tmpBin h1 h2 (r := r) with
    ⟨r', st', steps, he, hok, hin', hn', htmp', ht1', ht2', hoth, hsp'⟩
  rw [cfgWordToFin_cfgNatToWord M (2 * s + 1) a ha,
    cfgWordToFin_cfgNatToWord M (2 * s + 1) b hb_lt] at hok
  have hdec : decide (cfgNatToWord M (2 * s + 1) a = cfgNatToWord M (2 * s + 1) b ∨
      (wordDigraph M input s).Adj ⟨a, ha⟩ ⟨b, hb_lt⟩) =
      decide ((⟨a, ha⟩ : Fin ((cfgBase M) ^ (2 * s + 1))) = ⟨b, hb_lt⟩ ∨
        (wordDigraph M input s).Adj ⟨a, ha⟩ ⟨b, hb_lt⟩) := by
    apply decide_eq_decide.mpr; rw [cfgNatToWord_eq_iff M (2 * s + 1) a b ha hb_lt, Fin.mk.injEq]
  rw [hdec] at hok
  have hpall : PreservesBelow t 14 st st' := fun i _ ↦ by
    by_cases c1 : t i = t 1
    · rw [c1]; exact ⟨hn'.2.trans hI.nBin.2.symm, hn'.1.trans hI.nBin.1.symm⟩
    · by_cases c2 : t i = t 2
      · rw [c2]; exact ⟨htmp'.2.trans hI.tmpBin.2.symm, htmp'.1.trans hI.tmpBin.1.symm⟩
      · by_cases c3 : t i = t j₁; · rw [c3]; exact ⟨ht1'.2.trans h1.2.symm, ht1'.1.trans h1.1.symm⟩
        · by_cases c4 : t i = t j₂
          · rw [c4]; exact ⟨ht2'.2.trans h2.2.symm, ht2'.1.trans h2.1.symm⟩
          · exact hoth (t i) c1 c2 c3 c4
  exact ⟨r', st', steps, he, hok, hI.of_preservesAll hsp' hin' hpall, hpall⟩

/-- Invariant-preserving acceptance check on a value-indexed configuration-word tape. -/
lemma immIsAccept {t : Fin 14 → Fin k} (ht : Function.Injective t) (j : Fin 14)
    (hj : 5 ≤ j.val) {input : List Bool} {s bound a : ℕ} {r : CfgReg M}
    {st : TapeState k Bool (CfgSym M) input} (ha : a < (cfgBase M) ^ (2 * s + 1))
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) (hb : 2 * s + 2 ≤ bound)
    (hI : ImmInv t input s bound st) (h1 : HasVal st (t j) (2 * s + 1) a) :
    ∃ r' st' steps, (isAcceptCfgWord (t 1) (t j)).Exec input (r, st) (r', st') steps bound ∧
      r'.sim.ok = (by classical exact decide (IsAcceptCfgIdx M input s ⟨a, ha⟩)) ∧
      ImmInv t input s bound st' ∧ PreservesBelow t 14 st st' := by
  classical
  rcases exec_isAcceptCfgWord (t 1) (t j) (ht.ne (by intro h; subst h; omega))
      (length_cfgNatToWord M (2 * s + 1) a) hlog hb hI.usesSpace hI.nBin h1 (r := r) with
    ⟨r', st', steps, he, hok, hn', ht', hm, hsp'⟩
  rw [cfgWordToFin_cfgNatToWord M (2 * s + 1) a ha] at hok
  have hpall : PreservesBelow t 14 st st' := fun i _ ↦ by
    by_cases c1 : t i = t 1
    · rw [c1]; exact ⟨hn'.2.trans hI.nBin.2.symm, hn'.1.trans hI.nBin.1.symm⟩
    · by_cases c2 : t i = t j; · rw [c2]; exact ⟨ht'.2.trans h1.2.symm, ht'.1.trans h1.1.symm⟩
      · exact hm.2 (t i) c1 c2
  exact ⟨r', st', steps, he, hok, hI.of_preservesAll hsp' (hm.1.trans hI.inPos0) hpall, hpall⟩

private noncomputable def allCfgCells (M : SpaceTM Bool) : List (CfgCell M) :=
  List.ofFn (cfgCellEquiv M).symm

private def stepHeadAct (t : Fin k) (d : HeadMove) :
    RegTapeAction (ImmReg M Q) k Bool (CfgSym M) :=
  fun rq _ w ↦ (rq, w, .stay, fun j ↦ if j = t then d else .stay)

private def writeCellRightAct (t : Fin k) (c : CfgCell M) :
    RegTapeAction (ImmReg M Q) k Bool (CfgSym M) :=
  fun rq _ w ↦ (rq, Function.update w t (some (.inr c)), .stay,
    fun j ↦ if j = t then .right else .stay)

private def guessCellList (t : Fin k) :
    List (CfgCell M) → NRegProg (ImmReg M Q) k Bool (CfgSym M)
  | [] => .abort
  | c :: cs => .ndBranch (.act (writeCellRightAct t c)) (guessCellList t cs)

private lemma execBound_guessCellList (t : Fin k) (l : List (CfgCell M)) {c : CfgCell M}
    (hc : c ∈ l) {input : List Bool} {rq : ImmReg M Q}
    {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    (hsp : st.UsesSpace bound) (hp1 : |st.workPos t + 1| ≤ (bound : ℤ)) :
    (guessCellList t l).ExecBound input (rq, st)
      (rq, st.apply ((writeCellRightAct (Q := Q) t c).toTapeAction rq)) bound := by
  induction l with
  | nil => cases hc
  | cons a cs ih =>
    rcases List.mem_cons.mp hc with rfl | hmem
    · refine NRegProg.ExecBound.ndBranch_left hsp (NRegProg.ExecBound.act hsp fun j ↦ ?_)
      by_cases hjt : j = t
      · subst hjt; refine ⟨by simpa [writeCellRightAct] using hp1, fun z hz ↦ ?_⟩
        have hne : z ≠ st.workPos j := fun h ↦ by
          rw [h] at hz; exact absurd (hsp j).1 (not_le_of_gt hz)
        simp [writeCellRightAct, Function.update_of_ne hne, (hsp j).2 z hz]
      · exact ⟨by simpa [writeCellRightAct, hjt] using (hsp j).1, fun z hz ↦ by
          simp [writeCellRightAct, Function.update_of_ne hjt, (hsp j).2 z hz]⟩
    · exact NRegProg.ExecBound.ndBranch_right hsp (ih hmem)

private lemma execAny_guessCellList (t : Fin k) (l : List (CfgCell M)) {input : List Bool}
    {rq : ImmReg M Q} {st : TapeState k Bool (CfgSym M) input}
    {rs' : RegState (ImmReg M Q) k Bool (CfgSym M) input}
    (ha : (guessCellList t l).ExecAny input (rq, st) rs') :
    ∃ c ∈ l, rs' = (rq, st.apply ((writeCellRightAct (Q := Q) t c).toTapeAction rq)) := by
  induction l with
  | nil => exact False.elim (NRegProg.execAny_abort_false ha)
  | cons a cs ih =>
    rcases NRegProg.execAny_ndBranch_iff.mp ha with h1 | h2
    · exact ⟨a, List.mem_cons_self, NRegProg.execAny_act_iff.mp h1⟩
    · rcases ih h2 with ⟨c, hc, heq⟩; exact ⟨c, List.mem_cons_of_mem a hc, heq⟩

/-- Nondeterministic program overwriting tape `t` with an arbitrary word of equal length. -/
noncomputable def guessCfgWord (t : Fin k) : NRegProg (ImmReg M Q) k Bool (CfgSym M) :=
  .seq (.act (stepHeadAct t .right))
    (.seq (.whileLoop (fun _ _ w ↦ decide (w t ≠ some (.inl .sep)))
        (guessCellList t (allCfgCells M)))
      (.seq (.act (stepHeadAct t .left)) (liftDet Q (walkBackCfgSep t))))

private def prefTape (wOld pref : List (CfgCell M)) (z : ℤ) : Option (CfgSym M) :=
  if h : 0 ≤ z ∧ z < (pref.length : ℤ) then some (.inr (pref[z.toNat]'(by omega)))
  else encodeCfgWord wOld z

private lemma prefTape_eq_encode {wOld pref : List (CfgCell M)} {L : ℕ}
    (h1 : wOld.length = L) (h2 : pref.length = L) : prefTape wOld pref = encodeCfgWord pref := by
  funext z; dsimp only [prefTape]
  split_ifs with hm2
  · exact (encodeCfgWord_of_mem pref hm2.1 hm2.2).symm
  · by_cases hneg : z = -1
    · subst hneg; rw [encodeCfgWord_sep_left, encodeCfgWord_sep_left]
    · by_cases hlen : z = (L : ℤ)
      · subst hlen
        rw [← h1, encodeCfgWord_sep_right, h1, ← h2, encodeCfgWord_sep_right]
      · rw [encodeCfgWord_none_of_out wOld (by omega), encodeCfgWord_none_of_out pref (by omega)]

private lemma prefTape_update (wOld pref : List (CfgCell M)) (c : CfgCell M) :
    Function.update (prefTape wOld pref) (pref.length : ℤ) (some (.inr c)) =
      prefTape wOld (pref ++ [c]) := by
  funext z; by_cases hz : z = (pref.length : ℤ)
  · subst hz
    have hc : 0 ≤ (pref.length : ℤ) ∧ (pref.length : ℤ) < ((pref ++ [c]).length : ℤ) := by simp
    simp [prefTape, hc]
  · rw [Function.update_of_ne hz]; dsimp only [prefTape]
    split_ifs with h1 h2 h2
    · congr 2; exact (List.getElem_append_left (by omega)).symm
    · simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h2
      omega
    · simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h2
      omega
    · rfl

/-- Forward/backward `ExecSpec` specification for `guessCfgWord` on tape `t j`. -/
lemma execSpec_guessVal {fwd : Bool} {t : Fin 14 → Fin k} (ht : Function.Injective t)
    (j : Fin 14) (hj : 5 ≤ j.val) {input : List Bool} {s bound target : ℕ}
    (htgt : target < (cfgBase M) ^ (2 * s + 1)) (hb : 2 * s + 2 ≤ bound)
    {rq : ImmReg M Q} {st : TapeState k Bool (CfgSym M) input} (hI : ImmInv t input s bound st) :
    ExecSpec fwd (guessCfgWord (M := M) (Q := Q) (t j)) input bound (rq, st)
      (fun rs' ↦ ∃ a < (cfgBase M) ^ (2 * s + 1), (fwd = true → a = target) ∧
        rs'.1 = rq ∧ ImmInv t input s bound rs'.2 ∧ HasVal rs'.2 (t j) (2 * s + 1) a ∧
        OnlyModifies (t j) st rs'.2) := by
  rcases hI.words j hj with ⟨wOld, hwOldLen, hcwOld⟩
  set s0 := st.apply ((stepHeadAct (Q := Q) (t j) .right).toTapeAction rq)
  have hs0_w : s0.work = st.work := by funext i z; simp [s0, stepHeadAct]
  have hs0_p : s0.workPos (t j) = 0 := by simp [s0, stepHeadAct, hcwOld.1]
  have hs0_sp : s0.UsesSpace bound := fun i ↦ by
    refine ⟨?_, fun z hz ↦ by rw [hs0_w]; exact (hI.usesSpace i).2 z hz⟩
    by_cases h : i = t j; · subst h; rw [hs0_p]; simp
    · simpa [s0, stepHeadAct, h] using (hI.usesSpace i).1
  have hm0 : OnlyModifies (t j) st s0 := ⟨by simp [s0, stepHeadAct], fun i hi ↦
    ⟨by rw [hs0_w], by simp [s0, stepHeadAct, hi]⟩⟩
  have hs0_pref : s0.work (t j) = prefTape wOld [] := by
    funext z; rw [hs0_w, hcwOld.2]; dsimp only [prefTape]
    have hn : ¬ (0 ≤ z ∧ z < (([] : List (CfgCell M)).length : ℤ)) := by simp
    simp only [hn, ↓reduceDIte]
  let wNew := cfgNatToWord M (2 * s + 1) target
  have hwNewLen : wNew.length = 2 * s + 1 := length_cfgNatToWord M (2 * s + 1) target
  let Inv (m : ℕ) (rs : RegState (ImmReg M Q) k Bool (CfgSym M) input) : Prop :=
    ∃ pref : List (CfgCell M), pref.length = m ∧ (fwd = true → pref = wNew.take m) ∧
      rs.1 = rq ∧ rs.2.UsesSpace bound ∧ rs.2.workPos (t j) = (m : ℤ) ∧
      rs.2.work (t j) = prefTape wOld pref ∧ OnlyModifies (t j) st rs.2
  have hStep0 : ExecSpec fwd (.act (stepHeadAct (Q := Q) (t j) .right))
      input bound (rq, st) (Inv 0) := by
    have hI0 : Inv 0 (rq, s0) := ⟨[], rfl, fun _ ↦ rfl, rfl, hs0_sp, hs0_p, hs0_pref, hm0⟩
    cases fwd
    · intro rs' ha; rwa [NRegProg.execAny_act_iff.mp ha]
    · exact ⟨(rq, s0), NRegProg.ExecBound.act hI.usesSpace hs0_sp, hI0⟩
  have hLoop : ∀ rs, Inv 0 rs → ExecSpec fwd
      (.whileLoop (fun _ _ w ↦ decide (w (t j) ≠ some (.inl .sep)))
      (guessCellList (Q := Q) (t j) (allCfgCells M))) input bound rs (Inv (2 * s + 1)) :=
    fun rs h0 ↦ ExecSpec.whileLoop Inv (fun _ _ _ ⟨_, _, _, _, hsp, _, _, _⟩ ↦ hsp)
      (fun m hm _ ⟨pref, hpl, _, _, _, hp, hw, _⟩ ↦ by
        simp only [hw, hp]; dsimp only [prefTape]
        have hn : ¬ (0 ≤ (m : ℤ) ∧ (m : ℤ) < (pref.length : ℤ)) := by omega
        simp only [hn, ↓reduceDIte]
        by_cases hlt : m < 2 * s + 1
        · simp [hlt, encodeCfgWord_ne_sep wOld (d := m) (by omega)]
        · obtain rfl : m = 2 * s + 1 := by omega
          rw [← hwOldLen, encodeCfgWord_sep_right]; simp)
      (fun m hmlt rs ⟨pref, hpl, hpf, hrq, hspa, hpa, hwa, hma⟩ ↦ by
        rcases rs with ⟨ra, sa⟩; dsimp only at hrq hspa hpa hwa hma; subst ra
        have hstep : ∀ (c : CfgCell M), (fwd = true → pref ++ [c] = wNew.take (m + 1)) →
            Inv (m + 1) (rq, sa.apply ((writeCellRightAct (Q := Q) (t j) c).toTapeAction rq)) := by
          intro c hcf
          set sb := sa.apply ((writeCellRightAct (Q := Q) (t j) c).toTapeAction rq)
          have hp_b : sb.workPos (t j) = ((m + 1 : ℕ) : ℤ) := by simp [sb, writeCellRightAct, hpa]
          have hw_b : sb.work (t j) = prefTape wOld (pref ++ [c]) := by
            simp only [sb, TapeState.apply_work, writeCellRightAct,
              RegTapeAction.toTapeAction_apply,
              Function.update_self, hpa, hwa, ← hpl]; exact prefTape_update wOld pref c
          have hm_b : OnlyModifies (t j) st sb := hma.trans ⟨by simp [sb, writeCellRightAct],
            fun i hi ↦ ⟨by funext z; simp [sb, writeCellRightAct, Function.update_of_ne hi],
              by simp [sb, writeCellRightAct, hi]⟩⟩
          have hsp_b : sb.UsesSpace bound := fun i ↦ by
            by_cases hij : i = t j
            · subst hij
              refine ⟨by rw [hp_b]; rcases abs_cases ((m + 1 : ℕ) : ℤ) <;> omega, fun z hz ↦ ?_⟩
              rw [hw_b]; dsimp only [prefTape]
              have hn : ¬ (0 ≤ z ∧ z < ((pref ++ [c]).length : ℤ)) := by
                simp only [List.length_append, List.length_singleton, hpl]
                rcases abs_cases z with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
              simp only [hn, ↓reduceDIte]; exact encodeCfgWord_none_of_gt wOld (by omega) hz
            · rw [(hm_b.2 i hij).1, (hm_b.2 i hij).2]; exact hI.usesSpace i
          exact ⟨pref ++ [c], by simp [hpl], hcf, rfl, hsp_b, hp_b, hw_b, hm_b⟩
        cases fwd
        · intro rs' ha; rcases execAny_guessCellList (t j) (allCfgCells M) ha with ⟨c, _, rfl⟩
          exact hstep c (fun h ↦ by cases h)
        · let c := wNew[m]'(by omega)
          have hmem : c ∈ allCfgCells M := by
            rw [allCfgCells, List.mem_ofFn]; exact ⟨cfgCellEquiv M c, Equiv.symm_apply_apply _ _⟩
          have hp1 : |sa.workPos (t j) + 1| ≤ (bound : ℤ) := by
            rw [hpa]; rcases abs_cases ((m : ℤ) + 1) <;> omega
          refine ⟨_, execBound_guessCellList (Q := Q) (t j) (allCfgCells M) hmem hspa hp1,
            hstep c fun _ ↦ ?_⟩
          rw [hpf rfl, List.take_add_one, List.getElem?_eq_getElem (by omega : m < wNew.length)]
          simp [c]) h0
  refine hStep0.seq fun rs0 hI0 ↦ (hLoop rs0 hI0).seq
    fun rs1 ⟨wOut, hlen, hpf, hrq1, hsp1, hp1, hw1_raw, hm1⟩ ↦ ?_
  rcases rs1 with ⟨rq1, s1⟩; dsimp only at hrq1 hsp1 hp1 hw1_raw hm1; subst rq1
  have hw1 : s1.work (t j) = encodeCfgWord wOut := hw1_raw.trans (prefTape_eq_encode hwOldLen hlen)
  set s2 := s1.apply ((stepHeadAct (Q := Q) (t j) .left).toTapeAction rq)
  have hs2_w : s2.work = s1.work := by funext i z; simp [s2, stepHeadAct]
  have hs2_p : s2.workPos (t j) = ((2 * s + 1 : ℕ) : ℤ) - 1 := by simp [s2, stepHeadAct, hp1]
  have hm2 : OnlyModifies (t j) st s2 := hm1.trans ⟨by simp [s2, stepHeadAct], fun i hi ↦
    ⟨by rw [hs2_w], by simp [s2, stepHeadAct, hi]⟩⟩
  have hs2_sp : s2.UsesSpace bound := fun i ↦ by
    by_cases h : i = t j
    · subst h; refine ⟨by rw [hs2_p]; rcases abs_cases (((2 * s + 1 : ℕ) : ℤ) - 1) <;> omega,
        fun z hz ↦ by rw [hs2_w, hw1]; exact encodeCfgWord_none_of_gt wOut (by omega) hz⟩
    · rw [(hm2.2 i h).1, (hm2.2 i h).2]; exact hI.usesSpace i
  rcases exec_walkBackCfgSep (t j) (by omega) hs2_sp (encodeCfgWord wOut) (by rw [hs2_w, hw1])
      (encodeCfgWord_sep_left wOut) hs2_p (fun m hm ↦ encodeCfgWord_ne_sep wOut (by omega))
      (by omega) (r := rq.1.1) with ⟨s3, _, he3, hp3, hw3, hm3, hsp3⟩
  have hStepL : ExecSpec fwd (.act (stepHeadAct (Q := Q) (t j) .left)) input bound (rq, s1)
      (fun rs ↦ rs = (rq, s2)) := by
    cases fwd
    · intro rs' ha; exact NRegProg.execAny_act_iff.mp ha
    · exact ⟨(rq, s2), NRegProg.ExecBound.act hsp1 hs2_sp, rfl⟩
  refine hStepL.seq fun _ h ↦ h ▸ ExecSpec.ofDet he3 ?_
  have heq_w : cfgNatToWord M (2 * s + 1) (cfgWordToNat M wOut) = wOut := by
    rw [← hlen]; exact cfgNatToWord_cfgWordToNat M wOut
  have hval3 : HasVal s3 (t j) (2 * s + 1) (cfgWordToNat M wOut) := by
    rw [HasVal, heq_w]; exact ⟨hp3, hw3⟩
  have hm_all := hm2.trans hm3
  refine ⟨cfgWordToNat M wOut, hlen ▸ cfgWordToNat_lt M wOut, fun hf ↦ ?_, rfl,
    hI.of_onlyModifies ht hj hm_all hsp3 (hasVal_to_len hval3), hval3, hm_all⟩
  have hweq : wOut = wNew := (hpf hf).trans (List.take_of_length_le (by omega))
  rw [hweq]; exact cfgWordToNat_cfgNatToWord M (2 * s + 1) target htgt

end ImmPrimitives

private theorem witness_immermanTapePrimitives :
    ImmFlags.init.firstHit = true ∧ ImmFlags.init.hit = false :=
  ⟨rfl, rfl⟩

end PaperLib.Computability.SchaeferHolantKernel
