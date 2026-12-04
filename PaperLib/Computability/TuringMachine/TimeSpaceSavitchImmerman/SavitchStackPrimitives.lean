module

public import PaperLib.Computability.Complexity.SpaceComplexity
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigTapeEncoding
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine

import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigWordSubroutines
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Stack and Configuration-Word Stack Primitives for Savitch Simulation

Formalization under standard Lean axioms of the multi-tape register-program stack primitives used
to implement Savitch's deterministic middle-first reachability algorithm on offline Turing machines:
a unary/Boolean bit stack (`encodeBitStack`, `HasBitStackAt`, `pushBit`, `popBit`, `setTopBit`)
and a delimited stack of fixed-length configuration words (`encodeWordStack`, `HasWordStackAt`,
`pushCfgWord`, `popCfgWord`), together with exact space-bounded execution specifications.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.encodeBitStack`,
  `PaperLib.Computability.SchaeferHolantKernel.HasBitStackAt`,
  `PaperLib.Computability.SchaeferHolantKernel.pushBit`,
  `PaperLib.Computability.SchaeferHolantKernel.popBit`,
  `PaperLib.Computability.SchaeferHolantKernel.setTopBit`: tape-encoded Boolean stack primitives.
- `PaperLib.Computability.SchaeferHolantKernel.encodeWordStack`,
  `PaperLib.Computability.SchaeferHolantKernel.HasWordStackAt`,
  `PaperLib.Computability.SchaeferHolantKernel.pushCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.popCfgWord`: delimited configuration-word stack
  primitives.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exec_pushBit`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_popBit`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_setTopBit`: exact execution and space bounds
  for bit-stack operations.
- `PaperLib.Computability.SchaeferHolantKernel.exec_pushCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_popCfgWord`: exact execution and space bounds
  for configuration-word stack push and pop.

## References

- W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*,
  J. Comput. Syst. Sci. **4** (1970), 177–192, doi:10.1016/S0022-0000(70)80006-X.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 4, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! ### Section 1: Loop-Step Helper, Bit-Stack (Depth/Phase), and Word-Stack Primitives -/

/-- One unrolled iteration of `RegProg.whileLoop` preserving space bound `bound`. -/
lemma whileLoop_iter {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v}
    {cond : RegTapeTest σ k αΓ Γ} {body : RegProg σ k αΓ Γ}
    {input : List αΓ} {rs₁ rs₂ : RegState σ k αΓ Γ input} {t bound : ℕ}
    (hs : rs₁.2.UsesSpace bound)
    (hc : cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) = true)
    (hb : body.Exec input rs₁ rs₂ t bound) :
    Relation.ReachesExact ((RegProg.whileLoop cond body).StepWithin input bound) (t + 1)
      (some (.inl ()), rs₁) (some (.inl ()), rs₂) := by
  have h1 : (RegProg.whileLoop cond body).StepWithin input bound
      (some (.inl ()), rs₁)
      (match body.entry with | some l => some (.inr l) | none => some (.inl ()), rs₁) :=
    ⟨hs, hs, .inl (), rfl, by
      simp only [RegProg.stepLoc_whileLoop_inl, hc, ↓reduceIte]
      exact Prod.ext rfl (Prod.ext rfl (TapeState.apply_noop rs₁.2).symm)⟩
  let emb : Option body.Loc × RegState σ k αΓ Γ input →
      Option (RegProg.whileLoop cond body).Loc × RegState σ k αΓ Γ input :=
    fun st ↦ (match st.1 with | some l => some (.inr l) | none => some (.inl ()), st.2)
  have h2 : Relation.ReachesExact ((RegProg.whileLoop cond body).StepWithin input bound) t
      (emb (body.entry, rs₁)) (emb (none, rs₂)) :=
    hb.map emb (fun _ _ ⟨h1', h2', loc, hloc, hst⟩ ↦
      ⟨h1', h2', .inr loc, by dsimp only [emb]; rw [hloc], by subst hst; rfl⟩)
  exact Relation.ReachesExact.head h1 h2

/-- Execution specification for a register-only action leaving all tape heads and contents fixed. -/
lemma exec_regOnly {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v}
    (g : σ → σ) {input : List αΓ} {r : σ} {st : TapeState k αΓ Γ input} {bound : ℕ}
    (hsp : st.UsesSpace bound) :
    (RegProg.act (fun r' (_ : Option αΓ) (w : Fin k → Option Γ) ↦
      (g r', w, HeadMove.stay, fun _ ↦ HeadMove.stay))).Exec input
      (r, st) (g r, st) 1 bound := by
  let f : RegTapeAction σ k αΓ Γ :=
    fun r' _ w ↦ (g r', w, HeadMove.stay, fun _ ↦ HeadMove.stay)
  have happ : st.apply (f.toTapeAction r) = st :=
    TapeState.ext (by simp [f]) (by funext j z; simp [f]) (by funext j; simp [f])
  simpa [f, happ] using RegProg.Exec.act (f := f) (r := r) hsp (happ.symm ▸ hsp)

private lemma exec_act₂ {M : SpaceTM Bool} {k : ℕ} (t₁ t₂ : Fin k)
    (f : RegTapeAction (CfgReg M) k Bool (CfgSym M))
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    (hsp : st.UsesSpace bound)
    (hr : (f r input[st.inPos]? (fun j ↦ st.work j (st.workPos j))).1 = r)
    (hin : (f r input[st.inPos]? (fun j ↦ st.work j (st.workPos j))).2.2.1 = .stay)
    (hoth : ∀ j, j ≠ t₁ → j ≠ t₂ →
      (f r input[st.inPos]? (fun j ↦ st.work j (st.workPos j))).2.1 j = st.work j (st.workPos j) ∧
      (f r input[st.inPos]? (fun j ↦ st.work j (st.workPos j))).2.2.2 j = .stay)
    (hsp1 : let st' := st.apply (f.toTapeAction r);
      |st'.workPos t₁| ≤ (bound : ℤ) ∧ ∀ z, (bound : ℤ) < |z| → st'.work t₁ z = none)
    (hsp2 : let st' := st.apply (f.toTapeAction r);
      |st'.workPos t₂| ≤ (bound : ℤ) ∧ ∀ z, (bound : ℤ) < |z| → st'.work t₂ z = none) :
    let st' := st.apply (f.toTapeAction r)
    (RegProg.act f).Exec input (r, st) (r, st') 1 bound ∧
      OnlyModifies₂ t₁ t₂ st st' ∧ st'.UsesSpace bound := by
  let st' := st.apply (f.toTapeAction r)
  have hwo : ∀ j, j ≠ t₁ → j ≠ t₂ → st'.work j = st.work j ∧ st'.workPos j = st.workPos j := by
    intro j h1 h2; rcases hoth j h1 h2 with ⟨hw, hm⟩
    refine ⟨by funext z; simp [st', RegTapeAction.toTapeAction_apply, hw, Function.update_eq_self],
      by simp [st', RegTapeAction.toTapeAction_apply, hm]⟩
  have hsp' : st'.UsesSpace bound := fun j ↦ by
    by_cases h1 : j = t₁
    · subst h1; exact hsp1
    · by_cases h2 : j = t₂
      · subst h2; exact hsp2
      · rw [(hwo j h1 h2).1, (hwo j h1 h2).2]; exact hsp j
  have he : (RegProg.act f).Exec input (r, st) (r, st') 1 bound := by
    simpa [hr] using RegProg.Exec.act (f := f) (r := r) hsp hsp'
  exact ⟨he, ⟨by simp [RegTapeAction.toTapeAction_apply, hin], hwo⟩, hsp'⟩

/-- Boolean stack encoding (`head` = top of stack), reused both for the phase stack and (as
`List.replicate d true`) for the unary recursion-depth counter. -/
def encodeBitStack {M : SpaceTM Bool} : List Bool → ℤ → Option (CfgSym M)
  | [], z => if z = -1 then some (.inl .sep) else none
  | b :: bs, z => if z = (bs.length : ℤ) then some (.inl (.bit b)) else encodeBitStack bs z

private lemma encodeBitStack_none_of_ge {M : SpaceTM Bool} (ps : List Bool) {z : ℤ}
    (hz : (ps.length : ℤ) ≤ z) : encodeBitStack (M := M) ps z = none := by
  induction ps with
  | nil => simp [encodeBitStack]; omega
  | cons b bs ih =>
    simp only [encodeBitStack, List.length_cons] at hz ⊢
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    exact ih (by omega)

/-- Reading at the sentinel cell `-1` of an empty bit stack yields `some (.inl .sep)`. -/
@[simp] lemma encodeBitStack_neg_one_nil {M : SpaceTM Bool} :
    encodeBitStack (M := M) [] (-1) = some (.inl .sep) := by
  simp [encodeBitStack]

/-- Reading at the head position `0` of an empty bit stack yields `none`. -/
@[simp] lemma encodeBitStack_zero_nil {M : SpaceTM Bool} :
    encodeBitStack (M := M) [] 0 = none := by
  simp [encodeBitStack]

/-- Reading at cell `ps.length` of a pushed bit stack `b :: ps` yields `some (.inl (.bit b))`. -/
@[simp] lemma encodeBitStack_top_cons {M : SpaceTM Bool} (b : Bool) (ps : List Bool) :
    encodeBitStack (M := M) (b :: ps) (ps.length : ℤ) = some (.inl (.bit b)) := by
  simp [encodeBitStack]

/-- Predicate asserting tape `t` holds bit stack `ps` with head at cell `(ps.length : ℤ) - 1`. -/
@[expose] def HasBitStackAt {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    (st : TapeState k Bool (CfgSym M) input) (t : Fin k) (ps : List Bool) : Prop :=
  st.workPos t = (ps.length : ℤ) - 1 ∧ st.work t = encodeBitStack ps

/-- An empty simulated binary tape satisfies `HasBitStackAt st t []`. -/
lemma hasBitStackAt_nil_of_simBin {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    {st : TapeState k Bool (CfgSym M) input} {t : Fin k} (h : HasSimBinAt st t []) :
    HasBitStackAt st t [] := by
  refine ⟨by simpa using h.1, ?_⟩
  rw [h.2]; funext z; dsimp only [encodeBitStack]
  by_cases hz : z = -1
  · subst hz; simp [encodeBits_def]
  · have h0 : ¬ (0 ≤ z ∧ z < (0 : ℤ)) := by omega
    simp [encodeBits_def, hz, h0]

/-- Register program pushing a single bit `b` onto the bit stack on tape `t`. -/
def pushBit {M : SpaceTM Bool} {k : ℕ} (t : Fin k) (b : Bool) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (.actOne t fun r sym ↦ (r, sym, .right))
    (.actOne t fun r _ ↦ (r, some (.inl (.bit b)), .stay))

/-- Register program popping the top bit from the bit stack on tape `t`. -/
def popBit {M : SpaceTM Bool} {k : ℕ} (t : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .actOne t fun r _ ↦ (r, none, .left)

/-- Register program overwriting the top bit of a nonempty bit stack on tape `t` with `b`. -/
def setTopBit {M : SpaceTM Bool} {k : ℕ} (t : Fin k) (b : Bool) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .actOne t fun r _ ↦ (r, some (.inl (.bit b)), .stay)

/-- Correctness and space bound for `pushBit`. -/
lemma exec_pushBit {M : SpaceTM Bool} {k : ℕ} (t : Fin k) (b : Bool)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    {ps : List Bool} (hb : ps.length ≤ bound) (hsp : st.UsesSpace bound)
    (hp : HasBitStackAt st t ps) :
    ∃ st' : TapeState k Bool (CfgSym M) input,
      (pushBit t b).Exec input (r, st) (r, st') 2 bound ∧
      HasBitStackAt st' t (b :: ps) ∧ OnlyModifies t st st' ∧ st'.UsesSpace bound := by
  have h1 := RegProg.Exec.actOne t
    (fun (r' : CfgReg M) (sym : Option (CfgSym M)) ↦ (r', sym, HeadMove.right))
    (r := r) hsp (by rw [hp.1, HeadMove.toInt_right, abs_of_nonneg (by omega)]; omega)
    (Or.inr (hsp t).1)
  dsimp only at h1
  set s1 : TapeState k Bool (CfgSym M) input :=
    ⟨st.inPos, st.inPos_le,
     Function.update st.work t (Function.update (st.work t) (st.workPos t)
       (st.work t (st.workPos t))),
     Function.update st.workPos t (st.workPos t + HeadMove.right.toInt)⟩
  have hs1p : s1.workPos t = (ps.length : ℤ) := by simp [s1, hp.1]
  have hs1w : s1.work t = encodeBitStack ps := by simp [s1, hp.2]
  have h2 := RegProg.Exec.actOne t
    (fun (r' : CfgReg M) (_ : Option (CfgSym M)) ↦ (r', some (.inl (.bit b)), HeadMove.stay))
    (r := r) h1.2.1 (by rw [hs1p, HeadMove.toInt_stay, add_zero, abs_of_nonneg (by omega)]; omega)
    (Or.inr (by rw [hs1p, abs_of_nonneg (by omega)]; omega))
  dsimp only at h2
  refine ⟨_, h1.1.seq h2.1, ⟨by simp [hs1p], ?_⟩, h1.2.2.trans h2.2.2, h2.2.1⟩
  funext z; simp only [Function.update_self, hs1p, hs1w, encodeBitStack]
  by_cases hz : z = (ps.length : ℤ)
  · subst hz; simp
  · simp [hz]

/-- Correctness and space bound for `popBit`. -/
lemma exec_popBit {M : SpaceTM Bool} {k : ℕ} (t : Fin k)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    {b : Bool} {ps : List Bool} (hb1 : 1 ≤ bound) (hsp : st.UsesSpace bound)
    (hp : HasBitStackAt st t (b :: ps)) :
    ∃ st' : TapeState k Bool (CfgSym M) input,
      (popBit t).Exec input (r, st) (r, st') 1 bound ∧
      HasBitStackAt st' t ps ∧ OnlyModifies t st st' ∧ st'.UsesSpace bound := by
  have hpos : st.workPos t = (ps.length : ℤ) := by rw [hp.1]; simp
  have hle : (ps.length : ℤ) ≤ (bound : ℤ) := by
    have := (hsp t).1; rw [hpos, abs_of_nonneg (by omega)] at this; exact this
  have h1 := RegProg.Exec.actOne t
    (fun (r' : CfgReg M) (_ : Option (CfgSym M)) ↦ (r', (none : Option (CfgSym M)), HeadMove.left))
    (r := r) hsp (by rw [hpos, HeadMove.toInt_left, abs_le]; constructor <;> omega) (Or.inl rfl)
  dsimp only at h1
  refine ⟨_, h1.1, ⟨by simp [hpos]; ring, ?_⟩, h1.2.2, h1.2.1⟩
  funext z; simp only [Function.update_self, hpos, hp.2, encodeBitStack]
  by_cases hz : z = (ps.length : ℤ)
  · subst hz; rw [Function.update_self, encodeBitStack_none_of_ge ps le_rfl]
  · simp [hz]

/-- Correctness and space bound for `setTopBit`. -/
lemma exec_setTopBit {M : SpaceTM Bool} {k : ℕ} (t : Fin k) (b' : Bool)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    {b : Bool} {ps : List Bool} (hsp : st.UsesSpace bound)
    (hp : HasBitStackAt st t (b :: ps)) :
    ∃ st' : TapeState k Bool (CfgSym M) input,
      (setTopBit t b').Exec input (r, st) (r, st') 1 bound ∧
      HasBitStackAt st' t (b' :: ps) ∧ OnlyModifies t st st' ∧ st'.UsesSpace bound := by
  have hpos : st.workPos t = (ps.length : ℤ) := by rw [hp.1]; simp
  have h1 := RegProg.Exec.actOne t
    (fun (r' : CfgReg M) (_ : Option (CfgSym M)) ↦ (r', some (.inl (.bit b')), HeadMove.stay))
    (r := r) hsp (by simpa using (hsp t).1) (Or.inr (hsp t).1)
  dsimp only at h1
  refine ⟨_, h1.1, ⟨by simp [hpos], ?_⟩, h1.2.2, h1.2.1⟩
  funext z; simp only [Function.update_self, hpos, hp.2, encodeBitStack]
  by_cases hz : z = (ps.length : ℤ)
  · subst hz; simp
  · simp [hz]

/-- Delimited stack encoding of length-`L` configuration words (`head` = top of stack). -/
def encodeWordStack {M : SpaceTM Bool} (L : ℕ) :
    List (List (CfgCell M)) → ℤ → Option (CfgSym M)
  | [], z => if z = -1 then some (.inl .sep) else none
  | w :: fs, z =>
      let base : ℤ := (fs.length * (L + 1) : ℕ)
      if z = base + (L : ℤ) then some (.inl .sep)
      else if hz : base ≤ z ∧ z < base + (L : ℤ) ∧ (z - base).toNat < w.length then
        some (.inr (w[(z - base).toNat]'hz.2.2))
      else encodeWordStack L fs z

private lemma encodeWordStack_none_of_ge {M : SpaceTM Bool} (L : ℕ)
    (fs : List (List (CfgCell M))) {z : ℤ} (hz : ((fs.length * (L + 1) : ℕ) : ℤ) ≤ z) :
    encodeWordStack (M := M) L fs z = none := by
  induction fs with
  | nil => simp [encodeWordStack]; omega
  | cons w fs ih =>
    simp only [encodeWordStack, List.length_cons] at hz ⊢; rw [Nat.succ_mul] at hz
    have h1 : z ≠ ((fs.length * (L + 1) : ℕ) : ℤ) + (L : ℤ) := by omega
    have h2 : ¬ (((fs.length * (L + 1) : ℕ) : ℤ) ≤ z ∧
        z < ((fs.length * (L + 1) : ℕ) : ℤ) + (L : ℤ) ∧
        (z - ((fs.length * (L + 1) : ℕ) : ℤ)).toNat < w.length) := by omega
    simp only [h1, ↓reduceIte, h2, ↓reduceDIte]; exact ih (by omega)

private lemma encodeWordStack_top_sep {M : SpaceTM Bool} (L : ℕ)
    (fs : List (List (CfgCell M))) :
    encodeWordStack (M := M) L fs (((fs.length * (L + 1) : ℕ) : ℤ) - 1) = some (.inl .sep) := by
  cases fs with
  | nil => simp [encodeWordStack]
  | cons w fs =>
    dsimp only [encodeWordStack, List.length_cons]
    have heq : (((fs.length + 1) * (L + 1) : ℕ) : ℤ) - 1 =
        ((fs.length * (L + 1) : ℕ) : ℤ) + (L : ℤ) := by rw [Nat.succ_mul]; push_cast; ring
    exact ite_eq_left_iff.mpr (fun h ↦ absurd heq h)

/-- Predicate asserting tape `t` holds a delimited stack `fs` of length-`L` configuration words. -/
@[expose] def HasWordStackAt {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    (st : TapeState k Bool (CfgSym M) input) (t : Fin k) (L : ℕ)
    (fs : List (List (CfgCell M))) : Prop :=
  st.workPos t = ((fs.length * (L + 1) : ℕ) : ℤ) - 1 ∧ st.work t = encodeWordStack L fs

/-- An empty simulated binary tape satisfies `HasWordStackAt st t L []`. -/
lemma hasWordStackAt_nil_of_simBin {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    {st : TapeState k Bool (CfgSym M) input} {t : Fin k} {L : ℕ} (h : HasSimBinAt st t []) :
    HasWordStackAt st t L [] := by
  refine ⟨by simpa using h.1, ?_⟩
  rw [h.2]; funext z; dsimp only [encodeWordStack]
  by_cases hz : z = -1
  · subst hz; simp [encodeBits_def]
  · have h0 : ¬ (0 ≤ z ∧ z < (0 : ℤ)) := by omega
    simp [encodeBits_def, hz, h0]

private def stackPushPref {M : SpaceTM Bool} (L : ℕ) (fs : List (List (CfgCell M)))
    (w : List (CfgCell M)) (m : ℕ) (z : ℤ) : Option (CfgSym M) :=
  let base : ℤ := (fs.length * (L + 1) : ℕ)
  if hz : base ≤ z ∧ z < base + (m : ℤ) ∧ (z - base).toNat < w.length then
    some (.inr (w[(z - base).toNat]'hz.2.2))
  else encodeWordStack L fs z

private lemma stackPushPref_zero {M : SpaceTM Bool} (L : ℕ) (fs : List (List (CfgCell M)))
    (w : List (CfgCell M)) : stackPushPref L fs w 0 = encodeWordStack L fs := by
  funext z; dsimp only [stackPushPref]; split_ifs <;> first | rfl | omega

private lemma update_stackPushPref_inc {M : SpaceTM Bool} (L : ℕ) (fs : List (List (CfgCell M)))
    (w : List (CfgCell M)) {m : ℕ} (hm : m < w.length) :
    Function.update (stackPushPref L fs w m) (((fs.length * (L + 1) : ℕ) : ℤ) + (m : ℤ))
      (some (.inr (w[m]'hm))) = stackPushPref L fs w (m + 1) := by
  funext z; set base : ℤ := ((fs.length * (L + 1) : ℕ) : ℤ)
  by_cases hz : z = base + (m : ℤ)
  · subst hz; rw [Function.update_self]; dsimp only [stackPushPref]
    split_ifs with hcond
    · congr 2; dsimp only [base]; simp
    · exfalso; apply hcond; dsimp only [base]; exact ⟨by omega, by omega, by simpa using hm⟩
  · rw [Function.update_of_ne hz]; dsimp only [stackPushPref]; split_ifs <;> first | rfl | omega

private lemma update_stackPushPref_sep {M : SpaceTM Bool} (L : ℕ) (fs : List (List (CfgCell M)))
    (w : List (CfgCell M)) :
    Function.update (stackPushPref L fs w L) (((fs.length * (L + 1) : ℕ) : ℤ) + (L : ℤ))
      (some (.inl .sep)) = encodeWordStack L (w :: fs) := by
  funext z; set base : ℤ := ((fs.length * (L + 1) : ℕ) : ℤ)
  by_cases hz : z = base + (L : ℤ)
  · subst hz; rw [Function.update_self]; dsimp only [encodeWordStack]
    exact (ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)).symm
  · rw [Function.update_of_ne hz]; dsimp only [stackPushPref, encodeWordStack]; split_ifs <;> rfl

private lemma update_encodeWordStack_erase_sep {M : SpaceTM Bool} (L : ℕ)
    (fs : List (List (CfgCell M))) (w : List (CfgCell M)) :
    Function.update (encodeWordStack L (w :: fs)) (((fs.length * (L + 1) : ℕ) : ℤ) + (L : ℤ))
      none = stackPushPref L fs w L := by
  funext z; set base : ℤ := ((fs.length * (L + 1) : ℕ) : ℤ)
  by_cases hz : z = base + (L : ℤ)
  · subst hz; rw [Function.update_self]; dsimp only [stackPushPref]
    split_ifs
    · omega
    · exact (encodeWordStack_none_of_ge L fs (by dsimp only [base]; omega)).symm
  · rw [Function.update_of_ne hz]; dsimp only [stackPushPref, encodeWordStack]
    split_ifs <;> first | rfl | exact absurd ‹_› hz

private lemma update_stackPushPref_dec {M : SpaceTM Bool} (L : ℕ) (fs : List (List (CfgCell M)))
    (w : List (CfgCell M)) (m : ℕ) :
    Function.update (stackPushPref L fs w (m + 1)) (((fs.length * (L + 1) : ℕ) : ℤ) + (m : ℤ))
      none = stackPushPref L fs w m := by
  funext z; set base : ℤ := ((fs.length * (L + 1) : ℕ) : ℤ)
  by_cases hz : z = base + (m : ℤ)
  · subst hz; rw [Function.update_self]; dsimp only [stackPushPref]
    split_ifs
    · omega
    · exact (encodeWordStack_none_of_ge L fs (by dsimp only [base]; omega)).symm
  · rw [Function.update_of_ne hz]; dsimp only [stackPushPref]; split_ifs <;> first | rfl | omega

private lemma encodeWordStack_none_of_gt {M : SpaceTM Bool} (L : ℕ)
    (fs : List (List (CfgCell M))) {bound : ℕ} (hb : fs.length * (L + 1) ≤ bound)
    (hb1 : 1 ≤ bound) {z : ℤ} (hz : (bound : ℤ) < |z|) :
    encodeWordStack (M := M) L fs z = none := by
  induction fs with
  | nil =>
    dsimp only [encodeWordStack]
    exact ite_eq_right fun h ↦ by rcases abs_cases z with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  | cons w fs ih =>
    simp only [List.length_cons] at hb
    have hprev : fs.length * (L + 1) + (L + 1) ≤ bound := by rw [Nat.succ_mul] at hb; omega
    dsimp only [encodeWordStack]
    split_ifs <;> first | (rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> omega) | exact ih (by omega)

private lemma stackPushPref_none_of_gt {M : SpaceTM Bool} (L : ℕ)
    (fs : List (List (CfgCell M))) (w : List (CfgCell M)) {m bound : ℕ}
    (hb : fs.length * (L + 1) + m ≤ bound) (hb1 : 1 ≤ bound) {z : ℤ} (hz : (bound : ℤ) < |z|) :
    stackPushPref L fs w m z = none := by
  dsimp only [stackPushPref]
  split_ifs
  · rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · exact encodeWordStack_none_of_gt L fs (by omega) hb1 hz

/-- Register program pushing the configuration word on tape `xT` onto word stack `stkT`. -/
def pushCfgWord {M : SpaceTM Bool} {k : ℕ} (xT stkT : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (.act fun r _ w ↦ (r, w, .stay, fun j ↦ if j = xT ∨ j = stkT then .right else .stay))
    (.seq (.whileLoop (fun _ _ w ↦ decide (w xT ≠ some (.inl .sep)))
        (.act fun r _ w ↦ (r, Function.update w stkT (w xT), .stay,
          fun j ↦ if j = xT ∨ j = stkT then .right else .stay)))
      (.seq (.act fun r _ w ↦ (r, Function.update w stkT (some (.inl .sep)), .stay,
          fun j ↦ if j = xT then .left else .stay))
        (walkBackCfgSep xT)))

/-- Correctness and space bound for `pushCfgWord`. -/
lemma exec_pushCfgWord {M : SpaceTM Bool} {k : ℕ} (xT stkT : Fin k) (hne : xT ≠ stkT)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input} {bound L : ℕ}
    {w : List (CfgCell M)} {fs : List (List (CfgCell M))}
    (hwLen : w.length = L) (hbL : L + 1 ≤ bound) (hbStk : (fs.length + 1) * (L + 1) ≤ bound)
    (hsp : st.UsesSpace bound) (hx : HasCfgWordAt st xT w)
    (hstk : HasWordStackAt st stkT L fs) :
    ∃ st' steps, (pushCfgWord xT stkT).Exec input (r, st) (r, st') steps bound ∧
      HasCfgWordAt st' xT w ∧ HasWordStackAt st' stkT L (w :: fs) ∧
      OnlyModifies₂ xT stkT st st' ∧ st'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := by omega
  set base : ℤ := ((fs.length * (L + 1) : ℕ) : ℤ)
  have hbase_le : fs.length * (L + 1) + L + 1 ≤ bound := by nlinarith
  let f0 : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r' _ w' ↦
    (r', w', .stay, fun j ↦ if j = xT ∨ j = stkT then .right else .stay)
  let s0 := st.apply (f0.toTapeAction r)
  have hs0_w : ∀ j, s0.work j = st.work j := fun j ↦ by
    funext z; simp [s0, f0, Function.update_eq_self]
  have hs0_px : s0.workPos xT = 0 := by simp [s0, f0, hx.1]
  have hs0_ps : s0.workPos stkT = base := by simp [s0, f0, hstk.1, base]
  have hact0 := exec_act₂ xT stkT f0 hsp rfl rfl (fun j h1 h2 ↦ by simp [f0, h1, h2])
    ⟨by rw [hs0_px]; simp, fun z hz ↦ by rw [hs0_w]; exact (hsp xT).2 z hz⟩
    ⟨by rw [hs0_ps, abs_of_nonneg (by dsimp only [base]; omega)]; dsimp only [base]; omega,
     fun z hz ↦ by rw [hs0_w]; exact (hsp stkT).2 z hz⟩
  let fStep : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r' _ w' ↦
    (r', Function.update w' stkT (w' xT), .stay,
      fun j ↦ if j = xT ∨ j = stkT then .right else .stay)
  let Inv : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ m ≤ L, rs.1 = r ∧ rs.2.workPos xT = (m : ℤ) ∧ rs.2.workPos stkT = base + (m : ℤ) ∧
      rs.2.work xT = encodeCfgWord w ∧ rs.2.work stkT = stackPushPref L fs w m ∧
      OnlyModifies₂ xT stkT s0 rs.2 ∧ rs.2.UsesSpace bound
  let Φ : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ :=
    fun rs ↦ 2 * (L - (rs.2.workPos xT).toNat)
  have hstep : ∀ rs, Inv rs →
      decide ((fun j ↦ rs.2.work j (rs.2.workPos j)) xT ≠ some (.inl .sep)) = true →
      ∃ rs' steps, (RegProg.act fStep).Exec input rs rs' steps bound ∧
        Inv rs' ∧ steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r1, s1⟩ ⟨m, hm, hr1, hpx, hps, hwx, hws, hm1, hsp1⟩ hcond
    dsimp only at hr1 hpx hps hwx hws hm1 hsp1 hcond
    have hmlt : m < L := by
      by_contra hge; have hmeq : m = L := by omega
      have hsep : s1.work xT (s1.workPos xT) = some (.inl .sep) := by
        rw [hpx, hwx, hmeq, ← hwLen, encodeCfgWord_sep_right]
      simp [hsep] at hcond
    have hm_w : m < w.length := by omega
    have hread : s1.work xT (s1.workPos xT) = some (.inr (w[m]'hm_w)) := by
      rw [hpx, hwx]; exact encodeCfgWord_nat w hm_w
    let s2 := s1.apply (fStep.toTapeAction r1)
    have hs2_px : s2.workPos xT = ((m + 1 : ℕ) : ℤ) := by simp [s2, fStep, hpx]
    have hs2_ps : s2.workPos stkT = base + ((m + 1 : ℕ) : ℤ) := by simp [s2, fStep, hps]; ring
    have hs2_wx : s2.work xT = encodeCfgWord w := by
      funext z; simp [s2, fStep, hne, Function.update_eq_self, hwx]
    have hs2_ws : s2.work stkT = stackPushPref L fs w (m + 1) := by
      simp only [s2, TapeState.apply_work, RegTapeAction.toTapeAction_apply, fStep,
        Function.update_self, hps, hws, hread]
      exact update_stackPushPref_inc L fs w hm_w
    have ha := exec_act₂ xT stkT fStep hsp1 rfl rfl (fun j h1 h2 ↦ by simp [fStep, h1, h2])
      ⟨by rw [hs2_px, abs_of_nonneg (by omega)]; omega,
       fun z hz ↦ by rw [hs2_wx, ← hwx]; exact (hsp1 xT).2 z hz⟩
      ⟨by rw [hs2_ps, abs_of_nonneg (by dsimp only [base]; omega)]; dsimp only [base]; omega,
       fun z hz ↦ by rw [hs2_ws]; exact stackPushPref_none_of_gt L fs w (by omega) hb1 hz⟩
    exact ⟨(r1, s2), 1, ha.1,
      ⟨m + 1, by omega, hr1, hs2_px, hs2_ps, hs2_wx, hs2_ws, hm1.trans ha.2.1, ha.2.2⟩,
      by dsimp only [Φ]; rw [hpx, hs2_px]; omega⟩
  rcases RegProg.Exec.while_potential
      (cond := fun _ _ w' ↦ decide (w' xT ≠ some (.inl .sep)))
      (body := RegProg.act fStep) Inv Φ
      (fun _ ⟨_, _, _, _, _, _, _, _, h⟩ ↦ h) hstep (2 * L) (r, s0) (by simp [Φ, hs0_px])
      ⟨0, Nat.zero_le _, rfl, hs0_px, by simpa using hs0_ps, (hs0_w xT).trans hx.2,
        by rw [hs0_w stkT, hstk.2, stackPushPref_zero], OnlyModifies₂.refl xT stkT s0, hact0.2.2⟩
    with ⟨⟨r1, s1⟩, _, he1, ⟨m, hm, hr1, hpx1, hps1, hwx1, hws1, hm1, hsp1⟩, hfalse1, _⟩
  dsimp only at hr1 hpx1 hps1 hwx1 hws1 hm1 hsp1 hfalse1; subst r1
  have hmL : m = L := by
    by_contra hneL
    have hread : s1.work xT (s1.workPos xT) = some (.inr (w[m]'(by omega))) := by
      rw [hpx1, hwx1]; exact encodeCfgWord_nat w (by omega)
    simp [hread] at hfalse1
  subst m
  let fEnd : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r' _ w' ↦
    (r', Function.update w' stkT (some (.inl .sep)), .stay, fun j ↦ if j = xT then .left else .stay)
  let s2 := s1.apply (fEnd.toTapeAction r)
  have hs2_px : s2.workPos xT = (L : ℤ) - 1 := by simp [s2, fEnd, hpx1]; ring
  have hs2_ps : s2.workPos stkT = (((fs.length + 1) * (L + 1) : ℕ) : ℤ) - 1 := by
    simp only [s2, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, fEnd, hne.symm,
      ↓reduceIte, HeadMove.toInt_stay, add_zero, hps1, base]
    rw [Nat.succ_mul]; push_cast; ring
  have hs2_wx : s2.work xT = encodeCfgWord w := by
    funext z; simp [s2, fEnd, hne, Function.update_eq_self, hwx1]
  have hs2_ws : s2.work stkT = encodeWordStack L (w :: fs) := by
    simp only [s2, TapeState.apply_work, RegTapeAction.toTapeAction_apply, fEnd,
      Function.update_self, hps1, hws1]
    exact update_stackPushPref_sep L fs w
  have hact2 := exec_act₂ xT stkT fEnd hsp1 rfl rfl (fun j h1 h2 ↦ by simp [fEnd, h1, h2])
    ⟨by rw [hs2_px, abs_le]; constructor <;> omega,
     fun z hz ↦ by rw [hs2_wx, ← hwx1]; exact (hsp1 xT).2 z hz⟩
    ⟨by rw [hs2_ps, abs_le]; constructor <;> omega,
     fun z hz ↦ by rw [hs2_ws]; exact encodeWordStack_none_of_gt L (w :: fs) hbStk hb1 hz⟩
  rcases exec_walkBackCfgSep xT hb1 hact2.2.2 (encodeCfgWord w) hs2_wx (encodeCfgWord_sep_left w)
      hs2_px (fun m hm ↦ encodeCfgWord_ne_sep w (by omega)) (by omega) (r := r) with
    ⟨s3, _, he3, hpx3, hwx3, hm3, hsp3⟩
  exact ⟨s3, _, hact0.1.seq (he1.seq (hact2.1.seq he3)),
    ⟨hpx3, hwx3⟩, ⟨(hm3.2 stkT hne.symm).2.trans hs2_ps, (hm3.2 stkT hne.symm).1.trans hs2_ws⟩,
    hact0.2.1.trans (hm1.trans (hact2.2.1.trans hm3.onlyModifies₂_left)), hsp3⟩

private def wordMergeTape {M : SpaceTM Bool} (wOld w : List (CfgCell M)) (m : ℕ) (z : ℤ) :
    Option (CfgSym M) :=
  if 0 ≤ z ∧ z < (m : ℤ) then encodeCfgWord wOld z else encodeCfgWord w z

private lemma wordMergeTape_len {M : SpaceTM Bool} {wOld w : List (CfgCell M)}
    (hlen : wOld.length = w.length) : wordMergeTape wOld w w.length = encodeCfgWord wOld := by
  funext z; dsimp only [wordMergeTape]; split_ifs with h
  · rfl
  · by_cases hneg : z = -1
    · subst hneg; rw [encodeCfgWord_sep_left, encodeCfgWord_sep_left]
    · by_cases hR : z = (w.length : ℤ)
      · subst hR; rw [encodeCfgWord_sep_right, ← hlen, encodeCfgWord_sep_right]
      · rw [encodeCfgWord_none_of_out w (by omega), encodeCfgWord_none_of_out wOld (by omega)]

private lemma wordMergeTape_zero {M : SpaceTM Bool} (wOld w : List (CfgCell M)) :
    wordMergeTape wOld w 0 = encodeCfgWord w := by
  funext z; dsimp only [wordMergeTape]; split_ifs <;> first | rfl | omega

private lemma update_wordMergeTape_dec {M : SpaceTM Bool} (wOld w : List (CfgCell M)) {m : ℕ}
    (hm : m < w.length) :
    Function.update (wordMergeTape wOld w (m + 1)) (m : ℤ) (some (.inr (w[m]'hm))) =
      wordMergeTape wOld w m := by
  funext z; by_cases hz : z = (m : ℤ)
  · subst hz; rw [Function.update_self]; dsimp only [wordMergeTape]
    split_ifs
    · omega
    · exact (encodeCfgWord_nat w hm).symm
  · rw [Function.update_of_ne hz]; dsimp only [wordMergeTape]; split_ifs <;> first | rfl | omega

/-- Register program popping the top configuration word from `stkT` onto tape `xT`. -/
def popCfgWord {M : SpaceTM Bool} {k : ℕ} (stkT xT : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (.actOne xT fun r sym ↦ (r, sym, .right))
    (.seq (.whileLoop (fun _ _ w ↦ decide (w xT ≠ some (.inl .sep)))
        (.actOne xT fun r sym ↦ (r, sym, .right)))
      (.seq (.act fun r _ w ↦ (r, Function.update w stkT none, .stay,
          fun j ↦ if j = stkT ∨ j = xT then .left else .stay))
        (.whileLoop (fun _ _ w ↦ decide (w stkT ≠ some (.inl .sep)))
          (.act fun r _ w ↦
            (r, Function.update (Function.update w xT (w stkT)) stkT none, .stay,
             fun j ↦ if j = stkT ∨ j = xT then .left else .stay)))))

/-- Correctness and space bound for `popCfgWord`. -/
lemma exec_popCfgWord {M : SpaceTM Bool} {k : ℕ} (stkT xT : Fin k) (hne : stkT ≠ xT)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input} {bound L : ℕ}
    {w wOld : List (CfgCell M)} {fs : List (List (CfgCell M))}
    (hwLen : w.length = L) (hwOldLen : wOld.length = L)
    (hbL : L + 1 ≤ bound) (hbStk : (fs.length + 1) * (L + 1) ≤ bound)
    (hsp : st.UsesSpace bound) (hstk : HasWordStackAt st stkT L (w :: fs))
    (hx : HasCfgWordAt st xT wOld) :
    ∃ st' steps, (popCfgWord stkT xT).Exec input (r, st) (r, st') steps bound ∧
      HasWordStackAt st' stkT L fs ∧ HasCfgWordAt st' xT w ∧
      OnlyModifies₂ stkT xT st st' ∧ st'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := by omega
  set base : ℤ := ((fs.length * (L + 1) : ℕ) : ℤ)
  have hbase_le : fs.length * (L + 1) + L + 1 ≤ bound := by nlinarith
  have hact0 := RegProg.Exec.actOne xT
    (fun (r' : CfgReg M) (sym : Option (CfgSym M)) ↦ (r', sym, HeadMove.right))
    (r := r) hsp (by rw [hx.1]; simp) (Or.inr (hsp xT).1)
  dsimp only at hact0
  set s0 : TapeState k Bool (CfgSym M) input :=
    ⟨st.inPos, st.inPos_le,
     Function.update st.work xT (Function.update (st.work xT) (st.workPos xT)
       (st.work xT (st.workPos xT))),
     Function.update st.workPos xT (st.workPos xT + HeadMove.right.toInt)⟩
  let InvR : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ m ≤ L, rs.1 = r ∧ rs.2.workPos xT = (m : ℤ) ∧ rs.2.work xT = encodeCfgWord wOld ∧
      OnlyModifies xT s0 rs.2 ∧ rs.2.UsesSpace bound
  let ΦR : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ :=
    fun rs ↦ 2 * (L - (rs.2.workPos xT).toNat)
  have hstepR : ∀ rs, InvR rs →
      decide ((fun j ↦ rs.2.work j (rs.2.workPos j)) xT ≠ some (.inl .sep)) = true →
      ∃ rs' steps, (RegProg.actOne xT fun r' sym ↦ (r', sym, .right)).Exec input rs rs' steps
          bound ∧ InvR rs' ∧ steps + 1 + ΦR rs' ≤ ΦR rs := by
    rintro ⟨r1, s1⟩ ⟨m, hm, hr1, hpx, hwx, hm1, hsp1⟩ hcond
    dsimp only at hr1 hpx hwx hm1 hsp1 hcond
    have hmlt : m < L := by
      by_contra hge; have hmeq : m = L := by omega
      have hsep : s1.work xT (s1.workPos xT) = some (.inl .sep) := by
        rw [hpx, hwx, hmeq, ← hwOldLen, encodeCfgWord_sep_right]
      simp [hsep] at hcond
    have ha := RegProg.Exec.actOne xT
      (fun (r' : CfgReg M) (sym : Option (CfgSym M)) ↦ (r', sym, HeadMove.right))
      (r := r1) hsp1 (by rw [hpx, HeadMove.toInt_right, abs_of_nonneg (by omega)]; omega)
      (Or.inr (hsp1 xT).1)
    dsimp only at ha
    exact ⟨_, 1, ha.1, ⟨m + 1, by omega, hr1, by simp [hpx], by simp [hwx],
      hm1.trans ha.2.2, ha.2.1⟩, by dsimp only [ΦR]; simp [hpx]; omega⟩
  rcases RegProg.Exec.while_potential
      (cond := fun _ _ w' ↦ decide (w' xT ≠ some (.inl .sep)))
      (body := RegProg.actOne xT fun r' sym ↦ (r', sym, .right)) InvR ΦR
      (fun _ ⟨_, _, _, _, _, _, h⟩ ↦ h) hstepR (2 * L) (r, s0) (by simp [ΦR, s0, hx.1])
      ⟨0, Nat.zero_le _, rfl, by simp [s0, hx.1], by simp [s0, hx.2],
        OnlyModifies.refl xT s0, hact0.2.1⟩ with
    ⟨⟨r1, s1⟩, _, he1, ⟨m1, hm1_le, hr1, hpx1, hwx1, hm1, hsp1⟩, hfalse1, _⟩
  dsimp only at hr1 hpx1 hwx1 hm1 hsp1 hfalse1; subst r1
  have hm1L : m1 = L := by
    by_contra hneL
    have hread : s1.work xT (s1.workPos xT) = some (.inr (wOld[m1]'(by omega))) := by
      rw [hpx1, hwx1]; exact encodeCfgWord_nat wOld (by omega)
    simp [hread] at hfalse1
  subst m1
  have hm01 : OnlyModifies xT st s1 := hact0.2.2.trans hm1
  have hs1_ps : s1.workPos stkT = base + (L : ℤ) := by
    rw [(hm01.2 stkT hne).2, hstk.1]; simp only [List.length_cons, base, Nat.succ_mul]
    push_cast; ring
  have hs1_ws : s1.work stkT = encodeWordStack L (w :: fs) := (hm01.2 stkT hne).1.trans hstk.2
  let fDrop : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r' _ w' ↦
    (r', Function.update w' stkT none, .stay, fun j ↦ if j = stkT ∨ j = xT then .left else .stay)
  let s2 := s1.apply (fDrop.toTapeAction r)
  have hs2_px : s2.workPos xT = (L : ℤ) - 1 := by simp [s2, fDrop, hpx1]; ring
  have hs2_ps : s2.workPos stkT = base + (L : ℤ) - 1 := by simp [s2, fDrop, hs1_ps]; ring
  have hs2_wx : s2.work xT = wordMergeTape wOld w L := by
    rw [← hwLen, wordMergeTape_len (hwOldLen.trans hwLen.symm)]
    funext z; simp [s2, fDrop, hne.symm, Function.update_eq_self, hwx1]
  have hs2_ws : s2.work stkT = stackPushPref L fs w L := by
    simp only [s2, TapeState.apply_work, RegTapeAction.toTapeAction_apply, fDrop,
      Function.update_self, hs1_ps, hs1_ws]
    exact update_encodeWordStack_erase_sep L fs w
  have hact2 := exec_act₂ stkT xT fDrop hsp1 rfl rfl (fun j h1 h2 ↦ by simp [fDrop, h1, h2])
    ⟨by rw [hs2_ps, abs_le]; constructor <;> dsimp only [base] <;> omega,
     fun z hz ↦ by rw [hs2_ws]; exact stackPushPref_none_of_gt L fs w (by omega) hb1 hz⟩
    ⟨by rw [hs2_px, abs_le]; constructor <;> omega,
     fun z hz ↦ by
       rw [hs2_wx, ← hwLen, wordMergeTape_len (hwOldLen.trans hwLen.symm)]
       exact encodeCfgWord_none_of_gt wOld (by omega) hz⟩
  let fPop : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r' _ w' ↦
    (r', Function.update (Function.update w' xT (w' stkT)) stkT none, .stay,
      fun j ↦ if j = stkT ∨ j = xT then .left else .stay)
  let InvP : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ m ≤ L, rs.1 = r ∧ rs.2.workPos xT = (m : ℤ) - 1 ∧ rs.2.workPos stkT = base + (m : ℤ) - 1 ∧
      rs.2.work xT = wordMergeTape wOld w m ∧ rs.2.work stkT = stackPushPref L fs w m ∧
      OnlyModifies₂ stkT xT s2 rs.2 ∧ rs.2.UsesSpace bound
  let ΦP : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ :=
    fun rs ↦ 2 * (rs.2.workPos xT + 1).toNat
  have hstepP : ∀ rs, InvP rs →
      decide ((fun j ↦ rs.2.work j (rs.2.workPos j)) stkT ≠ some (.inl .sep)) = true →
      ∃ rs' steps, (RegProg.act fPop).Exec input rs rs' steps bound ∧
        InvP rs' ∧ steps + 1 + ΦP rs' ≤ ΦP rs := by
    rintro ⟨r3, s3⟩ ⟨m, hm, hr3, hpx3, hps3, hwx3, hws3, hm3, hsp3⟩ hcond
    dsimp only at hr3 hpx3 hps3 hwx3 hws3 hm3 hsp3 hcond
    cases m with
    | zero =>
      have hsep : s3.work stkT (s3.workPos stkT) = some (.inl .sep) := by
        rw [hps3, hws3, stackPushPref_zero]
        simpa [base] using encodeWordStack_top_sep (M := M) L fs
      simp [hsep] at hcond
    | succ m' =>
      have hm'_w : m' < w.length := by omega
      have hps_eq : s3.workPos stkT = base + (m' : ℤ) := by rw [hps3]; push_cast; ring
      have hpx_eq : s3.workPos xT = (m' : ℤ) := by rw [hpx3]; push_cast; ring
      have hread : s3.work stkT (s3.workPos stkT) = some (.inr (w[m']'hm'_w)) := by
        rw [hps_eq, hws3]; dsimp only [stackPushPref]
        split_ifs with hc
        · congr 2; dsimp only [base]; simp
        · exfalso; apply hc; dsimp only [base]; exact ⟨by omega, by omega, by simpa using hm'_w⟩
      let s4 := s3.apply (fPop.toTapeAction r3)
      have hs4_px : s4.workPos xT = (m' : ℤ) - 1 := by simp [s4, fPop, hpx_eq]; ring
      have hs4_ps : s4.workPos stkT = base + (m' : ℤ) - 1 := by simp [s4, fPop, hps_eq]; ring
      have hs4_wx : s4.work xT = wordMergeTape wOld w m' := by
        simp only [s4, TapeState.apply_work, RegTapeAction.toTapeAction_apply, fPop,
          Function.update_of_ne hne.symm, Function.update_self, hpx_eq, hwx3, hread]
        exact update_wordMergeTape_dec wOld w hm'_w
      have hs4_ws : s4.work stkT = stackPushPref L fs w m' := by
        simp only [s4, TapeState.apply_work, RegTapeAction.toTapeAction_apply, fPop,
          Function.update_self, hps_eq, hws3]
        exact update_stackPushPref_dec L fs w m'
      have ha := exec_act₂ stkT xT fPop hsp3 rfl rfl (fun j h1 h2 ↦ by simp [fPop, h1, h2])
        ⟨by rw [hs4_ps, abs_le]; constructor <;> dsimp only [base] <;> omega,
         fun z hz ↦ by rw [hs4_ws]; exact stackPushPref_none_of_gt L fs w (by omega) hb1 hz⟩
        ⟨by rw [hs4_px, abs_le]; constructor <;> omega,
         fun z hz ↦ by
           rw [hs4_wx]; dsimp only [wordMergeTape]; split_ifs
           · exact encodeCfgWord_none_of_gt wOld (by omega) hz
           · exact encodeCfgWord_none_of_gt w (by omega) hz⟩
      exact ⟨(r3, s4), 1, ha.1,
        ⟨m', by omega, hr3, hs4_px, hs4_ps, hs4_wx, hs4_ws, hm3.trans ha.2.1, ha.2.2⟩,
        by dsimp only [ΦP]; rw [hpx3, hs4_px]; omega⟩
  rcases RegProg.Exec.while_potential
      (cond := fun _ _ w' ↦ decide (w' stkT ≠ some (.inl .sep)))
      (body := RegProg.act fPop) InvP ΦP
      (fun _ ⟨_, _, _, _, _, _, _, _, h⟩ ↦ h) hstepP (2 * L) (r, s2)
      (by simp only [ΦP, hs2_px]; ring_nf; omega)
      ⟨L, le_rfl, rfl, hs2_px, hs2_ps, hs2_wx, hs2_ws, OnlyModifies₂.refl stkT xT s2, hact2.2.2⟩
    with ⟨⟨r3, s3⟩, _, he3, ⟨m3, hm3_le, hr3, hpx3, hps3, hwx3, hws3, hm3, hsp3⟩, hfalse3, _⟩
  dsimp only at hr3 hpx3 hps3 hwx3 hws3 hm3 hsp3 hfalse3; subst r3
  have hm30 : m3 = 0 := by
    by_contra hne0; obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have hps_eq : s3.workPos stkT = base + (m' : ℤ) := by rw [hps3]; push_cast; ring
    have hm'_w : m' < w.length := by omega
    have hread : s3.work stkT (s3.workPos stkT) = some (.inr (w[m']'hm'_w)) := by
      rw [hps_eq, hws3]; dsimp only [stackPushPref]
      split_ifs with hc
      · congr 2; dsimp only [base]; simp
      · exfalso; apply hc; dsimp only [base]; exact ⟨by omega, by omega, by simpa using hm'_w⟩
    simp [hread] at hfalse3
  subst m3
  exact ⟨s3, _, hact0.1.seq (he1.seq (hact2.1.seq he3)),
    ⟨by simpa [base] using hps3, hws3.trans (stackPushPref_zero L fs w)⟩,
    ⟨by simpa using hpx3, hwx3.trans (wordMergeTape_zero wOld w)⟩,
    hm01.onlyModifies₂_right.trans (hact2.2.1.trans hm3), hsp3⟩

private theorem witness_savitchStackPrimitives (M : SpaceTM Bool) :
    encodeBitStack (M := M) [] 0 = none ∧
    encodeBitStack (M := M) [true] 0 = some (.inl (.bit true)) :=
  ⟨encodeBitStack_zero_nil, encodeBitStack_top_cons true []⟩

end PaperLib.Computability.SchaeferHolantKernel
