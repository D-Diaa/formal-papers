/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Protocols.MPC.Composition.Hybrid
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridProg
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential

/-!
# Executions in the ideal oblivious-transfer world are deterministic

In the ideal world `otWorld M` of the single 1-out-of-2 oblivious transfer every oracle call
returns the deterministic answer `otOutputs q` of its query tuple `q`. Hence the run of any
protocol steps over `otSpec M` from fixed local states is one fixed transcript,
`otWorldTranscript steps st`, and the kernel program of a composition on the ideal joint
distributions of the subprotocols is the simulator expansion of that one transcript.

## Main definitions

* `otWorldTranscript`: the deterministic transcript of protocol steps in `otWorld M`.
* `roundEnvProgIdealAns`: the program `Composition.roundEnvProg` in which every oracle round
  delivers the ideal answers `otOutputs q` in place of the answers drawn from the kernel.

## Main results

* `evalWith_otWorld`, `runProg_otWorld`: the run of protocol steps in `otWorld M` is the point
  mass at `otWorldTranscript`.
* `eval_kernelProg_otWorld`: the kernel program on the ideal joint distributions of the
  subprotocols is the simulator expansion (`expandSimSteps`) of the fixed transcript.
* `snd_eq_otOutputs_of_mem_support_idealJoint`: the ideal joint distributions only answer
  `otOutputs q`.
* `eval_roundEnvProg_of_ideal_answers`: for a kernel whose answers are almost surely ideal, the
  hybrid-hop environment `roundEnvProg` has the distribution of `roundEnvProgIdealAns`.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open Cslib.Crypto.Protocols.MPC.Composition

/-! ### The deterministic transcript -/

/-- The deterministic transcript of `steps` from the states `st` in the ideal world `otWorld M`:
every oracle round delivers the answers `otOutputs q` of its query tuple `q`. -/
@[expose] def otWorldTranscript {M : Type} {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m (otSpec M)} (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    (i : Fin m) → sc.Received i :=
  match steps with
  | .done _ => fun _ => ()
  | .message (sender := s₀) send next =>
    let r_head : (i : Fin m) → _ := Round.deliverMessage (send (st s₀))
    let r_tail := otWorldTranscript next (fun i => (st i, r_head i))
    fun i => (r_head i, r_tail i)
  | .oracle (parties := parties) query next =>
    let r_head : (i : Fin m) → _ :=
      Round.deliverOracle parties (otOutputs fun s => query s (st (parties s)))
    let r_tail := otWorldTranscript next (fun i => (st i, r_head i))
    fun i => (r_head i, r_tail i)

/-- The run of `steps` in the ideal transfer world `otWorld M` is the point mass at the
deterministic transcript `otWorldTranscript steps st`. -/
theorem evalWith_otWorld {M : Type} {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m (otSpec M)} (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    steps.evalWith (otWorld M) st = PMF.pure (otWorldTranscript steps st) := by
  induction steps with
  | done output => rfl
  | message send next ih =>
    simp only [Steps.evalWith_message, ih, PMF.pure_map]
    rfl
  | oracle query next ih =>
    simp only [Steps.evalWith_oracle, otWorld, otFunctionality, Functionality.ofDeterministic,
      ProbComp.eval_pure, PMF.pure_bind, ih, PMF.pure_map]
    rfl

/-- The program `steps.runProg (otWorld M) st` is the point mass at `otWorldTranscript steps st`.
-/
theorem runProg_otWorld {M : Type} {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m (otSpec M)} (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    ProbComp.eval (steps.runProg (otWorld M) st) = PMF.pure (otWorldTranscript steps st) := by
  rw [Steps.eval_runProg, evalWith_otWorld]

/-! ### The kernel program on the ideal joint distributions -/

/-- **The kernel program on ideal transfer joints is the expansion of one fixed transcript.** The
kernel program of a composition, drawing every oracle round from the ideal joint distribution
`idealJoint (otWorld M op) J (S₂ op J) q` of the subprotocol simulators `S₂`, has the
distribution of the simulator expansion `expandSimSteps` of the deterministic transcript
`otWorldTranscript steps st`, together with the outputs on that transcript. -/
theorem eval_kernelProg_otWorld {M : Type} {m : ℕ} {spec₂ : MultiOracleSpec}
    {Coins₂ : Unit → Fin 2 → Type} {sc₂ : Unit → Schedule 2 spec₂}
    (S₂ : (op : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ op) (OTIn M) (Coins₂ op) (OTOut M) J)
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc : Schedule m (otSpec M)}
    (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    ProbComp.eval (kernelProg (fun op J q => idealJoint (otWorld M op) J (S₂ op J) q) I steps st) =
      (ProbComp.eval (expandSimSteps S₂ I steps (I.restrict st)
          (I.restrict (otWorldTranscript steps st)))).map
        fun sub => (sub, fun i => steps.outputAt i (st i) (otWorldTranscript steps st i)) := by
  rw [eval_kernelProg, ← evalWith_bind_expandSimSteps_eq_kernelRun, evalWith_otWorld,
    PMF.pure_bind]

/-- The ideal joint distribution of the transfer only answers `otOutputs q`. -/
theorem snd_eq_otOutputs_of_mem_support_idealJoint {M : Type} {spec₂ : MultiOracleSpec}
    {Coins₂ : Fin 2 → Type} {sc₂ : Schedule 2 spec₂} {J : Finset (Fin 2)}
    (S : CoalitionSimulator sc₂ (OTIn M) Coins₂ (OTOut M) J) (q : (i : Fin 2) → OTIn M i)
    {r : ((s : J) → PartyView (OTIn M) Coins₂ sc₂ s) × ((i : Fin 2) → OTOut M i)}
    (hr : r ∈ (ProbComp.eval (idealJoint (otFunctionality M) J S q)).support) :
    r.2 = otOutputs q := by
  simp only [eval_idealJoint, otFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
    PMF.pure_bind, PMF.support_map, Set.mem_image] at hr
  obtain ⟨v, -, rfl⟩ := hr
  rfl

/-! ### Hybrid-hop environments with ideal answers -/

section RoundEnv

variable {M : Type} {m : ℕ} {spec₂ : MultiOracleSpec}
  {sc₂ : (op : (otSpec M).Op) → Schedule ((otSpec M).arity op) spec₂}
  {Coins₂ : (op : (otSpec M).Op) → Fin ((otSpec M).arity op) → Type}

/-- The environment `roundEnvProg W₁ S₂ ν I steps j st D` of the `j`-th hybrid hop, over the
transfer oracle `otSpec M`, in which every oracle round before the challenged one draws the views
of the corrupted slots from the kernel `ν` but delivers the ideal answers `otOutputs q` of its
query tuple `q` in place of the answers drawn from `ν`. -/
@[expose] noncomputable def roundEnvProgIdealAns (W₁ : MultiOracleWorld (otSpec M))
    (S₂ : (op : (otSpec M).Op) → (J : Finset (Fin ((otSpec M).arity op))) →
      CoalitionSimulator (sc₂ op) ((otSpec M).Query op) (Coins₂ op) ((otSpec M).Answer op) J)
    (ν : (op : (otSpec M).Op) → (J : Finset (Fin ((otSpec M).arity op))) →
      ((s : Fin ((otSpec M).arity op)) → (otSpec M).Query op s) →
      ProbComp (((s : J) → PartyView ((otSpec M).Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin ((otSpec M).arity op)) → (otSpec M).Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m (otSpec M)}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.1 ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.1) × ((i : Fin m) → Out i) →
        ProbComp Bool) :
    ProbComp (Bool ⊕ RoundChallenge sc₂ Coins₂) :=
  match steps, j with
  | .done output, _ =>
    Sum.inl <$> D (fun _ => ((), ()), fun i => output i (st i))
  | .message (sender := s₀) (receiver := r₀) send next, j =>
    roundEnvProgIdealAns W₁ S₂ ν I next j
      (fun i => (st i, Round.deliverMessage (send (st s₀)) i))
      fun res => D (fun i : I => ((res.1 i).1,
        (Round.deliverMessage (spec := spec₂) (sender := s₀) (receiver := r₀)
          (send (st s₀)) i.1, (res.1 i).2)), res.2)
  | .oracle (op := op) (parties := parties) query next, 0 =>
    pure (Sum.inr
      { op := op
        coalition := subCoalition parties I
        query := fun s => query s (st (parties s))
        guess := roundDistinguisher W₁ S₂ I next st D })
  | .oracle (op := op) (parties := parties) query next, j + 1 => do
    let r ← ν op (subCoalition parties I) fun s => query s (st (parties s))
    roundEnvProgIdealAns W₁ S₂ ν I next j
      (fun i => (st i,
        Round.deliverOracle parties (otOutputs fun s => query s (st (parties s))) i))
      fun res => D (fun i : I =>
        ((pushTupleRestrict parties I (fun s => (r.1 s).coins) i, (res.1 i).1),
          Schedule.Received.append
            (pushScheduleReceivedRestrict parties I (sc₂ op)
              (fun s => (r.1 s).received) i)
            (res.1 i).2),
        res.2)

/-- Two continuations that agree on the support of a `PMF` give the same bind. -/
private theorem pmf_bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]

/-- **Deterministic answers in the hybrid-hop environment.** If every answer drawn from the kernel
`ν` is almost surely the ideal answer `otOutputs q` of its query tuple `q` (as for the ideal joint
distributions, `snd_eq_otOutputs_of_mem_support_idealJoint`), then the environment `roundEnvProg`
of the `j`-th hybrid hop has the distribution of `roundEnvProgIdealAns`, which delivers
`otOutputs q` at every oracle round. -/
theorem eval_roundEnvProg_of_ideal_answers (W₁ : MultiOracleWorld (otSpec M))
    (S₂ : (op : (otSpec M).Op) → (J : Finset (Fin ((otSpec M).arity op))) →
      CoalitionSimulator (sc₂ op) ((otSpec M).Query op) (Coins₂ op) ((otSpec M).Answer op) J)
    (ν : (op : (otSpec M).Op) → (J : Finset (Fin ((otSpec M).arity op))) →
      ((s : Fin ((otSpec M).arity op)) → (otSpec M).Query op s) →
      ProbComp (((s : J) → PartyView ((otSpec M).Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin ((otSpec M).arity op)) → (otSpec M).Answer op s)))
    (hν : ∀ op J q r, r ∈ (ProbComp.eval (ν op J q)).support → r.2 = otOutputs q)
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m (otSpec M)}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.1 ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.1) × ((i : Fin m) → Out i) →
        ProbComp Bool) :
    ProbComp.eval (roundEnvProg W₁ S₂ ν I steps j st D) =
      ProbComp.eval (roundEnvProgIdealAns W₁ S₂ ν I steps j st D) := by
  induction steps generalizing j with
  | done output => rfl
  | @message _ _ s₀ r₀ _ _ send next ih =>
    rw [roundEnvProg, roundEnvProgIdealAns, ih]
  | @oracle _ _ op parties rest query next ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [roundEnvProg, roundEnvProgIdealAns, ProbComp.eval_bind, ProbComp.eval_bind]
      refine pmf_bind_congr_support _ fun r hr => ?_
      obtain ⟨r₁, r₂⟩ := r
      have h₂ : r₂ = otOutputs fun s => query s (st (parties s)) := hν _ _ _ _ hr
      subst h₂
      exact ih _ _ _

end RoundEnv

/-- Non-vacuity: a single ideal bit transfer from the sender's pair `(false, true)` and the
receiver's choice bit `true` has the deterministic transcript delivering `true` to the receiver. -/
example :
    (otWorldTranscript (M := Bool)
        (Steps.oracle (spec := otSpec Bool) (op := ()) (parties := Function.Embedding.refl _)
          (State := fun i : Fin 2 => OTIn Bool i) (Out := fun _ => Unit)
          (fun _ x => x) (.done fun _ _ => ()))
        (Fin.cases (motive := fun i => OTIn Bool i) (false, true) fun _ => true) 1).1 1 rfl =
      true :=
  rfl

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
