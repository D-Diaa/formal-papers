/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTEncoding
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.DyadicSampler

/-!
# Finite encodings and dyadic randomness of the hybrid GMW protocols

Facts about the fixed $\mathrm{OT}_1^2$-hybrid Goldreich–Micali–Wigderson protocols
`gmwOT12Protocol m n k C` and `gmwOT12RandomizedProtocol m coins n k C` that a strict
probabilistic polynomial-time simulator or reduction for them needs:

* **finite encodings**: every message, coin, input and output type of these protocols is finite,
  so all of them can be written by the fixed finite encoding `encFinite`;
* **dyadic randomness**: every coin sampler and every simulator of these protocols draws only
  uniform samples from types of cardinality a power of two, so every distribution involved is
  dyadic (`IsDyadicPMF`) and can be sampled exactly from fair coins.

The dyadic closure rules are proved for the general constructions (independent products,
`composeSim`, `expandSimSteps`, `Protocol.compose`, the coin-tossing wrapper) and then applied to
the building blocks (GMW circuit evaluation, shared multiplication, BCR $\mathrm{OT}_1^4$).

## Main definitions

* `AllMessagesFinite sc`: every message round of `sc` carries a finite type.
* `OuterMessageEncodings.ofFinite`: the `encFinite` encodings of such a schedule's messages.
* `GMWOT12Coins`, `GMWOT12RandomizedCoins`: the per-party coin types of the two protocols.
* `gmwOT12OuterEncoding`, `gmwOT12RandomizedOuterEncoding`: their word encodings.

## Main results

* `AllMessagesFinite.compose`, `allMessagesFinite_gmwOT12Schedule`,
  `allMessagesFinite_gmwOT12RandomizedSchedule`: finiteness of message types.
* `finite_subCoins`, `finite_gmwOT12Coins`, `finite_gmwOT12RandomizedCoins`: finiteness of coins.
* `IsDyadicPMF.pi`, `IsDyadicPMF.piRestrict`, `isDyadicPMF_expandSimSteps`,
  `isDyadicPMF_composeSim`, `isDyadicPMF_compose_sampleCoins`: dyadic closure rules.
* `isDyadicPMF_gmwOT12Sim`, `isDyadicPMF_gmwOT12RandomizedSim`,
  `isDyadicPMF_gmwOT12_sampleCoins`, `isDyadicPMF_gmwOT12Randomized_sampleCoins` (and their
  uniform `exists_*` forms): the simulators and joint coin samplers are dyadic.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Circuits
open Cslib.Crypto.Protocols.MPC.Composition Cslib.Crypto.Protocols.MPC.GMWCircuit
open Turing.MultiTapeTM

/-! ### Finite message types -/

section Finite

variable {m : ℕ} {spec : MultiOracleSpec}

/-- Every message round of `sc` carries a finite message type. -/
@[expose] def AllMessagesFinite (sc : Schedule m spec) : Prop :=
  ∀ (s r : Fin m) (Msg : Type), Round.message s r Msg ∈ sc → Finite Msg

/-- The empty schedule has finite message types. -/
theorem allMessagesFinite_nil : AllMessagesFinite ([] : Schedule m spec) := by
  intro s r Msg h; simp at h

/-- Concatenation preserves finite message types. -/
theorem AllMessagesFinite.append {sc₁ sc₂ : Schedule m spec} (h₁ : AllMessagesFinite sc₁)
    (h₂ : AllMessagesFinite sc₂) : AllMessagesFinite (sc₁ ++ sc₂) := by
  intro s r Msg h
  rcases List.mem_append.1 h with h | h
  exacts [h₁ s r Msg h, h₂ s r Msg h]

/-- Prepending a message round of finite type preserves finite message types. -/
theorem AllMessagesFinite.cons_message {s r : Fin m} {Msg : Type} {sc : Schedule m spec}
    (hM : Finite Msg) (h : AllMessagesFinite sc) :
    AllMessagesFinite (Round.message s r Msg :: sc) := by
  intro s' r' Msg' h'
  rcases List.mem_cons.1 h' with h' | h'
  · cases h'; exact hM
  · exact h s' r' Msg' h'

/-- Prepending an oracle round preserves finite message types. -/
theorem AllMessagesFinite.cons_oracle {op : spec.Op} {parties : Fin (spec.arity op) ↪ Fin m}
    {sc : Schedule m spec} (h : AllMessagesFinite sc) :
    AllMessagesFinite (Round.oracle op parties :: sc) := by
  intro s' r' Msg' h'
  rcases List.mem_cons.1 h' with h' | h'
  · cases h'
  · exact h s' r' Msg' h'

/-- Dropping the first round preserves finite message types. -/
theorem AllMessagesFinite.tail {r₀ : Round m spec} {sc : Schedule m spec}
    (h : AllMessagesFinite (r₀ :: sc)) : AllMessagesFinite sc :=
  fun s r Msg hm => h s r Msg (List.mem_cons_of_mem _ hm)

/-- A schedule with no message rounds has finite message types. -/
theorem allMessagesFinite_of_forall_oracle {sc : Schedule m spec}
    (h : ∀ ρ ∈ sc, ∃ op parties, ρ = Round.oracle op parties) : AllMessagesFinite sc := by
  intro s r Msg hm
  obtain ⟨op, parties, he⟩ := h _ hm
  cases he

/-- Lifting along a party embedding preserves finite message types. -/
theorem AllMessagesFinite.map_embed {k : ℕ} {sc : Schedule k spec} (parties : Fin k ↪ Fin m)
    (h : AllMessagesFinite sc) : AllMessagesFinite (sc.map (Round.embed parties)) := by
  intro s r Msg hm
  obtain ⟨ρ, hρ, he⟩ := List.mem_map.1 hm
  cases ρ with
  | message s₀ r₀ M => cases he; exact h s₀ r₀ _ hρ
  | oracle op p => cases he

/-- Composition with subprotocol schedules of finite message types preserves finite message
types. -/
theorem AllMessagesFinite.compose {spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec.Op) → Schedule (spec.arity op) spec₂} {sc₁ : Schedule m spec}
    (h₁ : AllMessagesFinite sc₁) (h₂ : ∀ op, AllMessagesFinite (sc₂ op)) :
    AllMessagesFinite (Schedule.compose sc₂ sc₁) := by
  induction sc₁ with
  | nil => exact allMessagesFinite_nil
  | cons ρ rest ih =>
    cases ρ with
    | message s r M =>
      exact (ih h₁.tail).cons_message (h₁ s r M List.mem_cons_self)
    | oracle op parties =>
      exact ((h₂ op).map_embed parties).append (ih h₁.tail)

/-- Word encodings of the messages of a schedule whose message types are all finite, each by
`encFinite`. -/
@[expose] noncomputable def OuterMessageEncodings.ofFinite :
    (sc : Schedule m spec) → AllMessagesFinite sc → OuterMessageEncodings sc
  | [], _ => ()
  | .message s r Msg :: rest, h =>
    (@encFinite Msg (h s r Msg List.mem_cons_self), OuterMessageEncodings.ofFinite rest h.tail)
  | .oracle _ _ :: rest, h => OuterMessageEncodings.ofFinite rest h.tail

/-- Subprotocol coins along an outer schedule are finite when the subprotocol coins are. -/
theorem finite_subCoins {Coins₂ : (op : spec.Op) → Fin (spec.arity op) → Type}
    [∀ op s, Finite (Coins₂ op s)] : (sc : Schedule m spec) → (i : Fin m) →
      Finite (Schedule.SubCoins Coins₂ sc i)
  | [], _ => inferInstanceAs (Finite Unit)
  | .message _ _ _ :: rest, i => finite_subCoins rest i
  | .oracle op parties :: rest, i =>
    have := finite_subCoins (Coins₂ := Coins₂) rest i
    inferInstanceAs (Finite (((s : Fin (spec.arity op)) → (parties s = i) → Coins₂ op s) ×
      Schedule.SubCoins Coins₂ rest i))

end Finite

/-! ### The message types of the hybrid GMW schedules -/

section Schedules

/-- Sequential transfers exchange no messages. -/
theorem allMessagesFinite_seqBatchOTSchedule (k : ℕ) (M : Type) :
    AllMessagesFinite (seqBatchOTSchedule k M) :=
  allMessagesFinite_of_forall_oracle fun _ hρ => ⟨_, _, List.eq_of_mem_replicate hρ⟩

/-- Two-party shared multiplication exchanges no messages. -/
theorem allMessagesFinite_twoPartyMulSchedule : AllMessagesFinite twoPartyMulSchedule :=
  allMessagesFinite_nil.cons_oracle

/-- Multi-party shared multiplication exchanges no messages. -/
theorem allMessagesFinite_multiPartyMulSchedule (m : ℕ) :
    AllMessagesFinite (multiPartyMulSchedule m) :=
  allMessagesFinite_of_forall_oracle fun _ hρ => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hρ
    exact ⟨_, _, rfl⟩

/-- All-to-all messages of a finite type. -/
theorem allMessagesFinite_allToAllSchedule (m : ℕ) {spec : MultiOracleSpec} (Msg : Type)
    [Finite Msg] : AllMessagesFinite (allToAllSchedule (spec := spec) m Msg) := by
  intro s r M hm
  obtain ⟨p, -, he⟩ := List.mem_map.1 hm
  cases he
  infer_instance

/-- Evaluating one gate exchanges no messages. -/
theorem allMessagesFinite_lineSchedule (m : ℕ) {inputCount g : ℕ}
    (line : Line Boolean.signature inputCount g) : AllMessagesFinite (lineSchedule m line) := by
  obtain ⟨op, wires⟩ := line
  cases op
  · exact allMessagesFinite_nil
  · exact allMessagesFinite_nil
  · exact allMessagesFinite_nil.cons_oracle
  · exact allMessagesFinite_nil.cons_oracle

/-- Evaluating a straight-line program exchanges no messages. -/
theorem allMessagesFinite_progSchedule (m : ℕ) {inputCount g : ℕ}
    (prog : Program Boolean.signature inputCount g) : AllMessagesFinite (progSchedule m prog) := by
  induction prog with
  | empty => exact allMessagesFinite_nil
  | gate p line ih => exact ih.append (allMessagesFinite_lineSchedule m line)

/-- Gathering output shares exchanges bits. -/
theorem allMessagesFinite_gatherSchedule (m : ℕ) {spec : MultiOracleSpec} (r : Fin m)
    (S : List (Fin m)) : AllMessagesFinite (gatherSchedule (spec := spec) m r S) := by
  intro s r' M hm
  obtain ⟨p, -, he⟩ := List.mem_map.1 hm
  cases he
  infer_instance

/-- Refreshing and reconstructing output coordinates exchanges bits. -/
theorem allMessagesFinite_outCoordsSchedule (m : ℕ) {k : ℕ} :
    (L : List (Fin m × Fin k)) → AllMessagesFinite (outCoordsSchedule m L)
  | [] => allMessagesFinite_nil
  | coord :: L =>
    ((allMessagesFinite_gatherSchedule m coord.1 _).cons_oracle).append
      (allMessagesFinite_outCoordsSchedule m L)

/-- Every message of the GMW circuit-evaluation schedule has a finite type. -/
theorem allMessagesFinite_gmwCircuitSchedule (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    AllMessagesFinite (gmwCircuitSchedule m n k C) :=
  (allMessagesFinite_allToAllSchedule m _).append
    ((allMessagesFinite_progSchedule m _).append (allMessagesFinite_outCoordsSchedule m _))

/-- Every message of `gmwOT12Schedule m n k C` has a finite type. -/
theorem allMessagesFinite_gmwOT12Schedule (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    AllMessagesFinite (gmwOT12Schedule m n k C) :=
  ((((allMessagesFinite_gmwCircuitSchedule m n k C).compose
    fun _ => allMessagesFinite_multiPartyMulSchedule m).compose
      fun _ => allMessagesFinite_twoPartyMulSchedule).compose
        fun _ => allMessagesFinite_seqBatchOTSchedule 3 Bool)

/-- Every message of `gmwOT12RandomizedSchedule m coins n k C` has a finite type. -/
theorem allMessagesFinite_gmwOT12RandomizedSchedule (m coins n k : ℕ)
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    AllMessagesFinite (gmwOT12RandomizedSchedule m coins n k C) :=
  allMessagesFinite_gmwOT12Schedule m (n + coins) k _

end Schedules

/-! ### Coins and word encodings of the hybrid GMW protocols -/

section Coins

/-- Per-party coins of `gmwOT14Protocol m n k C`. -/
abbrev GMWOT14Coins (m n k : ℕ) (C : Circuit Boolean.signature (m * n) (m * k)) :
    Fin m → Type :=
  Schedule.ComposedCoins (fun _ i => Fin.cases Bool (fun _ => Unit) i)
    (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Fin n → Fin (m - 1) → Bool)
      (gmwCircuitSchedule m n k C))
    (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C))

/-- Per-party coins of `gmwOT12Protocol m n k C`. -/
abbrev GMWOT12Coins (m n k : ℕ) (C : Circuit Boolean.signature (m * n) (m * k)) :
    Fin m → Type :=
  Schedule.ComposedCoins (fun _ => BCRCoins 2 Bool) (GMWOT14Coins m n k C)
    (Schedule.compose (fun _ => twoPartyMulSchedule)
      (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)))

/-- Per-party coins of `gmwOT12RandomizedProtocol m coins n k C`. -/
abbrev GMWOT12RandomizedCoins (m coins n k : ℕ)
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) : Fin m → Type :=
  let C' := C.comp (xorPreludeCircuit m n coins)
  Schedule.ComposedCoins (fun _ => BCRCoins 2 Bool)
    (fun i => BitString coins × GMWOT14Coins m (n + coins) k C' i)
    (Schedule.compose (fun _ => twoPartyMulSchedule)
      (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m (n + coins) k C')))

private theorem finite_finCases_bool_unit (s : Fin 2) :
    Finite (Fin.cases Bool (fun _ => Unit) s : Type) :=
  Fin.cases (inferInstanceAs (Finite Bool)) (fun _ => inferInstanceAs (Finite Unit)) s

private theorem finite_bcrCoins (j : ℕ) (M : Type) [Finite M] (s : Fin 2) :
    Finite (BCRCoins j M s) :=
  Fin.cases (inferInstanceAs (Finite (Fin j → M))) (fun _ => inferInstanceAs (Finite Unit)) s

private theorem finite_prod {α β : Type} (h₁ : Finite α) (h₂ : Finite β) : Finite (α × β) :=
  inferInstance

/-- Every party's coins in `gmwOT14Protocol m n k C` form a finite type. -/
theorem finite_gmwOT14Coins (m n k : ℕ) (C : Circuit Boolean.signature (m * n) (m * k))
    (i : Fin m) : Finite (GMWOT14Coins m n k C i) :=
  finite_prod
    (finite_prod inferInstance
      (@finite_subCoins _ (sharedMulSpec m) (fun _ _ => Unit) (fun _ _ => inferInstance)
        (gmwCircuitSchedule m n k C) i))
    (@finite_subCoins _ (sharedMulSpec 2) (fun _ s => (Fin.cases Bool (fun _ => Unit) s : Type))
      (fun _ => finite_finCases_bool_unit) _ i)

/-- Every party's coins in `gmwOT12Protocol m n k C` form a finite type. -/
theorem finite_gmwOT12Coins (m n k : ℕ) (C : Circuit Boolean.signature (m * n) (m * k))
    (i : Fin m) : Finite (GMWOT12Coins m n k C i) :=
  finite_prod (finite_gmwOT14Coins m n k C i)
    (@finite_subCoins _ ot14Spec (fun _ => BCRCoins 2 Bool) (fun _ => finite_bcrCoins 2 Bool) _ i)

/-- Every party's coins in `gmwOT12RandomizedProtocol m coins n k C` form a finite type. -/
theorem finite_gmwOT12RandomizedCoins (m coins n k : ℕ)
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (i : Fin m) :
    Finite (GMWOT12RandomizedCoins m coins n k C i) :=
  finite_prod
    (finite_prod inferInstance
      (finite_gmwOT14Coins m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) i))
    (@finite_subCoins _ ot14Spec (fun _ => BCRCoins 2 Bool) (fun _ => finite_bcrCoins 2 Bool) _ i)

/-- Word encodings of `gmwOT12Protocol m n k C`: every input, output, coin and message type is
finite and is written by `encFinite`. -/
@[expose] noncomputable def gmwOT12OuterEncoding (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    OuterEncoding (gmwOT12Schedule m n k C) (fun _ => BitString n) (GMWOT12Coins m n k C)
      (fun _ => BitString k) where
  input _ := encFinite (BitString n)
  output _ := encFinite (BitString k)
  coins i := @encFinite _ (finite_gmwOT12Coins m n k C i)
  messages := .ofFinite _ (allMessagesFinite_gmwOT12Schedule m n k C)

/-- Word encodings of `gmwOT12RandomizedProtocol m coins n k C`: every input, output, coin and
message type is finite and is written by `encFinite`. -/
@[expose] noncomputable def gmwOT12RandomizedOuterEncoding (m coins n k : ℕ)
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    OuterEncoding (gmwOT12RandomizedSchedule m coins n k C) (fun _ => BitString n)
      (GMWOT12RandomizedCoins m coins n k C) (fun _ => BitString k) where
  input _ := encFinite (BitString n)
  output _ := encFinite (BitString k)
  coins i := @encFinite _ (finite_gmwOT12RandomizedCoins m coins n k C i)
  messages := .ofFinite _ (allMessagesFinite_gmwOT12RandomizedSchedule m coins n k C)

/-- The coin types fixed above are those of the protocols. -/
noncomputable example (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) :
    Protocol m (otSpec Bool) (gmwOT12Schedule m n k C) (fun _ => BitString n)
      (GMWOT12Coins m n k C) (fun _ => BitString k) :=
  gmwOT12Protocol m n k C

noncomputable example (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    Protocol m (otSpec Bool) (gmwOT12RandomizedSchedule m coins n k C) (fun _ => BitString n)
      (GMWOT12RandomizedCoins m coins n k C) (fun _ => BitString k) :=
  gmwOT12RandomizedProtocol m coins n k C

end Coins

/-! ### Dyadic randomness: closure rules -/

section DyadicClosure

/-- Sequencing with a bound on the total precision. -/
theorem IsDyadicPMF.bind_le {β γ : Type} {p : PMF β} {f : β → PMF γ} {K₁ K₂ K : ℕ}
    (hp : IsDyadicPMF p K₁) (hf : ∀ b ∈ p.support, IsDyadicPMF (f b) K₂) (hK : K₁ + K₂ ≤ K) :
    IsDyadicPMF (p.bind f) K :=
  (hp.bind hf).mono hK

/-- Running a program and returning a function of its result keeps its precision. -/
theorem isDyadicPMF_eval_bind_pure {β γ : Type} {p : ProbComp β} {K : ℕ}
    (hp : IsDyadicPMF (ProbComp.eval p) K) (f : β → γ) :
    IsDyadicPMF (ProbComp.eval (p >>= fun b => pure (f b))) K := by
  rw [ProbComp.eval_bind]
  exact hp.bind_le (fun b _ => isDyadicPMF_pure (f b)) le_rfl

/-- **Independent products.** Running dyadic programs of precisions `K i` one after the other is
dyadic of precision `∑ i, K i`. -/
theorem IsDyadicPMF.pi {m : ℕ} {α : Fin m → Type} (f : (i : Fin m) → ProbComp (α i))
    {K : Fin m → ℕ} (h : ∀ i, IsDyadicPMF (ProbComp.eval (f i)) (K i)) :
    IsDyadicPMF (ProbComp.eval (OracleComp.pi f)) (∑ i, K i) := by
  induction m with
  | zero => simpa using isDyadicPMF_pure (fun i : Fin 0 => i.elim0)
  | succ m ih =>
    rw [OracleComp.pi_succ, ProbComp.eval_bind, Fin.sum_univ_succ]
    refine (h 0).bind fun b _ => ?_
    rw [ProbComp.eval_map]
    exact (ih (fun i => f i.succ) fun i => h i.succ).map _

/-- Running dyadic programs of precision `K` on the parties of a coalition is dyadic of precision
`m * K`. -/
theorem IsDyadicPMF.piRestrict {m : ℕ} {α : Fin m → Type} (I : Finset (Fin m))
    (f : (i : I) → ProbComp (α i.1)) {K : ℕ} (h : ∀ i, IsDyadicPMF (ProbComp.eval (f i)) K) :
    IsDyadicPMF (ProbComp.eval (OracleComp.piRestrict I f)) (m * K) := by
  induction m with
  | zero => simpa [OracleComp.piRestrict] using isDyadicPMF_pure (fun i : I => i.1.elim0)
  | succ m ih =>
    rw [OracleComp.piRestrict]
    split_ifs with h0
    · rw [ProbComp.eval_bind]
      refine (h _).bind_le (fun b _ => ?_) (by rw [Nat.succ_mul, Nat.add_comm])
      rw [ProbComp.eval_map]
      exact (ih _ _ fun j => h _).map _
    · rw [ProbComp.eval_map]
      exact ((ih _ _ fun j => h _).map _).mono (Nat.mul_le_mul_right _ (Nat.le_succ m))

variable {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
  {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
  {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}

/-- **Expanded simulations.** If every inner simulator is dyadic of precision `K₂`, expanding a
simulated outer execution along `sc₁` is dyadic of precision `sc₁.length * K₂`. -/
theorem isDyadicPMF_expandSimSteps
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (I : Finset (Fin m)) {K₂ : ℕ}
    (hS₂ : ∀ op J q a, IsDyadicPMF (ProbComp.eval (S₂ op J q a)) K₂)
    {State Out : Fin m → Type} {sc₁ : Schedule m spec₁} (steps : Steps State Out sc₁) :
    ∀ stI recvI,
      IsDyadicPMF (ProbComp.eval (expandSimSteps S₂ I steps stI recvI)) (sc₁.length * K₂) := by
  induction steps with
  | done _ =>
    intro stI recvI
    simpa [expandSimSteps] using isDyadicPMF_pure (fun _ : I => ((), ()))
  | message send next ih =>
    intro stI recvI
    simp only [expandSimSteps, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (ih _ _).bind_le (fun _ _ => isDyadicPMF_pure _)
      (by simp only [List.length_cons, Nat.succ_mul]; omega)
  | oracle query next ih =>
    intro stI recvI
    simp only [expandSimSteps, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (hS₂ _ _ _ _).bind_le (fun _ _ => (ih _ _).bind_le (fun _ _ => isDyadicPMF_pure _)
      le_rfl) (by simp only [List.length_cons, Nat.succ_mul]; omega)

/-- **Composed simulators.** If the outer simulator is dyadic of precision `K₁` and every inner
simulator is dyadic of precision `K₂`, the composed simulator is dyadic of precision
`K₁ + sc₁.length * K₂`. -/
theorem isDyadicPMF_composeSim {sc₁ : Schedule m spec₁} {In Coins₁ Out : Fin m → Type}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) {I : Finset (Fin m)}
    (S₁ : CoalitionSimulator sc₁ In Coins₁ Out I)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    {K₁ K₂ : ℕ} (xI : (i : I) → In i) (yI : (i : I) → Out i)
    (hS₁ : IsDyadicPMF (ProbComp.eval (S₁ xI yI)) K₁)
    (hS₂ : ∀ op J q a, IsDyadicPMF (ProbComp.eval (S₂ op J q a)) K₂) :
    IsDyadicPMF (ProbComp.eval (composeSim P S₁ S₂ xI yI)) (K₁ + sc₁.length * K₂) := by
  simp only [composeSim, ProbComp.eval_bind, ProbComp.eval_pure]
  exact hS₁.bind fun _ _ => (isDyadicPMF_expandSimSteps S₂ I hS₂ P.steps _ _).bind_le
    (fun _ _ => isDyadicPMF_pure _) le_rfl

/-- Sampling one slot's subprotocol coins at party `i` keeps the precision `K` of the slot
samplers, since `parties` is injective. -/
theorem isDyadicPMF_sampleSlotCoins {k : ℕ} (parties : Fin k ↪ Fin m) {Coins_k : Fin k → Type}
    (sample_k : (s : Fin k) → ProbComp (Coins_k s)) {K : ℕ}
    (h : ∀ s, IsDyadicPMF (ProbComp.eval (sample_k s)) K) (i : Fin m) :
    IsDyadicPMF (ProbComp.eval (sampleSlotCoins parties sample_k i)) K := by
  refine (IsDyadicPMF.pi _ (K := fun s => if parties s = i then K else 0) fun s => ?_).mono ?_
  · by_cases hs : parties s = i
    · simpa [hs] using (h s).map (fun (c : Coins_k s) (_ : parties s = i) => c)
    · simpa [hs] using isDyadicPMF_pure (fun h' : parties s = i => (hs h').elim)
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    refine le_of_le_of_eq (Nat.mul_le_mul_right K (Finset.card_le_one.2 ?_)) (one_mul K)
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact parties.injective (ha.trans hb.symm)

/-- Sampling a party's subprotocol coins along `sc₁` is dyadic of precision `sc₁.length * K₂`. -/
theorem isDyadicPMF_sampleSubCoins
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    {K₂ : ℕ} (h : ∀ op s, IsDyadicPMF (ProbComp.eval ((Sub op).sampleCoins s)) K₂) :
    (sc₁ : Schedule m spec₁) → (i : Fin m) →
      IsDyadicPMF (ProbComp.eval (sampleSubCoins Sub sc₁ i)) (sc₁.length * K₂)
  | [], i => by simpa [sampleSubCoins] using isDyadicPMF_pure ()
  | .message _ _ _ :: rest, i => by
    simp only [sampleSubCoins]
    exact (isDyadicPMF_sampleSubCoins Sub h rest i).mono
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  | .oracle op parties :: rest, i => by
    simp only [sampleSubCoins, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (isDyadicPMF_sampleSlotCoins parties _ (h op) i).bind_le
      (fun _ _ => (isDyadicPMF_sampleSubCoins Sub h rest i).bind_le
        (fun _ _ => isDyadicPMF_pure _) le_rfl)
      (by simp only [List.length_cons, Nat.succ_mul]; omega)

/-- **Composed coin samplers.** -/
theorem isDyadicPMF_compose_sampleCoins {sc₁ : Schedule m spec₁} {In Coins₁ Out : Fin m → Type}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    {K₁ K₂ : ℕ} (hP : ∀ i, IsDyadicPMF (ProbComp.eval (P.sampleCoins i)) K₁)
    (hSub : ∀ op s, IsDyadicPMF (ProbComp.eval ((Sub op).sampleCoins s)) K₂) (i : Fin m) :
    IsDyadicPMF (ProbComp.eval ((P.compose Sub).sampleCoins i)) (K₁ + sc₁.length * K₂) := by
  simp only [Protocol.compose, ProbComp.eval_bind, ProbComp.eval_pure]
  exact (hP i).bind fun _ _ => (isDyadicPMF_sampleSubCoins Sub hSub sc₁ i).bind_le
    (fun _ _ => isDyadicPMF_pure _) le_rfl

section Wrappers

variable {sc : Schedule m spec₁} {In In' Coins Out : Fin m → Type}

/-- Simulators of input-encoded protocols keep the precision of the simulator they wrap. -/
theorem isDyadicPMF_mapInputSim (enc : (i : Fin m) → In i → In' i)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In' Coins Out I) (I : Finset (Fin m))
    {K : ℕ} (hS : ∀ xI yI, IsDyadicPMF (ProbComp.eval (S I xI yI)) K) (xI yI) :
    IsDyadicPMF (ProbComp.eval (mapInputSim enc S I xI yI)) K :=
  isDyadicPMF_eval_bind_pure (hS _ _) _

/-- The coin-tossing wrapper simulator adds `m * coins` fair bits. -/
theorem isDyadicPMF_randomizedWrapperSim (coins : ℕ)
    (S : (I : Finset (Fin m)) →
      CoalitionSimulator sc (fun i => In i × BitString coins) Coins Out I)
    (I : Finset (Fin m)) {K : ℕ} (hS : ∀ xI yI, IsDyadicPMF (ProbComp.eval (S I xI yI)) K)
    (xI yI) :
    IsDyadicPMF (ProbComp.eval (randomizedWrapperSim coins S I xI yI)) (m * coins + K) := by
  simp only [randomizedWrapperSim, ProbComp.eval_bind]
  exact (IsDyadicPMF.piRestrict I _ fun _ => isDyadicPMF_eval_uniform (by simp)).bind
    fun _ _ => (hS _ _).bind_le (fun _ _ => isDyadicPMF_pure _) le_rfl

/-- The coin-tossing wrapper adds `coins` fair bits to every party's coin sampler. -/
theorem isDyadicPMF_randomizedWrapper_sampleCoins (coins : ℕ)
    (P : Protocol m spec₁ sc (fun i => In i × BitString coins) Coins Out) {K : ℕ}
    (hP : ∀ i, IsDyadicPMF (ProbComp.eval (P.sampleCoins i)) K) (i : Fin m) :
    IsDyadicPMF (ProbComp.eval ((P.randomizedWrapper coins).sampleCoins i)) (coins + K) := by
  simp only [Protocol.randomizedWrapper, ProbComp.eval_bind]
  exact (isDyadicPMF_eval_uniform (by simp)).bind
    fun _ _ => (hP i).bind_le (fun _ _ => isDyadicPMF_pure _) le_rfl

end Wrappers

end DyadicClosure

/-! ### Dyadic randomness of the GMW building blocks -/

section Blocks

/-- Additive Boolean shares use `m - 1` fair bits. -/
theorem isDyadicPMF_sampleAdditiveShares_bool (m : ℕ) (b : Bool) :
    IsDyadicPMF (ProbComp.eval (ProbComp.sampleAdditiveShares m b)) (m - 1) := by
  rw [ProbComp.sampleAdditiveShares, ProbComp.eval_map]
  exact (isDyadicPMF_eval_uniform (by simp)).map _

/-- The transcript sampler of one gate uses at most `m - 1` fair bits. -/
theorem isDyadicPMF_lineDist (m : ℕ) {inputCount g : ℕ} (x_flat : Fin inputCount → Bool)
    (p : Program Boolean.signature inputCount g) (line : Line Boolean.signature inputCount g) :
    IsDyadicPMF (ProbComp.eval (lineDist m x_flat p line)) (m - 1) := by
  obtain ⟨op, wires⟩ := line
  cases op <;> simp only [lineDist, ProbComp.eval_pure, ProbComp.eval_map]
  · exact (isDyadicPMF_pure _).mono (Nat.zero_le _)
  · exact (isDyadicPMF_pure _).mono (Nat.zero_le _)
  · exact (isDyadicPMF_sampleAdditiveShares_bool m _).map _
  · exact (isDyadicPMF_sampleAdditiveShares_bool m _).map _

/-- The transcript sampler of a program with `g` gates uses at most `g * (m - 1)` fair bits. -/
theorem isDyadicPMF_progDist (m : ℕ) {inputCount g : ℕ} (x_flat : Fin inputCount → Bool)
    (prog : Program Boolean.signature inputCount g) :
    IsDyadicPMF (ProbComp.eval (progDist m x_flat prog)) (g * (m - 1)) := by
  induction prog with
  | empty => simpa [progDist] using isDyadicPMF_pure (fun _ : Fin m => ())
  | gate p line ih =>
    simp only [progDist, ProbComp.eval_bind, ProbComp.eval_pure]
    exact ih.bind_le (fun _ _ => (isDyadicPMF_lineDist m x_flat p line).bind_le
      (fun _ _ => isDyadicPMF_pure _) le_rfl) (by rw [Nat.succ_mul, Nat.add_zero])

/-- The output-phase transcript sampler of `L` coordinates uses `L.length * (m - 1)` fair bits. -/
theorem isDyadicPMF_outCoordsDist (m k : ℕ) (y : Fin m → BitString k) :
    (L : List (Fin m × Fin k)) →
      IsDyadicPMF (ProbComp.eval (outCoordsDist m k y L)) (L.length * (m - 1))
  | [] => by simpa [outCoordsDist] using isDyadicPMF_pure (fun _ : Fin m => ())
  | coord :: L => by
    simp only [outCoordsDist, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (isDyadicPMF_sampleAdditiveShares_bool m _).bind_le
      (fun _ _ => (isDyadicPMF_outCoordsDist m k y L).bind_le
        (fun _ _ => isDyadicPMF_pure _) le_rfl)
      (by simp only [List.length_cons, Nat.succ_mul]; omega)

private theorem card_fun_fun_bool (a b : ℕ) :
    Fintype.card (Fin a → Fin b → Bool) = 2 ^ (b * a) := by
  simp [pow_mul]

/-- The GMW circuit-evaluation simulator is dyadic, uniformly in its arguments. -/
theorem exists_isDyadicPMF_gmwCircuitSim (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    ∃ K, ∀ I xI yI, IsDyadicPMF (ProbComp.eval (gmwCircuitSim m n k C I xI yI)) K := by
  refine ⟨m * ((m - 1) * n) + (C.size * (m - 1) + ((outCoords m k).length * (m - 1) + 0)),
    fun I xI yI => ?_⟩
  simp only [gmwCircuitSim, gmwCircuitRealViews, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine IsDyadicPMF.map ?_ _
  refine ((IsDyadicPMF.pi _ fun _ => isDyadicPMF_eval_uniform (card_fun_fun_bool n (m - 1))).mono
    (by simp)).bind fun _ _ => (isDyadicPMF_progDist m _ _).bind fun _ _ =>
      (isDyadicPMF_outCoordsDist m k _ _).bind fun _ _ => isDyadicPMF_pure _

/-- The multi-party shared-multiplication simulator flips one bit per ordered pair. -/
theorem isDyadicPMF_multiPartyMulSim (m : ℕ) [NeZero m] (I : Finset (Fin m)) (xI yI) :
    IsDyadicPMF (ProbComp.eval (multiPartyMulSim m I xI yI))
      (Fintype.card (OrderedPair m)) := by
  simp only [multiPartyMulSim, ProbComp.eval_freeMMap]
  exact (isDyadicPMF_eval_uniform (by simp)).map _

/-- The two-party shared-multiplication simulator is deterministic. -/
theorem isDyadicPMF_twoPartyMulSim (I : Finset (Fin 2)) (xI yI) :
    IsDyadicPMF (ProbComp.eval (twoPartyMulSim I xI yI)) 0 :=
  isDyadicPMF_pure _

/-- The BCR simulator flips at most two fair bits. -/
theorem isDyadicPMF_bcrOT14Sim (I : Finset (Fin 2)) (xI yI) :
    IsDyadicPMF (ProbComp.eval (bcrOT14Sim I xI yI)) 2 := by
  have hu : IsDyadicPMF (ProbComp.eval (ProbComp.uniform (Fin 2 → Bool))) 2 :=
    isDyadicPMF_eval_uniform (by simp)
  simp only [bcrOT14Sim, bcrOT1NSim]
  split_ifs
  · exact isDyadicPMF_eval_bind_pure hu _
  · exact isDyadicPMF_eval_bind_pure hu _
  · exact isDyadicPMF_eval_bind_pure hu _
  · exact (isDyadicPMF_pure _).mono (Nat.zero_le _)

/-- Input-sharing coins are `(m - 1) * n` fair bits. -/
theorem isDyadicPMF_gmwCircuit_sampleCoins (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    IsDyadicPMF (ProbComp.eval ((gmwCircuitProtocol m n k C).sampleCoins i)) ((m - 1) * n) :=
  isDyadicPMF_eval_uniform (card_fun_fun_bool n (m - 1))

/-- Multi-party shared multiplication uses no coins. -/
theorem isDyadicPMF_multiPartyMul_sampleCoins (m : ℕ) (i : Fin m) :
    IsDyadicPMF (ProbComp.eval ((multiPartyMulProtocol m).sampleCoins i)) 0 :=
  isDyadicPMF_pure ()

/-- Two-party shared multiplication uses at most one fair bit per party. -/
theorem isDyadicPMF_twoPartyMul_sampleCoins (s : Fin 2) :
    IsDyadicPMF (ProbComp.eval (twoPartyMulProtocol.sampleCoins s)) 1 := by
  refine Fin.cases ?_ (fun j => ?_) s
  · exact (isDyadicPMF_eval_uniform (β := Bool) (k := 1) (by simp) :)
  · exact ((isDyadicPMF_pure ()).mono (Nat.zero_le _) :)

/-- The BCR reduction uses at most two fair bits per party. -/
theorem isDyadicPMF_bcrOT14_sampleCoins (s : Fin 2) :
    IsDyadicPMF (ProbComp.eval (bcrOT14Protocol.sampleCoins s)) 2 := by
  refine Fin.cases ?_ (fun j => ?_) s
  · exact (isDyadicPMF_eval_uniform (β := Fin 2 → Bool) (k := 2) (by simp) :)
  · exact ((isDyadicPMF_pure ()).mono (Nat.zero_le _) :)

end Blocks

/-! ### Dyadic randomness of the hybrid GMW protocols -/

section GMW

variable (m n k : ℕ) [NeZero m]

/-- Every party's coin sampler of `gmwOT14Protocol m n k C` is dyadic, with a common precision. -/
theorem exists_isDyadicPMF_gmwOT14_sampleCoins (C : Circuit Boolean.signature (m * n) (m * k)) :
    ∃ K, ∀ i, IsDyadicPMF (ProbComp.eval ((gmwOT14Protocol m n k C).sampleCoins i)) K :=
  ⟨_, isDyadicPMF_compose_sampleCoins _ _
    (isDyadicPMF_compose_sampleCoins _ _ (isDyadicPMF_gmwCircuit_sampleCoins m n k C)
      fun _ s => isDyadicPMF_multiPartyMul_sampleCoins m s)
    fun _ s => isDyadicPMF_twoPartyMul_sampleCoins s⟩

/-- The simulator `gmwOT14Sim m n k C` is dyadic, uniformly in its arguments. -/
theorem exists_isDyadicPMF_gmwOT14Sim (C : Circuit Boolean.signature (m * n) (m * k)) :
    ∃ K, ∀ I xI yI, IsDyadicPMF (ProbComp.eval (gmwOT14Sim m n k C I xI yI)) K := by
  obtain ⟨K₀, h₀⟩ := exists_isDyadicPMF_gmwCircuitSim m n k C
  refine ⟨K₀ + (gmwCircuitSchedule m n k C).length * Fintype.card (OrderedPair m) +
    (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)).length * 0,
    fun I xI yI => ?_⟩
  unfold gmwOT14Sim
  apply isDyadicPMF_composeSim
  · apply isDyadicPMF_composeSim
    · exact h₀ I xI yI
    · exact fun _ J q a => isDyadicPMF_multiPartyMulSim m J q a
  · exact fun _ J q a => isDyadicPMF_twoPartyMulSim J q a

/-- Every party's coin sampler of `gmwOT12Protocol m n k C` is dyadic, with a common precision. -/
theorem exists_isDyadicPMF_gmwOT12_sampleCoins
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    ∃ K, ∀ i, IsDyadicPMF (ProbComp.eval ((gmwOT12Protocol m n k C).sampleCoins i)) K := by
  obtain ⟨K₀, h₀⟩ := exists_isDyadicPMF_gmwOT14_sampleCoins m n k C
  exact ⟨_, isDyadicPMF_compose_sampleCoins _ _ h₀ fun _ s => isDyadicPMF_bcrOT14_sampleCoins s⟩

/-- The joint coin sampler of `gmwOT12Protocol m n k C` is dyadic. -/
theorem isDyadicPMF_gmwOT12_sampleCoins (C : Circuit Boolean.signature (m * n) (m * k)) :
    ∃ K, IsDyadicPMF (ProbComp.eval (OracleComp.pi (gmwOT12Protocol m n k C).sampleCoins)) K := by
  obtain ⟨K₀, h₀⟩ := exists_isDyadicPMF_gmwOT12_sampleCoins m n k C
  exact ⟨_, IsDyadicPMF.pi _ (K := fun _ => K₀) h₀⟩

/-- The composed simulator `gmwOT12Sim m n k C` is dyadic, with a precision independent of the
coalition and of its inputs and outputs. -/
theorem exists_isDyadicPMF_gmwOT12Sim (C : Circuit Boolean.signature (m * n) (m * k)) :
    ∃ K, ∀ I xI yI, IsDyadicPMF (ProbComp.eval (gmwOT12Sim m n k C I xI yI)) K := by
  obtain ⟨K₀, h₀⟩ := exists_isDyadicPMF_gmwOT14Sim m n k C
  exact ⟨_, fun I xI yI => isDyadicPMF_composeSim _ (gmwOT14Sim m n k C I)
    (fun _ => bcrOT14Sim) xI yI (h₀ I xI yI) fun _ J q a => isDyadicPMF_bcrOT14Sim J q a⟩

/-- The composed simulator `gmwOT12Sim m n k C I` is dyadic. -/
theorem isDyadicPMF_gmwOT12Sim (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) (xI : (i : I) → BitString n) (yI : (i : I) → BitString k) :
    ∃ K, IsDyadicPMF (ProbComp.eval (gmwOT12Sim m n k C I xI yI)) K :=
  (exists_isDyadicPMF_gmwOT12Sim m n k C).imp fun _ h => h I xI yI

variable (coins : ℕ)

/-- Every party's coin sampler of `gmwOT12RandomizedProtocol m coins n k C` is dyadic, with a
common precision. -/
theorem exists_isDyadicPMF_gmwOT12Randomized_sampleCoins
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    ∃ K, ∀ i,
      IsDyadicPMF (ProbComp.eval ((gmwOT12RandomizedProtocol m coins n k C).sampleCoins i)) K := by
  obtain ⟨K₀, h₀⟩ :=
    exists_isDyadicPMF_gmwOT14_sampleCoins m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
  exact ⟨_, isDyadicPMF_compose_sampleCoins _ _
    (isDyadicPMF_randomizedWrapper_sampleCoins coins _ h₀)
    fun _ s => isDyadicPMF_bcrOT14_sampleCoins s⟩

/-- The joint coin sampler of `gmwOT12RandomizedProtocol m coins n k C` is dyadic. -/
theorem isDyadicPMF_gmwOT12Randomized_sampleCoins
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    ∃ K, IsDyadicPMF
      (ProbComp.eval (OracleComp.pi (gmwOT12RandomizedProtocol m coins n k C).sampleCoins)) K := by
  obtain ⟨K₀, h₀⟩ := exists_isDyadicPMF_gmwOT12Randomized_sampleCoins m n k coins C
  exact ⟨_, IsDyadicPMF.pi _ (K := fun _ => K₀) h₀⟩

/-- The simulator `gmwOT14RandomizedSim m coins n k C` is dyadic, uniformly in its arguments. -/
theorem exists_isDyadicPMF_gmwOT14RandomizedSim
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    ∃ K, ∀ I xI yI,
      IsDyadicPMF (ProbComp.eval (gmwOT14RandomizedSim m coins n k C I xI yI)) K := by
  obtain ⟨K₀, h₀⟩ :=
    exists_isDyadicPMF_gmwOT14Sim m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
  refine ⟨m * coins + K₀, fun I xI yI => ?_⟩
  unfold gmwOT14RandomizedSim
  apply isDyadicPMF_randomizedWrapperSim
  intro xI yI
  apply isDyadicPMF_mapInputSim
  intro xI yI
  exact h₀ I xI yI

/-- The composed simulator `gmwOT12RandomizedSim m coins n k C` is dyadic, with a precision
independent of the coalition and of its inputs and outputs. -/
theorem exists_isDyadicPMF_gmwOT12RandomizedSim
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    ∃ K, ∀ I xI yI, IsDyadicPMF (ProbComp.eval (gmwOT12RandomizedSim m coins n k C I xI yI)) K := by
  obtain ⟨K₀, h₀⟩ := exists_isDyadicPMF_gmwOT14RandomizedSim m n k coins C
  exact ⟨_, fun I xI yI => isDyadicPMF_composeSim _ (gmwOT14RandomizedSim m coins n k C I)
    (fun _ => bcrOT14Sim) xI yI (h₀ I xI yI) fun _ J q a => isDyadicPMF_bcrOT14Sim J q a⟩

/-- The composed simulator `gmwOT12RandomizedSim m coins n k C I` is dyadic. -/
theorem isDyadicPMF_gmwOT12RandomizedSim
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m))
    (xI : (i : I) → BitString n) (yI : (i : I) → BitString k) :
    ∃ K, IsDyadicPMF (ProbComp.eval (gmwOT12RandomizedSim m coins n k C I xI yI)) K :=
  (exists_isDyadicPMF_gmwOT12RandomizedSim m n k coins C).imp fun _ h => h I xI yI

end GMW

/-! ### Non-vacuity -/

section Examples

/-- `AllMessagesFinite` is a genuine restriction: a single message of type `ℕ` violates it. -/
example : ¬ AllMessagesFinite ([.message 0 0 ℕ] : Schedule 1 noOracleSpec) :=
  fun h => @not_finite ℕ _ (h 0 0 ℕ (List.mem_singleton_self _))

/-- The 2-party Boolean AND circuit (`m = 2`, `n = 1`, `k = 1`). -/
private def andCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input j⟩
  outputs := fun _ => Wire.gate 0

/-- A 2-party randomized circuit with one shared coin, output to both parties. -/
private def coinCircuit : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun _ => Wire.input 2⟩
  outputs := fun _ => Wire.gate 0

/-- Joint non-vacuity witness for the AND circuit: the schedule has message rounds (input
sharing) with finite types, the word encodings exist, and the coins and simulators of both
protocols are dyadic. -/
example :
    (∃ s r M, Round.message s r M ∈ gmwOT12Schedule 2 1 1 andCircuit) ∧
    AllMessagesFinite (gmwOT12Schedule 2 1 1 andCircuit) ∧
    Nonempty (OuterEncoding (gmwOT12Schedule 2 1 1 andCircuit) (fun _ => BitString 1)
      (GMWOT12Coins 2 1 1 andCircuit) (fun _ => BitString 1)) ∧
    (∃ K, IsDyadicPMF
      (ProbComp.eval (OracleComp.pi (gmwOT12Protocol 2 1 1 andCircuit).sampleCoins)) K) ∧
    (∃ K, ∀ I xI yI, IsDyadicPMF (ProbComp.eval (gmwOT12Sim 2 1 1 andCircuit I xI yI)) K) ∧
    (∃ K, IsDyadicPMF
      (ProbComp.eval (OracleComp.pi (gmwOT12RandomizedProtocol 2 1 1 1 coinCircuit).sampleCoins))
        K) ∧
    (∃ K, ∀ I xI yI,
      IsDyadicPMF (ProbComp.eval (gmwOT12RandomizedSim 2 1 1 1 coinCircuit I xI yI)) K) :=
  ⟨⟨0, 0, BitString 1, List.mem_cons_self⟩, allMessagesFinite_gmwOT12Schedule 2 1 1 andCircuit,
    ⟨gmwOT12OuterEncoding 2 1 1 andCircuit⟩, isDyadicPMF_gmwOT12_sampleCoins 2 1 1 andCircuit,
    exists_isDyadicPMF_gmwOT12Sim 2 1 1 andCircuit,
    isDyadicPMF_gmwOT12Randomized_sampleCoins 2 1 1 1 coinCircuit,
    exists_isDyadicPMF_gmwOT12RandomizedSim 2 1 1 1 coinCircuit⟩

end Examples

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
