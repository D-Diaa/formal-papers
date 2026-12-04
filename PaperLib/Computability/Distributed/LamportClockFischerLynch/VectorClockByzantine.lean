module

public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Order.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Lamport Causal Order, Mattern-Fidge/Charron-Bost Vector Clocks, and the Byzantine Threshold

This module develops three foundational results of distributed computing under standard Lean axioms:

1. **Asynchronous message-passing histories and Lamport's happens-before causal order**:
   formalized via `MessagePassingHistory`, `HappensBeforeCausalOrder`, strict monotonicity of
   Lamport clocks (`lamportClock_strictMono_of_happensBefore`), canonical existence on finite
   histories (`exists_lamportClock_of_finite`), and a 2-process sharpness witness showing scalar
   clocks do not reflect causality (`lamportClock_converse_false_witness`).

2. **Mattern-Fidge vector clocks and the Charron-Bost dimension lower bound**:
   formalized via `vectorClock`, the self-coordinate and Mattern-Fidge update laws, the exact
   causal order-embedding theorem (`vectorClock_orderEmbedding_iff_causal`), and the crown-history
   lower bound (`charronBost_vectorClock_dimension_lowerBound`) proving that any order-embedding
   vector clock on `n` processes requires dimension at least `n`.

3. **Synchronous Byzantine agreement threshold (`n >= 3f + 1`)**:
   formalized via `SynchronousProtocol`, deterministic `byzantineState` evolution, and
   `SolvesByzantineAgreement`. We prove impossibility for `n = 2, f >= 1`, impossibility for
   `n = 3, f = 1` via the Fischer-Lynch-Merritt 6-node hexagon covering-graph proof, the general
   `n <= 3f` impossibility via 3-block simulation (`byzantineThreeGenerals_nLe3f_impossibility`),
   a trivial `n = 1` sharpness witness, the complete `(f + 1)`-round Exponential Information
   Gathering (EIG) protocol (`eigProtocol`) together with `eigProtocol_solvesByzantineAgreement`,
   and the exact threshold characterization `byzantineAgreement_solvable_iff`.

## Main declarations

`MessagePassingHistory`, `HappensBeforeCausalOrder`, `IsLamportClock`,
`lamportClock_strictMono_of_happensBefore`, `exists_lamportClock_of_finite`,
`lamportClock_converse_false_witness`, `vectorClock`, `vectorClock_self`,
`vectorClock_orderEmbedding_iff_causal`, `charronBost_vectorClock_dimension_lowerBound`,
`SynchronousProtocol`, `byzantineState`, `byzantineDecision`, `SolvesByzantineAgreement`,
`byzantineThreeGenerals_nLe3f_impossibility`, `eigProtocol`,
`eigProtocol_solvesByzantineAgreement`, and `byzantineAgreement_solvable_iff`.

## Source correspondence

- Lamport (1978), *Time, Clocks, and the Ordering of Events in a Distributed System*,
  Comm. ACM 21(7), 558-565: happens-before causal order and scalar logical clocks.
- Fidge (1988) and Mattern (1989): vector timestamps and causal order isomorphism.
- Charron-Bost (1991), *Concerning the Size of Logical Clocks in Distributed Systems*,
  Inf. Process. Lett. 39(1), 11-16: dimension lower bound `d >= n` via crown executions.
- Pease, Shostak, Lamport (1980), *Reaching Agreement in the Presence of Faults*, JACM 27(2),
  228-234; Lamport, Shostak, Pease (1982); Fischer, Lynch, Merritt (1986), *Easy Impossibility
  Proofs for Distributed Consensus Problems*, Distrib. Comput. 1(1), 26-39: hexagon covering
  proof of `n <= 3f` impossibility and `(f + 1)`-round EIG / Oral Messages protocol for
  `n >= 3f + 1`.

## Formalization notes

None.
-/

public section

namespace Computability.MyhillKernelLamport

universe u v w

/-! ## Part 1: Message-Passing Histories and Lamport's Happens-Before Causal Order -/

/-- An asynchronous message-passing execution history over process identifiers `Proc` and events
`Ev`. Each event occurs at a process `proc e` with a local sequence number `seq e` that is
injective and downward-closed per process; `msgSender r = some s` links each receive event `r` to
its unique send event `s`; and the induced causal relation is acyclic. -/
structure MessagePassingHistory (Proc : Type u) (Ev : Type v) where
  /-- The process on which an event occurs. -/
  proc : Ev → Proc
  /-- The 0-indexed local sequence number of an event on its process. -/
  seq : Ev → ℕ
  /-- Events on the same process are uniquely determined by their sequence numbers. -/
  local_inj : ∀ e₁ e₂ : Ev, proc e₁ = proc e₂ → seq e₁ = seq e₂ → e₁ = e₂
  /-- Sequence numbers on each process form a downward-closed initial segment of `ℕ`. -/
  seq_downward : ∀ e : Ev, ∀ k : ℕ, k < seq e → ∃ e' : Ev, proc e' = proc e ∧ seq e' = k
  /-- Partial sender map: `msgSender r = some s` means `r` receives a message sent at `s`. -/
  msgSender : Ev → Option Ev
  /-- Causal acyclicity: no event causally precedes itself. -/
  acyclic : ∀ e : Ev, ¬ Relation.TransGen
    (fun a b : Ev => (proc a = proc b ∧ seq a < seq b) ∨ msgSender b = some a) e e

/-- Direct message-transmission relation from a send event `s` to a receive event `r`. -/
def MessagePassingHistory.msgStep {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (s r : Ev) : Prop :=
  H.msgSender r = some s

/-- Definitional unfolding of `MessagePassingHistory.msgStep`. -/
theorem MessagePassingHistory.msgStep_def {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (s r : Ev) :
    H.msgStep s r = (H.msgSender r = some s) := by
  unfold MessagePassingHistory.msgStep; rfl

/-- Applied characterization of `MessagePassingHistory.msgStep`. -/
@[simp]
theorem MessagePassingHistory.msgStep_iff {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (s r : Ev) :
    H.msgStep s r ↔ H.msgSender r = some s := by
  unfold MessagePassingHistory.msgStep; exact Iff.rfl

/-- Every receive event has at most one matching send event. -/
theorem MessagePassingHistory.msg_unique_sender {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (s₁ s₂ r : Ev)
    (h₁ : H.msgStep s₁ r) (h₂ : H.msgStep s₂ r) : s₁ = s₂ := by
  rw [MessagePassingHistory.msgStep_iff] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- Lamport's happens-before causal order on a message-passing execution history, defined as the
transitive closure of local program order and direct message transmission. -/
def HappensBeforeCausalOrder {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (e₁ e₂ : Ev) : Prop :=
  Relation.TransGen (fun a b : Ev => (H.proc a = H.proc b ∧ H.seq a < H.seq b) ∨ H.msgStep a b)
    e₁ e₂

/-- Definitional unfolding of `HappensBeforeCausalOrder`. -/
theorem HappensBeforeCausalOrder_def {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) :
    HappensBeforeCausalOrder H =
      Relation.TransGen
        (fun a b : Ev => (H.proc a = H.proc b ∧ H.seq a < H.seq b) ∨ H.msgStep a b) := by
  unfold HappensBeforeCausalOrder; rfl

/-- Applied characterization of `HappensBeforeCausalOrder`. -/
@[simp]
theorem HappensBeforeCausalOrder_iff {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (e₁ e₂ : Ev) :
    HappensBeforeCausalOrder H e₁ e₂ ↔
      Relation.TransGen
        (fun a b : Ev => (H.proc a = H.proc b ∧ H.seq a < H.seq b) ∨ H.msgStep a b) e₁ e₂ := by
  unfold HappensBeforeCausalOrder; exact Iff.rfl

/-- Local program order implies Lamport's happens-before relation. -/
theorem happensBefore_of_local {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) {e₁ e₂ : Ev}
    (hp : H.proc e₁ = H.proc e₂) (hs : H.seq e₁ < H.seq e₂) :
    HappensBeforeCausalOrder H e₁ e₂ :=
  Relation.TransGen.single (Or.inl ⟨hp, hs⟩)

/-- Direct message transmission implies Lamport's happens-before relation. -/
theorem happensBefore_of_msg {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) {s r : Ev} (hm : H.msgStep s r) :
    HappensBeforeCausalOrder H s r :=
  Relation.TransGen.single (Or.inr hm)

/-- Lamport's happens-before causal order is irreflexive. -/
theorem happensBefore_irrefl {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (e : Ev) :
    ¬ HappensBeforeCausalOrder H e e :=
  H.acyclic e

/-- Lamport's happens-before causal order is transitive. -/
theorem happensBefore_trans {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) {e₁ e₂ e₃ : Ev}
    (h₁₂ : HappensBeforeCausalOrder H e₁ e₂) (h₂₃ : HappensBeforeCausalOrder H e₂ e₃) :
    HappensBeforeCausalOrder H e₁ e₃ :=
  Relation.TransGen.trans h₁₂ h₂₃

/-- Lamport's happens-before causal order is asymmetric. -/
theorem happensBefore_asymm {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) {e₁ e₂ : Ev}
    (h₁₂ : HappensBeforeCausalOrder H e₁ e₂) :
    ¬ HappensBeforeCausalOrder H e₂ e₁ :=
  fun h₂₁ => H.acyclic e₁ (Relation.TransGen.trans h₁₂ h₂₁)

/-- Lamport's happens-before causal order is a strict partial order on `Ev`. -/
theorem happensBefore_isStrictOrder {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) :
    IsStrictOrder Ev (HappensBeforeCausalOrder H) where
  irrefl := happensBefore_irrefl H
  trans _ _ _ := happensBefore_trans H

/-- A scalar Lamport logical clock on a message-passing history strictly increases along local
program order and across every message transmission. -/
def IsLamportClock {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (L : Ev → ℕ) : Prop :=
  (∀ e₁ e₂ : Ev, H.proc e₁ = H.proc e₂ → H.seq e₁ < H.seq e₂ → L e₁ < L e₂) ∧
  (∀ s r : Ev, H.msgStep s r → L s < L r)

/-- Definitional unfolding of `IsLamportClock`. -/
theorem IsLamportClock_def {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (L : Ev → ℕ) :
    IsLamportClock H L =
      ((∀ e₁ e₂ : Ev, H.proc e₁ = H.proc e₂ → H.seq e₁ < H.seq e₂ → L e₁ < L e₂) ∧
       (∀ s r : Ev, H.msgStep s r → L s < L r)) := by
  unfold IsLamportClock; rfl

/-- Applied characterization of `IsLamportClock`. -/
@[simp]
theorem IsLamportClock_iff {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (L : Ev → ℕ) :
    IsLamportClock H L ↔
      (∀ e₁ e₂ : Ev, H.proc e₁ = H.proc e₂ → H.seq e₁ < H.seq e₂ → L e₁ < L e₂) ∧
      (∀ s r : Ev, H.msgStep s r → L s < L r) := by
  unfold IsLamportClock; exact Iff.rfl

/-- Lamport's clock condition: any Lamport clock is strictly monotone with respect to the
happens-before causal order. -/
theorem lamportClock_strictMono_of_happensBefore {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) {L : Ev → ℕ} (hL : IsLamportClock H L)
    {e₁ e₂ : Ev} (h : HappensBeforeCausalOrder H e₁ e₂) :
    L e₁ < L e₂ := by
  induction h with
  | single hstep =>
    rcases hstep with ⟨hp, hs⟩ | hm
    · exact hL.1 _ _ hp hs
    · exact hL.2 _ _ hm
  | tail _ hstep ih =>
    rcases hstep with ⟨hp, hs⟩ | hm
    · exact lt_trans ih (hL.1 _ _ hp hs)
    · exact lt_trans ih (hL.2 _ _ hm)

/-- Every finite message-passing history admits a Lamport clock, constructed canonically from the
cardinality of each event's strict causal past. -/
theorem exists_lamportClock_of_finite {Proc : Type u} {Ev : Type v} [Finite Ev]
    (H : MessagePassingHistory Proc Ev) :
    ∃ L : Ev → ℕ, IsLamportClock H L := by
  classical
  let L : Ev → ℕ := fun e => Set.ncard {x : Ev | HappensBeforeCausalOrder H x e}
  have hmono : ∀ e₁ e₂ : Ev, HappensBeforeCausalOrder H e₁ e₂ → L e₁ < L e₂ := by
    intro e₁ e₂ h12
    have hsub : {x : Ev | HappensBeforeCausalOrder H x e₁} ⊂
        {x : Ev | HappensBeforeCausalOrder H x e₂} := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx => happensBefore_trans H hx h12, ?_⟩
      intro heq
      have hmem : e₁ ∈ {x : Ev | HappensBeforeCausalOrder H x e₂} := h12
      rw [← heq] at hmem
      exact happensBefore_irrefl H e₁ hmem
    exact Set.ncard_lt_ncard hsub (Set.toFinite _)
  exact ⟨L, fun _ _ hp hs => hmono _ _ (happensBefore_of_local H hp hs),
    fun _ _ hm => hmono _ _ (happensBefore_of_msg H hm)⟩

/-- Sharpness witness for Lamport's clock condition: on a 2-process history with two concurrent
events, there exists a valid Lamport clock `L` with `L e₁ < L e₂` even though `e₁` does not
causally precede `e₂`. -/
theorem lamportClock_converse_false_witness :
    ∃ (H : MessagePassingHistory (Fin 2) (Fin 2)) (L : Fin 2 → ℕ) (e₁ e₂ : Fin 2),
      IsLamportClock H L ∧ L e₁ < L e₂ ∧ ¬ HappensBeforeCausalOrder H e₁ e₂ := by
  let H : MessagePassingHistory (Fin 2) (Fin 2) :=
    { proc := id, seq := fun _ => 0, local_inj := fun _ _ hp _ => hp
      seq_downward := fun _ _ hk => absurd hk (Nat.not_lt_zero _)
      msgSender := fun _ => none
      acyclic := fun _ h => by
        cases h with
        | single hs | tail _ hs => exact hs.elim (fun h => by omega) (fun hm => by cases hm) }
  refine ⟨H, fun i => i.val, 0, 1,
    ⟨fun _ _ _ hs => by dsimp [H] at hs; omega, fun _ _ hm => by cases hm⟩,
    by decide, fun h => ?_⟩
  cases h with
  | single hs | tail _ hs =>
    exact hs.elim (fun h => by dsimp [H] at h; omega) (fun hm => by cases hm)

/-! ## Part 2: Mattern-Fidge Vector Clocks and Charron-Bost Dimension Lower Bound -/

/-- The Mattern-Fidge vector clock of event `e` in a history `H`: coordinate `p` counts
the number of events on process `p` in the reflexive causal past of `e`. -/
noncomputable def vectorClock {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (e : Ev) (p : Proc) : ℕ :=
  Nat.card {e' : Ev | H.proc e' = p ∧ (e' = e ∨ HappensBeforeCausalOrder H e' e)}

/-- Definitional unfolding of `vectorClock`. -/
theorem vectorClock_def {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (e : Ev) (p : Proc) :
    vectorClock H e p =
      Nat.card {e' : Ev | H.proc e' = p ∧ (e' = e ∨ HappensBeforeCausalOrder H e' e)} := by
  unfold vectorClock; rfl

private theorem card_eq_of_downward_nat_set {T : Set ℕ} (hfin : T.Finite)
    (hdown : ∀ m ∈ T, ∀ j < m, j ∈ T) :
    ∀ m : ℕ, m ∈ T ↔ m < T.ncard := by
  have hrange : ∀ k : ℕ, ({j : ℕ | j < k} : Set ℕ) = ↑(Finset.range k) := by
    intro k; ext x; simp
  have hsub : T ⊆ {j : ℕ | j < T.ncard} := by
    intro m hm
    have hIio : {j : ℕ | j < m + 1} ⊆ T := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hdown m hm j hlt
      · exact hm
    have hle := Set.ncard_le_ncard hIio hfin
    rw [hrange, Set.ncard_coe_finset, Finset.card_range] at hle
    exact hle
  have hcard_eq : T.ncard = ({j : ℕ | j < T.ncard} : Set ℕ).ncard := by
    rw [hrange, Set.ncard_coe_finset, Finset.card_range]
  have hEq : T = {j : ℕ | j < T.ncard} :=
    Set.eq_of_subset_of_ncard_le hsub (le_of_eq hcard_eq.symm)
      (by rw [hrange]; exact Set.toFinite _)
  intro m
  conv_lhs => rw [hEq]
  exact Iff.rfl

private theorem vectorClock_eq_ncard {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) (e : Ev) (p : Proc) :
    vectorClock H e p =
      ({e' : Ev | H.proc e' = p ∧ (e' = e ∨ HappensBeforeCausalOrder H e' e)} : Set Ev).ncard := by
  rw [vectorClock_def, Nat.card_coe_set_eq]

private theorem mem_causalPast_iff_seq_lt_vectorClock {Proc : Type u} {Ev : Type v} [Finite Ev]
    (H : MessagePassingHistory Proc Ev) (e e' : Ev) (p : Proc) (hp : H.proc e' = p) :
    (e' = e ∨ HappensBeforeCausalOrder H e' e) ↔ H.seq e' < vectorClock H e p := by
  let S : Set Ev := {x : Ev | H.proc x = p ∧ (x = e ∨ HappensBeforeCausalOrder H x e)}
  let T : Set ℕ := H.seq '' S
  have hinj : Set.InjOn H.seq S := fun x hx y hy hseq =>
    H.local_inj x y (hx.1.trans hy.1.symm) hseq
  have hTcard : T.ncard = vectorClock H e p := by
    rw [vectorClock_eq_ncard, hinj.ncard_image]
  have hdown : ∀ m ∈ T, ∀ j < m, j ∈ T := by
    rintro m ⟨x, hx, rfl⟩ j hj
    obtain ⟨y, hyp, hyseq⟩ := H.seq_downward x j hj
    have hyx : HappensBeforeCausalOrder H y x := happensBefore_of_local H hyp (by omega)
    refine ⟨y, ⟨hyp.trans hx.1, Or.inr ?_⟩, hyseq⟩
    rcases hx.2 with rfl | hxe
    · exact hyx
    · exact happensBefore_trans H hyx hxe
  have hchar := card_eq_of_downward_nat_set ((Set.toFinite S).image H.seq) hdown (H.seq e')
  rw [hTcard] at hchar
  rw [← hchar]
  constructor
  · intro h; exact ⟨e', ⟨hp, h⟩, rfl⟩
  · rintro ⟨x, hx, hseq⟩
    have hxEq : x = e' := H.local_inj x e' (hx.1.trans hp.symm) hseq
    subst hxEq; exact hx.2

/-- Self-coordinate law of the Mattern-Fidge vector clock: at its own process, an event's vector
clock entry equals its sequence number plus one. -/
theorem vectorClock_self {Proc : Type u} {Ev : Type v} [Finite Ev]
    (H : MessagePassingHistory Proc Ev) (e : Ev) :
    vectorClock H e (H.proc e) = H.seq e + 1 := by
  have hlt : H.seq e < vectorClock H e (H.proc e) :=
    (mem_causalPast_iff_seq_lt_vectorClock H e e (H.proc e) rfl).mp (Or.inl rfl)
  let S : Set Ev := {x : Ev | H.proc x = H.proc e ∧ (x = e ∨ HappensBeforeCausalOrder H x e)}
  have himg : H.seq '' S ⊆ ↑(Finset.range (H.seq e + 1)) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    rcases hx.2 with rfl | hxe
    · omega
    · by_contra hseq
      push Not at hseq
      exact happensBefore_asymm H hxe (happensBefore_of_local H hx.1.symm (by omega))
  have hinj : Set.InjOn H.seq S := fun x hx y hy hseq =>
    H.local_inj x y (hx.1.trans hy.1.symm) hseq
  have hle : vectorClock H e (H.proc e) ≤ H.seq e + 1 := by
    rw [vectorClock_eq_ncard, ← hinj.ncard_image]
    calc (H.seq '' S).ncard
        ≤ (↑(Finset.range (H.seq e + 1)) : Set ℕ).ncard :=
          Set.ncard_le_ncard himg (Set.toFinite _)
      _ = H.seq e + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
  omega

/-- Pointwise monotonicity of the Mattern-Fidge vector clock along the happens-before order. -/
theorem vectorClock_le_of_happensBefore {Proc : Type u} {Ev : Type v} [Finite Ev]
    (H : MessagePassingHistory Proc Ev) {e₁ e₂ : Ev}
    (h : HappensBeforeCausalOrder H e₁ e₂) (p : Proc) :
    vectorClock H e₁ p ≤ vectorClock H e₂ p := by
  rw [vectorClock_eq_ncard, vectorClock_eq_ncard]
  refine Set.ncard_le_ncard (fun x hx => ⟨hx.1, Or.inr ?_⟩) (Set.toFinite _)
  rcases hx.2 with rfl | hx1
  · exact h
  · exact happensBefore_trans H hx1 h

/-- Pointwise monotonicity along local program order. -/
theorem vectorClock_le_of_local {Proc : Type u} {Ev : Type v} [Finite Ev]
    (H : MessagePassingHistory Proc Ev) {e₁ e₂ : Ev}
    (hp : H.proc e₁ = H.proc e₂) (hs : H.seq e₁ < H.seq e₂) (p : Proc) :
    vectorClock H e₁ p ≤ vectorClock H e₂ p :=
  vectorClock_le_of_happensBefore H (happensBefore_of_local H hp hs) p

/-- Pointwise monotonicity across a direct message transmission. -/
theorem vectorClock_le_of_msg {Proc : Type u} {Ev : Type v} [Finite Ev]
    (H : MessagePassingHistory Proc Ev) {s r : Ev} (hm : H.msgStep s r) (p : Proc) :
    vectorClock H s p ≤ vectorClock H r p :=
  vectorClock_le_of_happensBefore H (happensBefore_of_msg H hm) p

/-- Mattern-Fidge isomorphism theorem: in any finite message-passing history, `e₁` causally
precedes `e₂` if and only if the vector clock of `e₁` is strictly below that of `e₂` in the
pointwise order on `Proc → ℕ`. -/
theorem vectorClock_orderEmbedding_iff_causal {Proc : Type u} {Ev : Type v} [Finite Ev]
    (H : MessagePassingHistory Proc Ev) (e₁ e₂ : Ev) :
    HappensBeforeCausalOrder H e₁ e₂ ↔ vectorClock H e₁ < vectorClock H e₂ := by
  constructor
  · intro h12
    rw [Pi.lt_def]
    refine ⟨fun p => vectorClock_le_of_happensBefore H h12 p, H.proc e₂, ?_⟩
    rw [vectorClock_eq_ncard, vectorClock_eq_ncard]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx => ⟨hx.1, Or.inr ?_⟩, ?_⟩
    · rcases hx.2 with rfl | hx1
      · exact h12
      · exact happensBefore_trans H hx1 h12
    · intro heq
      have hmem : e₂ ∈ {x : Ev | H.proc x = H.proc e₂ ∧
          (x = e₂ ∨ HappensBeforeCausalOrder H x e₂)} := ⟨rfl, Or.inl rfl⟩
      rw [← heq] at hmem
      rcases hmem.2 with rfl | h21
      · exact happensBefore_irrefl H e₂ h12
      · exact happensBefore_asymm H h12 h21
  · intro hlt
    rw [Pi.lt_def] at hlt
    obtain ⟨hle, q, hq⟩ := hlt
    have hseq : H.seq e₁ < vectorClock H e₂ (H.proc e₁) := by
      have hself := vectorClock_self H e₁
      have hle1 : vectorClock H e₁ (H.proc e₁) ≤ vectorClock H e₂ (H.proc e₁) := hle (H.proc e₁)
      omega
    rcases (mem_causalPast_iff_seq_lt_vectorClock H e₂ e₁ (H.proc e₁) rfl).mpr hseq with rfl | h12
    · exact absurd hq (lt_irrefl _)
    · exact h12

private theorem happensBefore_last_step {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) {x e : Ev} (h : HappensBeforeCausalOrder H x e) :
    ∃ y : Ev, (x = y ∨ HappensBeforeCausalOrder H x y) ∧
      ((H.proc y = H.proc e ∧ H.seq y < H.seq e) ∨ H.msgStep y e) := by
  cases h with
  | single hstep => exact ⟨x, Or.inl rfl, hstep⟩
  | tail hxy hstep => exact ⟨_, Or.inr hxy, hstep⟩

private theorem le_local_pred_of_seq_lt {Proc : Type u} {Ev : Type v}
    (H : MessagePassingHistory Proc Ev) {e_prev e y : Ev}
    (hp : H.proc e_prev = H.proc e) (hs : H.seq e = H.seq e_prev + 1)
    (hyp : H.proc y = H.proc e) (hys : H.seq y < H.seq e) :
    y = e_prev ∨ HappensBeforeCausalOrder H y e_prev := by
  rcases eq_or_lt_of_le (show H.seq y ≤ H.seq e_prev by omega) with hEq | hlt
  · exact Or.inl (H.local_inj y e_prev (hyp.trans hp.symm) hEq)
  · exact Or.inr (happensBefore_of_local H (hyp.trans hp.symm) hlt)

/-- Mattern-Fidge update equation for a non-receive event with a local predecessor: all foreign
coordinates copy the predecessor, while the event's own coordinate increments by `1`. -/
theorem vectorClock_update_local {Proc : Type u} {Ev : Type v} [DecidableEq Proc] [Finite Ev]
    (H : MessagePassingHistory Proc Ev) {e_prev e : Ev}
    (hp : H.proc e_prev = H.proc e) (hs : H.seq e = H.seq e_prev + 1)
    (hnoMsg : ∀ s : Ev, ¬ H.msgStep s e) (p : Proc) :
    vectorClock H e p =
      if p = H.proc e then vectorClock H e_prev p + 1 else vectorClock H e_prev p := by
  split_ifs with hpe
  · subst hpe; rw [vectorClock_self, ← hp, vectorClock_self, hs]
  · rw [vectorClock_eq_ncard, vectorClock_eq_ncard]
    congr 1; ext x
    constructor
    · rintro ⟨hxp, rfl | hxe⟩
      · exact absurd hxp.symm hpe
      · obtain ⟨y, hxy, hy⟩ := happensBefore_last_step H hxe
        rcases hy with ⟨hyp, hys⟩ | hm
        · have hyprev := le_local_pred_of_seq_lt H hp hs hyp hys
          refine ⟨hxp, ?_⟩
          rcases hxy with rfl | hxy'
          · exact hyprev
          · rcases hyprev with rfl | hyp'
            · exact Or.inr hxy'
            · exact Or.inr (happensBefore_trans H hxy' hyp')
        · exact False.elim (hnoMsg y hm)
    · rintro ⟨hxp, rfl | hxp'⟩
      · exact ⟨hxp, Or.inr (happensBefore_of_local H hp (by omega))⟩
      · exact ⟨hxp, Or.inr (happensBefore_trans H hxp' (happensBefore_of_local H hp (by omega)))⟩

/-- Mattern-Fidge update equation for a receive event at sequence number `0` (no local
predecessor): foreign coordinates copy the sender's vector clock, and the receiver's own
coordinate is `1`. -/
theorem vectorClock_update_msg_zero {Proc : Type u} {Ev : Type v} [DecidableEq Proc] [Finite Ev]
    (H : MessagePassingHistory Proc Ev) {s e : Ev}
    (hs0 : H.seq e = 0) (hm : H.msgStep s e) (p : Proc) :
    vectorClock H e p = if p = H.proc e then 1 else vectorClock H s p := by
  split_ifs with hpe
  · subst hpe; rw [vectorClock_self, hs0]
  · rw [vectorClock_eq_ncard, vectorClock_eq_ncard]
    congr 1; ext x
    constructor
    · rintro ⟨hxp, rfl | hxe⟩
      · exact absurd hxp.symm hpe
      · obtain ⟨y, hxy, hy⟩ := happensBefore_last_step H hxe
        rcases hy with ⟨_, hys⟩ | hmy
        · omega
        · rw [H.msg_unique_sender y s e hmy hm] at hxy; exact ⟨hxp, hxy⟩
    · rintro ⟨hxp, rfl | hxs⟩
      · exact ⟨hxp, Or.inr (happensBefore_of_msg H hm)⟩
      · exact ⟨hxp, Or.inr (happensBefore_trans H hxs (happensBefore_of_msg H hm))⟩

/-- Mattern-Fidge update equation for a receive event with a local predecessor: foreign
coordinates take the coordinatewise maximum of the local predecessor and the sender, while the
receiver's own coordinate increments by `1`. -/
theorem vectorClock_update_msg_succ {Proc : Type u} {Ev : Type v} [DecidableEq Proc] [Finite Ev]
    (H : MessagePassingHistory Proc Ev) {e_prev s e : Ev}
    (hp : H.proc e_prev = H.proc e) (hs : H.seq e = H.seq e_prev + 1)
    (hm : H.msgStep s e) (p : Proc) :
    vectorClock H e p =
      if p = H.proc e then
        max (vectorClock H e_prev p) (vectorClock H s p) + 1
      else
        max (vectorClock H e_prev p) (vectorClock H s p) := by
  split_ifs with hpe
  · subst hpe
    have hs_le : vectorClock H s (H.proc e) ≤ vectorClock H e_prev (H.proc e) := by
      have hlt : vectorClock H s (H.proc e) < vectorClock H e (H.proc e) := by
        by_contra hge
        push Not at hge
        have hself : H.seq e < vectorClock H s (H.proc e) := by
          have := vectorClock_self H e; omega
        rcases (mem_causalPast_iff_seq_lt_vectorClock H s e (H.proc e) rfl).mpr hself with
          rfl | hes
        · exact happensBefore_irrefl H _ (happensBefore_of_msg H hm)
        · exact happensBefore_asymm H (happensBefore_of_msg H hm) hes
      have h1 := vectorClock_self H e
      have h2 := vectorClock_self H e_prev
      rw [hp] at h2; omega
    rw [max_eq_left hs_le, vectorClock_self, ← hp, vectorClock_self, hs]
  · have hge : max (vectorClock H e_prev p) (vectorClock H s p) ≤ vectorClock H e p :=
      max_le (vectorClock_le_of_local H hp (by omega) p) (vectorClock_le_of_msg H hm p)
    let M := max (vectorClock H e_prev p) (vectorClock H s p)
    let S : Set Ev := {x : Ev | H.proc x = p ∧ (x = e ∨ HappensBeforeCausalOrder H x e)}
    have himg : H.seq '' S ⊆ ↑(Finset.range M) := by
      rintro _ ⟨x, ⟨hxp, rfl | hxe⟩, rfl⟩
      · exact absurd hxp.symm hpe
      · simp only [Finset.mem_coe, Finset.mem_range]
        obtain ⟨y, hxy, hy⟩ := happensBefore_last_step H hxe
        rcases hy with ⟨hyp, hys⟩ | hmy
        · have hyprev := le_local_pred_of_seq_lt H hp hs hyp hys
          have hxprev : x = e_prev ∨ HappensBeforeCausalOrder H x e_prev := by
            rcases hxy with rfl | hxy'
            · exact hyprev
            · rcases hyprev with rfl | hyp'
              · exact Or.inr hxy'
              · exact Or.inr (happensBefore_trans H hxy' hyp')
          exact lt_of_lt_of_le
            ((mem_causalPast_iff_seq_lt_vectorClock H e_prev x p hxp).mp hxprev) (le_max_left _ _)
        · rw [H.msg_unique_sender y s e hmy hm] at hxy
          exact lt_of_lt_of_le
            ((mem_causalPast_iff_seq_lt_vectorClock H s x p hxp).mp hxy) (le_max_right _ _)
    have hinj : Set.InjOn H.seq S := fun x hx y hy hseq =>
      H.local_inj x y (hx.1.trans hy.1.symm) hseq
    have hle : vectorClock H e p ≤ M := by
      rw [vectorClock_eq_ncard, ← hinj.ncard_image]
      calc (H.seq '' S).ncard
          ≤ (↑(Finset.range M) : Set ℕ).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
        _ = M := by rw [Set.ncard_coe_finset, Finset.card_range]
    exact le_antisymm hle hge

private def crownSucc {n : ℕ} (hn : 0 < n) (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩

private theorem crownSucc_inj {n : ℕ} (hn : 0 < n) : Function.Injective (crownSucc hn) := by
  intro i j h
  have hval : (i.val + 1) % n = (j.val + 1) % n := congrArg Fin.val h
  ext
  have hi := i.isLt; have hj := j.isLt
  by_cases hi' : i.val + 1 < n <;> by_cases hj' : j.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hval; omega
  · have : j.val + 1 = n := by omega
    rw [Nat.mod_eq_of_lt hi', this, Nat.mod_self] at hval; omega
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hval; omega
  · omega

private theorem crownSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    crownSucc (by omega : 0 < n) i ≠ i := by
  intro h
  have hval : (i.val + 1) % n = i.val := congrArg Fin.val h
  have hi := i.isLt
  by_cases hi' : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi'] at hval; omega
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self] at hval; omega

private def crownPred {n : ℕ} (hn : 0 < n) (p : Fin n) : Fin n :=
  ⟨(p.val + n - 1) % n, Nat.mod_lt _ hn⟩

private theorem crownSucc_crownPred {n : ℕ} (hn : 0 < n) (p : Fin n) :
    crownSucc hn (crownPred hn p) = p := by
  ext; dsimp [crownSucc, crownPred]
  by_cases hp : p.val = 0
  · rw [hp]; simp [Nat.sub_add_cancel hn]
  · have hlt : p.val - 1 < n := by omega
    rw [show p.val + n - 1 = n + (p.val - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt p.isLt]

private def crownMsgSender {n : ℕ} (hn : 2 ≤ n) (r : Fin n × Fin (2 * n + 2)) :
    Option (Fin n × Fin (2 * n + 2)) :=
  if h : n + 1 ≤ r.2.val ∧ r.2.val < 2 * n + 1 then
    let i : Fin n := ⟨r.2.val - (n + 1), by omega⟩
    let j : Fin n := crownPred (by omega) r.1
    if i ≠ j ∧ i ≠ r.1 then some (i, ⟨j.val + 1, by omega⟩) else none
  else none

private theorem crownMsgSender_eq_some_iff {n : ℕ} (hn : 2 ≤ n) (s r : Fin n × Fin (2 * n + 2)) :
    crownMsgSender hn r = some s ↔
      ∃ i j : Fin n, i ≠ j ∧ i ≠ crownSucc (by omega) j ∧
        s = (i, ⟨j.val + 1, by omega⟩) ∧
        r = (crownSucc (by omega) j, ⟨n + 1 + i.val, by omega⟩) := by
  constructor
  · intro h; dsimp only [crownMsgSender] at h; split_ifs at h with h1 h2
    obtain rfl := Option.some.inj h
    refine ⟨⟨r.2.val - (n + 1), by omega⟩, crownPred (by omega) r.1, h2.1, ?_, rfl, ?_⟩
    · rw [crownSucc_crownPred]; exact h2.2
    · exact Prod.ext (crownSucc_crownPred _ r.1).symm (Fin.ext (by dsimp only; omega))
  · rintro ⟨i, j, hij, hic, rfl, rfl⟩
    have hp : crownPred (by omega) (crownSucc (by omega) j) = j :=
      crownSucc_inj (by omega) (crownSucc_crownPred _ _)
    have h1 : n + 1 ≤ (⟨n + 1 + i.val, by omega⟩ : Fin (2 * n + 2)).val ∧
        (⟨n + 1 + i.val, by omega⟩ : Fin (2 * n + 2)).val < 2 * n + 1 := by dsimp only; omega
    simp [crownMsgSender, h1, hp, hij, hic]

private theorem crownMsgSender_seq_lt {n : ℕ} (hn : 2 ≤ n) {s r : Fin n × Fin (2 * n + 2)}
    (h : crownMsgSender hn r = some s) : s.2.val < r.2.val := by
  rcases (crownMsgSender_eq_some_iff hn s r).mp h with ⟨i, j, _, _, rfl, rfl⟩; dsimp only; omega

private theorem crown_trans_seq_lt {n : ℕ} (hn : 2 ≤ n) {x y : Fin n × Fin (2 * n + 2)}
    (h : Relation.TransGen
      (fun a b => (a.1 = b.1 ∧ a.2.val < b.2.val) ∨ crownMsgSender hn b = some a) x y) :
    x.2.val < y.2.val := by
  induction h with
  | single hstep => exact hstep.elim (fun h => h.2) (crownMsgSender_seq_lt hn)
  | tail _ hstep ih =>
    exact hstep.elim (fun h => lt_trans ih h.2)
      (fun hm => lt_trans ih (crownMsgSender_seq_lt hn hm))

private def crownHistory (n : ℕ) (hn : 2 ≤ n) :
    MessagePassingHistory (Fin n) (Fin n × Fin (2 * n + 2)) where
  proc := Prod.fst
  seq := fun e => e.2.val
  local_inj := fun _ _ hp hs => Prod.ext hp (Fin.ext hs)
  seq_downward := fun e k hk => ⟨(e.1, ⟨k, lt_trans hk e.2.isLt⟩), rfl, rfl⟩
  msgSender := crownMsgSender hn
  acyclic := fun _ h => lt_irrefl _ (crown_trans_seq_lt hn h)

private theorem crown_seq_strict {n : ℕ} (hn : 2 ≤ n) {x y : Fin n × Fin (2 * n + 2)}
    (h : HappensBeforeCausalOrder (crownHistory n hn) x y) : x.2.val < y.2.val :=
  crown_trans_seq_lt hn h

/-- Charron-Bost dimension lower bound: for every `n >= 1`, there exists a finite `n`-process
message-passing history whose happens-before causal order cannot be order-embedded into
`Fin d → ℕ` for any dimension `d < n`. -/
theorem charronBost_vectorClock_dimension_lowerBound (n : ℕ) (hn : 1 ≤ n) :
    ∃ (Ev : Type) (_ : Fintype Ev) (H : MessagePassingHistory (Fin n) Ev),
      ∀ (d : ℕ) (φ : Ev → Fin d → ℕ),
        (∀ e₁ e₂ : Ev, HappensBeforeCausalOrder H e₁ e₂ ↔ φ e₁ < φ e₂) → n ≤ d := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · let H1 : MessagePassingHistory (Fin 1) (Fin 2) :=
      { proc := fun _ => ⟨0, by omega⟩, seq := fun e => e.val
        local_inj := fun _ _ _ hs => Fin.ext hs
        seq_downward := fun _ k hk => ⟨⟨k, by omega⟩, rfl, rfl⟩
        msgSender := fun _ => none
        acyclic := fun e h => by
          have hlt : ∀ x y : Fin 2, Relation.TransGen (fun a b : Fin 2 =>
              ((⟨0, by omega⟩ : Fin 1) = ⟨0, by omega⟩ ∧ a.val < b.val) ∨ none = some a)
              x y → x.val < y.val := by
            intro x y hxy; induction hxy with
            | single hs => exact hs.elim (fun h => h.2) (fun hm => by cases hm)
            | tail _ hs ih => exact hs.elim (fun h => lt_trans ih h.2) (fun hm => by cases hm)
          exact lt_irrefl _ (hlt e e h) }
    refine ⟨Fin 2, inferInstance, H1, fun d φ hφ => ?_⟩
    have hlt : φ 0 < φ 1 := (hφ 0 1).mp (happensBefore_of_local H1 rfl (by decide))
    rw [Pi.lt_def] at hlt; obtain ⟨_, c, _⟩ := hlt; have := c.isLt; omega
  · have hn2' : 2 ≤ n := hn2; let H := crownHistory n hn2'
    refine ⟨Fin n × Fin (2 * n + 2), inferInstance, H, fun d φ hφ => ?_⟩
    let a : Fin n → Fin n × Fin (2 * n + 2) := fun i => (i, ⟨0, by omega⟩)
    let b : Fin n → Fin n × Fin (2 * n + 2) :=
      fun j => (crownSucc (by omega) j, ⟨2 * n + 1, by omega⟩)
    have hab : ∀ i j : Fin n, i ≠ j → HappensBeforeCausalOrder H (a i) (b j) := by
      intro i j hij
      by_cases hEq : i = crownSucc (by omega) j
      · exact happensBefore_of_local H hEq (by dsimp [H, crownHistory, a, b]; omega)
      · let s : Fin n × Fin (2 * n + 2) := (i, ⟨j.val + 1, by omega⟩)
        let r : Fin n × Fin (2 * n + 2) := (crownSucc (by omega) j, ⟨n + 1 + i.val, by omega⟩)
        exact happensBefore_trans H (happensBefore_trans H
          (happensBefore_of_local H (e₁ := a i) (e₂ := s) rfl
            (by dsimp [H, crownHistory, a, s]; omega))
          (happensBefore_of_msg H (s := s) (r := r)
            ((crownMsgSender_eq_some_iff hn2' s r).mpr ⟨i, j, hij, hEq, rfl, rfl⟩)))
          (happensBefore_of_local H (e₁ := r) (e₂ := b j) rfl
            (by dsimp [H, crownHistory, r, b]; omega))
    have hnot_aa : ∀ i : Fin n, ¬ HappensBeforeCausalOrder H (a i) (b i) := by
      intro i h
      have hpath : ∀ y : Fin n × Fin (2 * n + 2), HappensBeforeCausalOrder H (a i) y →
          y.1 = i ∨ (n + 1 ≤ y.2.val ∧ ∃ j : Fin n, i ≠ j ∧ y.1 = crownSucc (by omega) j) := by
        intro y hy
        induction hy with
        | single hstep =>
          rcases hstep with ⟨hp, _⟩ | hm
          · exact Or.inl hp.symm
          · rcases (crownMsgSender_eq_some_iff hn2' _ _).mp hm with ⟨i', j, hij', _, hs, rfl⟩
            obtain rfl : i = i' := congrArg Prod.fst hs
            exact Or.inr ⟨by dsimp only; omega, j, hij', rfl⟩
        | @tail z w _ hstep ih =>
          rcases ih with hzp | ⟨hzseq, j, hij, hzj⟩
          · rcases hstep with ⟨hzw, _⟩ | hm
            · exact Or.inl (hzw.symm.trans hzp)
            · rcases (crownMsgSender_eq_some_iff hn2' _ _).mp hm with ⟨i', j', hij', _, hs, rfl⟩
              obtain rfl : i = i' := hzp.symm.trans (congrArg Prod.fst hs)
              exact Or.inr ⟨by dsimp only; omega, j', hij', rfl⟩
          · rcases hstep with ⟨hzw, hseq⟩ | hm
            · dsimp [H, crownHistory] at hseq
              exact Or.inr ⟨by omega, j, hij, hzw.symm.trans hzj⟩
            · rcases (crownMsgSender_eq_some_iff hn2' _ _).mp hm with ⟨_, j', _, _, hs, _⟩
              have hz2 : z.2.val = j'.val + 1 := congrArg (fun e => e.2.val) hs
              have := j'.isLt; omega
      rcases hpath (b i) h with hpi | ⟨_, j, hij, hbi⟩
      · exact crownSucc_ne_self hn2' i hpi
      · exact hij (crownSucc_inj (by omega) hbi)
    have hex_coord : ∀ i : Fin n, ∃ c : Fin d, φ (b i) c < φ (a i) c := by
      intro i
      have hnotlt : ¬ φ (a i) < φ (b i) := fun hlt => hnot_aa i ((hφ (a i) (b i)).mpr hlt)
      have hne : φ (a i) ≠ φ (b i) := by
        intro hEq
        let j := crownSucc (by omega) i
        have hlt : φ (a i) < φ (b j) :=
          (hφ (a i) (b j)).mp (hab i j (crownSucc_ne_self hn2' i).symm)
        rw [hEq] at hlt
        have hseq := crown_seq_strict hn2' ((hφ (b i) (b j)).mpr hlt)
        dsimp [b] at hseq; omega
      by_contra hall
      push Not at hall
      exact hnotlt (lt_of_le_of_ne hall hne)
    choose c hc using hex_coord
    have hcinj : Function.Injective c := by
      intro i j hij
      by_contra hne
      have h1 : φ (a i) (c i) ≤ φ (b j) (c i) := le_of_lt ((hφ (a i) (b j)).mp (hab i j hne)) (c i)
      have h2 : φ (a j) (c i) ≤ φ (b i) (c i) :=
        le_of_lt ((hφ (a j) (b i)).mp (hab j i (Ne.symm hne))) (c i)
      have h3 := hc i
      have h5 : φ (b j) (c i) < φ (a j) (c i) := by rw [hij]; exact hc j
      omega
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hcinj

/-! ## Part 3: Synchronous Byzantine Agreement Threshold (`n >= 3f + 1`) -/

/-- A deterministic `r`-round synchronous distributed protocol for `n` processes with input and
decision value domain `V`, local state space `State`, and message alphabet `Msg`. -/
structure SynchronousProtocol (n r : ℕ) (V : Type u) (State : Type v) (Msg : Type w) where
  /-- Initial local state of process `i` on input `v`. -/
  init : Fin n → V → State
  /-- Message sent by process `j` in round `t` from state `s` to recipient `i`. -/
  send : Fin n → Fin r → State → Fin n → Msg
  /-- State transition of process `i` in round `t` given its current state and received messages. -/
  trans : Fin n → Fin r → State → (Fin n → Msg) → State
  /-- Decision value extracted by process `i` from its final state after `r` rounds. -/
  decide : Fin n → State → V

/-- Deterministic state evolution of a synchronous protocol under a set `F` of Byzantine faulty
processes, initial input vector `input`, and arbitrary adversarial message matrix `byzMsg`. -/
def byzantineState {n r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    (P : SynchronousProtocol n r V State Msg) (F : Finset (Fin n))
    (input : Fin n → V) (byzMsg : Fin r → Fin n → Fin n → Msg) :
    (t : ℕ) → t ≤ r → Fin n → State
  | 0, _, i => P.init i (input i)
  | t + 1, ht, i =>
      let prev := byzantineState P F input byzMsg t (Nat.le_of_succ_le ht)
      let rd : Fin r := ⟨t, ht⟩
      P.trans i rd (prev i) (fun j =>
        if j ∈ F then byzMsg rd j i else P.send j rd (prev j) i)

/-- Initial state unfolding of `byzantineState`. -/
@[simp]
theorem byzantineState_zero {n r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    (P : SynchronousProtocol n r V State Msg) (F : Finset (Fin n))
    (input : Fin n → V) (byzMsg : Fin r → Fin n → Fin n → Msg)
    (h0 : 0 ≤ r) (i : Fin n) :
    byzantineState P F input byzMsg 0 h0 i = P.init i (input i) := by
  unfold byzantineState; rfl

/-- One-round step unfolding of `byzantineState`. -/
@[simp]
theorem byzantineState_succ {n r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    (P : SynchronousProtocol n r V State Msg) (F : Finset (Fin n))
    (input : Fin n → V) (byzMsg : Fin r → Fin n → Fin n → Msg)
    (t : ℕ) (ht : t + 1 ≤ r) (i : Fin n) :
    byzantineState P F input byzMsg (t + 1) ht i =
      P.trans i ⟨t, ht⟩
        (byzantineState P F input byzMsg t (Nat.le_of_succ_le ht) i)
        (fun j =>
          if j ∈ F then byzMsg ⟨t, ht⟩ j i
          else P.send j ⟨t, ht⟩
            (byzantineState P F input byzMsg t (Nat.le_of_succ_le ht) j) i) := by
  rw [byzantineState]

/-- Decision value output by process `i` at the end of an `r`-round Byzantine execution. -/
def byzantineDecision {n r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    (P : SynchronousProtocol n r V State Msg) (F : Finset (Fin n))
    (input : Fin n → V) (byzMsg : Fin r → Fin n → Fin n → Msg) (i : Fin n) : V :=
  P.decide i (byzantineState P F input byzMsg r le_rfl i)

/-- Definitional unfolding of `byzantineDecision`. -/
theorem byzantineDecision_def {n r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    (P : SynchronousProtocol n r V State Msg) (F : Finset (Fin n))
    (input : Fin n → V) (byzMsg : Fin r → Fin n → Fin n → Msg) (i : Fin n) :
    byzantineDecision P F input byzMsg i =
      P.decide i (byzantineState P F input byzMsg r le_rfl i) := by
  unfold byzantineDecision; rfl

/-- A synchronous protocol solves `f`-resilient Byzantine Agreement if, for every faulty set `F`
of cardinality at most `f`, every input assignment, and every adversarial message schedule, all
honest processes decide the same value (Agreement) and whenever all honest processes share an
input `v`, every honest process decides `v` (Validity). -/
def SolvesByzantineAgreement {n r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    (P : SynchronousProtocol n r V State Msg) (f : ℕ) : Prop :=
  ∀ (F : Finset (Fin n)), F.card ≤ f →
    ∀ (input : Fin n → V) (byzMsg : Fin r → Fin n → Fin n → Msg),
      (∀ i, i ∉ F → ∀ j, j ∉ F →
        byzantineDecision P F input byzMsg i = byzantineDecision P F input byzMsg j) ∧
      (∀ v : V, (∀ i, i ∉ F → input i = v) →
        ∀ i, i ∉ F → byzantineDecision P F input byzMsg i = v)

/-- Definitional unfolding of `SolvesByzantineAgreement`. -/
theorem SolvesByzantineAgreement_def {n r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    (P : SynchronousProtocol n r V State Msg) (f : ℕ) :
    SolvesByzantineAgreement P f =
      (∀ (F : Finset (Fin n)), F.card ≤ f →
        ∀ (input : Fin n → V) (byzMsg : Fin r → Fin n → Fin n → Msg),
          (∀ i, i ∉ F → ∀ j, j ∉ F →
            byzantineDecision P F input byzMsg i = byzantineDecision P F input byzMsg j) ∧
          (∀ v : V, (∀ i, i ∉ F → input i = v) →
            ∀ i, i ∉ F → byzantineDecision P F input byzMsg i = v)) := by
  unfold SolvesByzantineAgreement; rfl

/-- Applied characterization of `SolvesByzantineAgreement`. -/
@[simp]
theorem SolvesByzantineAgreement_iff {n r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    (P : SynchronousProtocol n r V State Msg) (f : ℕ) :
    SolvesByzantineAgreement P f ↔
      ∀ (F : Finset (Fin n)), F.card ≤ f →
        ∀ (input : Fin n → V) (byzMsg : Fin r → Fin n → Fin n → Msg),
          (∀ i, i ∉ F → ∀ j, j ∉ F →
            byzantineDecision P F input byzMsg i = byzantineDecision P F input byzMsg j) ∧
          (∀ v : V, (∀ i, i ∉ F → input i = v) →
            ∀ i, i ∉ F → byzantineDecision P F input byzMsg i = v) := by
  unfold SolvesByzantineAgreement; exact Iff.rfl

/-- Sharpness witness for `n = 1`: a single process trivially solves Byzantine Agreement in `0`
rounds for every fault bound `f`. -/
theorem byzantine_nEq1_trivial_witness (f : ℕ) (V : Type u) :
    ∃ P : SynchronousProtocol 1 0 V V PUnit, SolvesByzantineAgreement P f := by
  let P : SynchronousProtocol 1 0 V V PUnit :=
    { init := fun _ v => v
      send := fun _ t => Fin.elim0 t
      trans := fun _ t => Fin.elim0 t
      decide := fun _ s => s }
  refine ⟨P, fun F _ input byzMsg => ⟨fun i _ j _ => by rw [Subsingleton.elim i j],
    fun v hv i hi => hv i hi⟩⟩

/-- Impossibility of Byzantine Agreement for `n = 2` processes and `f >= 1` faults over any
nontrivial value domain. -/
theorem byzantine_nEq2_impossibility {r f : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    [Nontrivial V] (hf : 1 ≤ f) (P : SynchronousProtocol 2 r V State Msg) :
    ¬ SolvesByzantineAgreement P f := by
  intro hsol
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  let inpH : Fin 2 → V := fun i => if i = 0 then v₀ else v₁
  let inp0 : Fin 2 → V := fun _ => v₀
  let inp1 : Fin 2 → V := fun _ => v₁
  let dummyMsg : Fin r → Fin 2 → Fin 2 → Msg := fun rd j i => P.send j rd (P.init j v₀) i
  let stateH := byzantineState P ∅ inpH dummyMsg
  let simMsg : Fin r → Fin 2 → Fin 2 → Msg := fun rd j i =>
    P.send j rd (stateH rd.val (le_of_lt rd.isLt) j) i
  have hmatch0 : ∀ (t : ℕ) (ht : t ≤ r),
      byzantineState P {1} inp0 simMsg t ht 0 = stateH t ht 0 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [byzantineState_succ]
      congr 1
      · exact ih (Nat.le_of_succ_le ht)
      · funext j
        by_cases hj : j = 0
        · subst hj
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          simp only [Finset.mem_singleton, h01, ↓reduceIte, Finset.notMem_empty]
          rw [ih (Nat.le_of_succ_le ht)]
        · have hj1 : j = 1 := Fin.ext (by have := j.isLt; omega)
          subst hj1
          simp only [Finset.mem_singleton, ↓reduceIte, Finset.notMem_empty]; rfl
  have hmatch1 : ∀ (t : ℕ) (ht : t ≤ r),
      byzantineState P {0} inp1 simMsg t ht 1 = stateH t ht 1 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [byzantineState_succ]
      congr 1
      · exact ih (Nat.le_of_succ_le ht)
      · funext j
        by_cases hj : j = 0
        · subst hj
          simp only [Finset.mem_singleton, ↓reduceIte, Finset.notMem_empty]; rfl
        · have hj1 : j = 1 := Fin.ext (by have := j.isLt; omega)
          subst hj1
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [Finset.mem_singleton, h10, ↓reduceIte, Finset.notMem_empty]
          rw [ih (Nat.le_of_succ_le ht)]
  have hd0 : byzantineDecision P ∅ inpH dummyMsg 0 = v₀ := by
    have hval := (hsol {1} (by simp [hf]) inp0 simMsg).2 v₀ (fun _ _ => rfl) 0 (by decide)
    rw [byzantineDecision_def, hmatch0 r le_rfl] at hval; exact hval
  have hd1 : byzantineDecision P ∅ inpH dummyMsg 1 = v₁ := by
    have hval := (hsol {0} (by simp [hf]) inp1 simMsg).2 v₁ (fun _ _ => rfl) 1 (by decide)
    rw [byzantineDecision_def, hmatch1 r le_rfl] at hval; exact hval
  have hagree := (hsol ∅ (by simp) inpH dummyMsg).1 0 (by simp) 1 (by simp)
  exact hne (hd0.symm.trans (hagree.trans hd1))

private def hexPid (k : Fin 6) : Fin 3 :=
  ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩

private def hexNext (k : Fin 6) : Fin 6 :=
  ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩

private def hexPrev (k : Fin 6) : Fin 6 :=
  ⟨(k.val + 5) % 6, Nat.mod_lt _ (by omega)⟩

private def hexNbr (k : Fin 6) (j : Fin 3) : Fin 6 :=
  if j = hexPid k then k
  else if j = hexPid (hexNext k) then hexNext k
  else hexPrev k

private def hexState {r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    (P : SynchronousProtocol 3 r V State Msg) (v₀ v₁ : V) :
    (t : ℕ) → t ≤ r → Fin 6 → State
  | 0, _, k => P.init (hexPid k) (if k.val < 3 then v₀ else v₁)
  | t + 1, ht, k =>
      let prev := hexState P v₀ v₁ t (Nat.le_of_succ_le ht)
      let rd : Fin r := ⟨t, ht⟩
      P.trans (hexPid k) rd (prev k) (fun j =>
        P.send j rd (prev (hexNbr k j)) (hexPid k))

private theorem hex_cover_exec {r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    (P : SynchronousProtocol 3 r V State Msg) (v₀ v₁ : V) (k : Fin 6) :
    ∃ (inp : Fin 3 → V) (byzMsg : Fin r → Fin 3 → Fin 3 → Msg),
      inp (hexPid k) = (if k.val < 3 then v₀ else v₁) ∧
      inp (hexPid (hexNext k)) = (if (hexNext k).val < 3 then v₀ else v₁) ∧
      ∀ (t : ℕ) (ht : t ≤ r),
        byzantineState P {hexPid (hexPrev k)} inp byzMsg t ht (hexPid k) =
          hexState P v₀ v₁ t ht k ∧
        byzantineState P {hexPid (hexPrev k)} inp byzMsg t ht (hexPid (hexNext k)) =
          hexState P v₀ v₁ t ht (hexNext k) := by
  have hp12 : hexPid k ≠ hexPid (hexNext k) := by fin_cases k <;> decide
  have hp13 : hexPid k ≠ hexPid (hexPrev k) := by fin_cases k <;> decide
  have hp23 : hexPid (hexNext k) ≠ hexPid (hexPrev k) := by fin_cases k <;> decide
  have hnbr_k1 : hexNbr k (hexPid k) = k := by fin_cases k <;> decide
  have hnbr_k2 : hexNbr k (hexPid (hexNext k)) = hexNext k := by fin_cases k <;> decide
  have hnbr_k3 : hexNbr k (hexPid (hexPrev k)) = hexPrev k := by fin_cases k <;> decide
  have hnbr_n1 : hexNbr (hexNext k) (hexPid k) = k := by fin_cases k <;> decide
  have hnbr_n2 : hexNbr (hexNext k) (hexPid (hexNext k)) = hexNext k := by fin_cases k <;> decide
  have hnbr_n3 : hexNbr (hexNext k) (hexPid (hexPrev k)) = hexNext (hexNext k) := by
    fin_cases k <;> decide
  let inp : Fin 3 → V := fun j =>
    if j = hexPid k then (if k.val < 3 then v₀ else v₁)
    else if j = hexPid (hexNext k) then (if (hexNext k).val < 3 then v₀ else v₁)
    else v₀
  let byzMsg : Fin r → Fin 3 → Fin 3 → Msg := fun rd j i =>
    if i = hexPid k then
      P.send j rd (hexState P v₀ v₁ rd.val (le_of_lt rd.isLt) (hexPrev k)) (hexPid k)
    else
      P.send j rd (hexState P v₀ v₁ rd.val (le_of_lt rd.isLt) (hexNext (hexNext k)))
        (hexPid (hexNext k))
  refine ⟨inp, byzMsg, by simp [inp], by simp [inp, hp12.symm], fun t => ?_⟩
  induction t with
  | zero =>
    intro _
    exact ⟨by simp [byzantineState_zero, hexState, inp],
      by simp [byzantineState_zero, hexState, inp, hp12.symm]⟩
  | succ t ih =>
    intro ht
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le ht)
    have htri : ∀ j : Fin 3, j = hexPid k ∨ j = hexPid (hexNext k) ∨ j = hexPid (hexPrev k) := by
      intro j; fin_cases k <;> fin_cases j <;> decide
    refine ⟨?_, ?_⟩
    · simp only [byzantineState_succ, hexState]
      congr 1
      funext j
      rcases htri j with rfl | rfl | rfl
      · simp only [Finset.mem_singleton, hp13, ↓reduceIte, hnbr_k1, ih1]
      · simp only [Finset.mem_singleton, hp23, ↓reduceIte, hnbr_k2, ih2]
      · simp only [Finset.mem_singleton, ↓reduceIte, hnbr_k3, byzMsg]
    · simp only [byzantineState_succ, hexState]
      congr 1
      funext j
      rcases htri j with rfl | rfl | rfl
      · simp only [Finset.mem_singleton, hp13, ↓reduceIte, hnbr_n1, ih1]
      · simp only [Finset.mem_singleton, hp23, ↓reduceIte, hnbr_n2, ih2]
      · simp only [Finset.mem_singleton, ↓reduceIte, hnbr_n3, byzMsg, hp12.symm]

/-- Fischer-Lynch-Merritt hexagon covering-graph impossibility theorem: no synchronous protocol
for `3` processes tolerates `1` Byzantine fault over a nontrivial value domain. -/
theorem byzantine_nEq3_fEq1_impossibility {r : ℕ} {V : Type u} {State : Type v} {Msg : Type w}
    [Nontrivial V] (P : SynchronousProtocol 3 r V State Msg) :
    ¬ SolvesByzantineAgreement P 1 := by
  intro hsol
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  let d : Fin 6 → V := fun k => P.decide (hexPid k) (hexState P v₀ v₁ r le_rfl k)
  have hstep : ∀ k : Fin 6, d k = d (hexNext k) := by
    intro k
    obtain ⟨inp, byzMsg, _, _, hmatch⟩ := hex_cover_exec P v₀ v₁ k
    obtain ⟨hm1, hm2⟩ := hmatch r le_rfl
    have hnot1 : hexPid k ∉ ({hexPid (hexPrev k)} : Finset (Fin 3)) := by fin_cases k <;> decide
    have hnot2 : hexPid (hexNext k) ∉ ({hexPid (hexPrev k)} : Finset (Fin 3)) := by
      fin_cases k <;> decide
    have hagree := (hsol {hexPid (hexPrev k)} (by simp) inp byzMsg).1 _ hnot1 _ hnot2
    rw [byzantineDecision_def, byzantineDecision_def, hm1, hm2] at hagree
    exact hagree
  have hd0 : d 0 = v₀ := by
    obtain ⟨inp, byzMsg, hin1, hin2, hmatch⟩ := hex_cover_exec P v₀ v₁ 0
    obtain ⟨hm1, _⟩ := hmatch r le_rfl
    have hval := (hsol {hexPid (hexPrev 0)} (by simp) inp byzMsg).2 v₀
      (fun j hj => by
        have hcases : j = hexPid 0 ∨ j = hexPid (hexNext 0) := by
          fin_cases j <;> simp [hexPid, hexPrev, hexNext] at hj ⊢
        rcases hcases with rfl | rfl
        · simpa using hin1
        · simpa [hexNext] using hin2)
      (hexPid 0) (by decide)
    rw [byzantineDecision_def, hm1] at hval; exact hval
  have hd3 : d 3 = v₁ := by
    obtain ⟨inp, byzMsg, hin1, hin2, hmatch⟩ := hex_cover_exec P v₀ v₁ 3
    obtain ⟨hm1, _⟩ := hmatch r le_rfl
    have hval := (hsol {hexPid (hexPrev 3)} (by simp) inp byzMsg).2 v₁
      (fun j hj => by
        have hcases : j = hexPid 3 ∨ j = hexPid (hexNext 3) := by
          fin_cases j <;> simp [hexPid, hexPrev, hexNext] at hj ⊢
        rcases hcases with rfl | rfl
        · simpa using hin1
        · simpa [hexNext] using hin2)
      (hexPid 3) (by decide)
    rw [byzantineDecision_def, hm1] at hval; exact hval
  exact hne (hd0.symm.trans ((hstep 0).trans ((hstep 1).trans ((hstep 2).trans hd3))))

private def blockOf {n : ℕ} (i : Fin n) : Fin 3 :=
  ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩

private theorem block_card_le {n f : ℕ} (hle : n ≤ 3 * f) (b : Fin 3) :
    (Finset.univ.filter (fun i : Fin n => blockOf i = b)).card ≤ f := by
  let S := Finset.univ.filter (fun i : Fin n => blockOf i = b)
  let g : {i // i ∈ S} → Fin f := fun x => ⟨x.1.val / 3, by have := x.1.isLt; omega⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    have hdiv : x.1.val / 3 = y.1.val / 3 := congrArg Fin.val hxy
    have hmx : x.1.val % 3 = b.val := congrArg Fin.val (Finset.mem_filter.mp x.2).2
    have hmy : y.1.val % 3 = b.val := congrArg Fin.val (Finset.mem_filter.mp y.2).2
    exact Subtype.ext (Fin.ext (by omega))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hginj

/-- Pease-Shostak-Lamport / Fischer-Lynch-Merritt Byzantine threshold impossibility theorem:
whenever `1 <= f`, `2 <= n`, and `n <= 3f`, no deterministic synchronous protocol solves
`f`-resilient Byzantine Agreement over a nontrivial value domain. -/
theorem byzantineThreeGenerals_nLe3f_impossibility {n r f : ℕ}
    {V : Type u} {State : Type v} {Msg : Type w} [Nontrivial V]
    (hf : 1 ≤ f) (hn : 2 ≤ n) (hle : n ≤ 3 * f)
    (P : SynchronousProtocol n r V State Msg) :
    ¬ SolvesByzantineAgreement P f := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact byzantine_nEq2_impossibility hf P
  · intro hsol
    have hn3' : 3 ≤ n := hn3
    let rep : Fin 3 → Fin n := fun b => ⟨b.val, by omega⟩
    have hrep_block : ∀ b : Fin 3, blockOf (rep b) = b := by
      intro b; ext; dsimp [blockOf, rep]; exact Nat.mod_eq_of_lt b.isLt
    let Q : SynchronousProtocol 3 r V (Fin n → State) (Fin n → Fin n → Msg) :=
      { init := fun _ v i => P.init i v
        send := fun _ rd st _ j i => P.send j rd (st j) i
        trans := fun _ rd st inbox i =>
          P.trans i rd (st i) (fun j => inbox (blockOf j) j i)
        decide := fun b st => P.decide (rep b) (st (rep b)) }
    have hQ : SolvesByzantineAgreement Q 1 := by
      intro F₃ hF₃ input₃ byzMsg₃
      let Fn : Finset (Fin n) := Finset.univ.filter (fun i => blockOf i ∈ F₃)
      have hFn_card : Fn.card ≤ f := by
        rcases Finset.card_le_one_iff_subset_singleton.mp hF₃ with ⟨b, hb⟩
        have hsub : Fn ⊆ Finset.univ.filter (fun i : Fin n => blockOf i = b) := by
          intro i hi
          simp only [Fn, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact Finset.mem_singleton.mp (hb hi)
        exact le_trans (Finset.card_le_card hsub) (block_card_le hle b)
      let inputn : Fin n → V := fun i => input₃ (blockOf i)
      let byzMsgn : Fin r → Fin n → Fin n → Msg := fun rd j i =>
        byzMsg₃ rd (blockOf j) (blockOf i) j i
      have hsim : ∀ (t : ℕ) (ht : t ≤ r) (b : Fin 3), b ∉ F₃ →
          ∀ i : Fin n, blockOf i = b →
            byzantineState Q F₃ input₃ byzMsg₃ t ht b i =
              byzantineState P Fn inputn byzMsgn t ht i := by
        intro t
        induction t with
        | zero => intro _ b _ i hib; simp [byzantineState_zero, Q, inputn, hib]
        | succ t ih =>
          intro ht b hb i hib
          simp only [byzantineState_succ, Q]
          congr 1
          · exact ih (Nat.le_of_succ_le ht) b hb i hib
          · funext j
            by_cases hj : blockOf j ∈ F₃
            · have hjFn : j ∈ Fn := by simp [Fn, hj]
              simp only [hj, hjFn, ↓reduceIte, byzMsgn, hib]
            · have hjFn : j ∉ Fn := by simp [Fn, hj]
              simp only [hj, hjFn, ↓reduceIte]
              rw [ih (Nat.le_of_succ_le ht) (blockOf j) hj j rfl]
      have hdec : ∀ b : Fin 3, b ∉ F₃ →
          byzantineDecision Q F₃ input₃ byzMsg₃ b =
            byzantineDecision P Fn inputn byzMsgn (rep b) := by
        intro b hb
        rw [byzantineDecision_def, byzantineDecision_def]
        dsimp [Q]; rw [hsim r le_rfl b hb (rep b) (hrep_block b)]
      obtain ⟨hP_agree, hP_valid⟩ := hsol Fn hFn_card inputn byzMsgn
      refine ⟨fun b₁ hb₁ b₂ hb₂ => ?_, fun v hv b hb => ?_⟩
      · rw [hdec b₁ hb₁, hdec b₂ hb₂]
        exact hP_agree (rep b₁) (by simp [Fn, hrep_block, hb₁])
          (rep b₂) (by simp [Fn, hrep_block, hb₂])
      · rw [hdec b hb]
        exact hP_valid v (fun i hi => hv (blockOf i) (by simpa [Fn] using hi))
          (rep b) (by simp [Fn, hrep_block, hb])
    exact byzantine_nEq3_fEq1_impossibility Q hQ

/-! ### Verified `(f + 1)`-Round Exponential Information Gathering (EIG) Protocol -/

/-- Strict-majority aggregation over a finite set of voters `S ⊆ Fin n`: returns the unique
value held by strictly more than half of `S` if one exists, and `default` otherwise. -/
def strictMajority {n : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    (S : Finset (Fin n)) (g : Fin n → V) : V :=
  match (List.finRange n).find?
      (fun k => decide (k ∈ S ∧ S.card < 2 * (S.filter (fun x => g x = g k)).card)) with
  | some k => g k
  | none => default

/-- Definitional unfolding of `strictMajority`. -/
theorem strictMajority_def {n : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    (S : Finset (Fin n)) (g : Fin n → V) :
    strictMajority S g =
      match (List.finRange n).find?
          (fun k => decide (k ∈ S ∧ S.card < 2 * (S.filter (fun x => g x = g k)).card)) with
      | some k => g k
      | none => default := by
  unfold strictMajority; rfl

/-- If `v` holds strictly more than half of the votes in `S`, then `strictMajority S g = v`. -/
theorem strictMajority_eq_of_lt {n : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    {S : Finset (Fin n)} {g : Fin n → V} {v : V}
    (hv : S.card < 2 * (S.filter (fun x => g x = v)).card) :
    strictMajority S g = v := by
  have hne : (S.filter (fun x => g x = v)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, Finset.card_empty] at hv; omega
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨hx₀S, hx₀g⟩ := Finset.mem_filter.mp hx₀
  unfold strictMajority
  cases hfind : (List.finRange n).find?
      (fun k => decide (k ∈ S ∧ S.card < 2 * (S.filter (fun x => g x = g k)).card)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind x₀ (List.mem_finRange x₀)
    simp only [decide_eq_true_eq, not_and, not_lt] at hnone
    have := hnone hx₀S; rw [hx₀g] at this; omega
  | some k =>
    have hsome := List.find?_some hfind
    simp only [decide_eq_true_eq] at hsome
    obtain ⟨_, hk⟩ := hsome
    by_contra hne_v
    have hdisj : Disjoint (S.filter (fun x => g x = v)) (S.filter (fun x => g x = g k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne_v ((Finset.mem_filter.mp hx2).2.symm.trans (Finset.mem_filter.mp hx1).2)
    have hcard := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset (fun x => g x = v) S) (Finset.filter_subset (fun x => g x = g k) S))
    rw [Finset.card_union_of_disjoint hdisj] at hcard; omega

/-- Congruence for `strictMajority` under functions agreeing on `S`. -/
theorem strictMajority_congr {n : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    {S : Finset (Fin n)} {g₁ g₂ : Fin n → V} (h : ∀ x ∈ S, g₁ x = g₂ x) :
    strictMajority S g₁ = strictMajority S g₂ := by
  unfold strictMajority
  have hpred : (fun k : Fin n =>
      decide (k ∈ S ∧ S.card < 2 * (S.filter (fun x => g₁ x = g₁ k)).card)) =
      (fun k : Fin n =>
      decide (k ∈ S ∧ S.card < 2 * (S.filter (fun x => g₂ x = g₂ k)).card)) := by
    funext k
    by_cases hk : k ∈ S
    · have hfilt : S.filter (fun x => g₁ x = g₁ k) = S.filter (fun x => g₂ x = g₂ k) := by
        ext x; simp only [Finset.mem_filter]
        constructor <;> rintro ⟨hxS, hgx⟩
        · exact ⟨hxS, (h x hxS).symm.trans (hgx.trans (h k hk))⟩
        · exact ⟨hxS, (h x hxS).trans (hgx.trans (h k hk).symm)⟩
      simp [hk, hfilt]
    · simp [hk]
  rw [hpred]
  cases hfind : (List.finRange n).find?
      (fun k => decide (k ∈ S ∧ S.card < 2 * (S.filter (fun x => g₂ x = g₂ k)).card)) with
  | none => rfl
  | some k =>
    have hsome := List.find?_some hfind
    simp only [decide_eq_true_eq] at hsome
    exact h k hsome.1

/-- Non-repeating child indices extending a path label `σ` in the EIG tree. -/
def eigChildren (n : ℕ) (σ : List (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun k => k ∉ σ)

/-- Definitional unfolding of `eigChildren`. -/
theorem eigChildren_def (n : ℕ) (σ : List (Fin n)) :
    eigChildren n σ = Finset.univ.filter (fun k => k ∉ σ) := by
  unfold eigChildren; rfl

/-- Membership characterization for `eigChildren`. -/
@[simp]
theorem mem_eigChildren (n : ℕ) (σ : List (Fin n)) (k : Fin n) :
    k ∈ eigChildren n σ ↔ k ∉ σ := by
  simp [eigChildren_def]

/-- Bottom-up strict-majority resolution on an EIG value tree, indexed by remaining depth `d`
above the leaves. -/
def eigResolve {n : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    (val : List (Fin n) → V) : ℕ → List (Fin n) → V
  | 0, σ => val σ
  | d + 1, σ =>
      strictMajority (eigChildren n σ) (fun k => eigResolve val d (k :: σ))

/-- Leaf unfolding of `eigResolve`. -/
@[simp]
theorem eigResolve_zero {n : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    (val : List (Fin n) → V) (σ : List (Fin n)) :
    eigResolve val 0 σ = val σ := by
  unfold eigResolve; rfl

/-- Internal-node unfolding of `eigResolve`. -/
@[simp]
theorem eigResolve_succ {n : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    (val : List (Fin n) → V) (d : ℕ) (σ : List (Fin n)) :
    eigResolve val (d + 1) σ =
      strictMajority (eigChildren n σ) (fun k => eigResolve val d (k :: σ)) := by
  rw [eigResolve]

/-- The `(f + 1)`-round synchronous Exponential Information Gathering (EIG / Oral Messages)
protocol for `n` processes over a decidable inhabited value domain `V`. Path labels are stored
most-recent-sender first (`j :: τ`), and the final decision resolves the tree bottom-up by
strict majority over non-repeating extensions. -/
def eigProtocol (n f : ℕ) (V : Type u) [DecidableEq V] [Inhabited V] :
    SynchronousProtocol n (f + 1) V (List (Fin n) → V) (List (Fin n) → V) where
  init := fun _ v σ =>
    match σ with
    | [] => v
    | _ :: _ => default
  send := fun _ _ st _ => st
  trans := fun _ rd st inbox σ =>
    match σ with
    | [] => st []
    | j :: τ => if τ.length = rd.val then inbox j τ else st (j :: τ)
  decide := fun _ st => eigResolve st (f + 1) []

/-- Initial-state unfolding of `eigProtocol`. -/
@[simp]
theorem eigProtocol_init (n f : ℕ) (V : Type u) [DecidableEq V] [Inhabited V]
    (i : Fin n) (v : V) :
    (eigProtocol n f V).init i v = fun σ =>
      match σ with
      | [] => v
      | _ :: _ => default := by
  unfold eigProtocol; rfl

/-- Message-sending unfolding of `eigProtocol`. -/
@[simp]
theorem eigProtocol_send (n f : ℕ) (V : Type u) [DecidableEq V] [Inhabited V]
    (j : Fin n) (rd : Fin (f + 1)) (st : List (Fin n) → V) (i : Fin n) :
    (eigProtocol n f V).send j rd st i = st := by
  unfold eigProtocol; rfl

/-- State-transition unfolding of `eigProtocol`. -/
@[simp]
theorem eigProtocol_trans (n f : ℕ) (V : Type u) [DecidableEq V] [Inhabited V]
    (i : Fin n) (rd : Fin (f + 1)) (st : List (Fin n) → V) (inbox : Fin n → List (Fin n) → V) :
    (eigProtocol n f V).trans i rd st inbox = fun σ =>
      match σ with
      | [] => st []
      | j :: τ => if τ.length = rd.val then inbox j τ else st (j :: τ) := by
  unfold eigProtocol; rfl

/-- Decision unfolding of `eigProtocol`. -/
@[simp]
theorem eigProtocol_decide (n f : ℕ) (V : Type u) [DecidableEq V] [Inhabited V]
    (i : Fin n) (st : List (Fin n) → V) :
    (eigProtocol n f V).decide i st = eigResolve st (f + 1) [] := by
  unfold eigProtocol; rfl

private theorem eig_persist {n f : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    (F : Finset (Fin n)) (input : Fin n → V)
    (byzMsg : Fin (f + 1) → Fin n → Fin n → List (Fin n) → V)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ f + 1) (i : Fin n)
    {σ : List (Fin n)} (hlen : σ.length ≤ t₁) :
    byzantineState (eigProtocol n f V) F input byzMsg t₂ h2 i σ =
      byzantineState (eigProtocol n f V) F input byzMsg t₁ (le_trans h12 h2) i σ := by
  induction t₂ with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h12; rfl
  | succ t ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · have hstep : byzantineState (eigProtocol n f V) F input byzMsg (t + 1) h2 i σ =
          byzantineState (eigProtocol n f V) F input byzMsg t (Nat.le_of_succ_le h2) i σ := by
        cases σ with
        | nil => rfl
        | cons j τ =>
          simp only [byzantineState_succ, eigProtocol, List.length_cons] at hlen ⊢
          have hne : τ.length ≠ t := by omega
          simp [hne]
      exact hstep.trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le h2))

private theorem eig_root_val {n f : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    (F : Finset (Fin n)) (input : Fin n → V)
    (byzMsg : Fin (f + 1) → Fin n → Fin n → List (Fin n) → V) (i : Fin n) :
    byzantineState (eigProtocol n f V) F input byzMsg (f + 1) le_rfl i [] = input i := by
  have := eig_persist F input byzMsg (Nat.zero_le (f + 1)) le_rfl i (σ := []) (by simp)
  simpa [byzantineState_zero, eigProtocol] using this

private theorem eig_honest_relay {n f : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    (F : Finset (Fin n)) (input : Fin n → V)
    (byzMsg : Fin (f + 1) → Fin n → Fin n → List (Fin n) → V)
    {i j : Fin n} (hj : j ∉ F) {τ : List (Fin n)} (hlen : τ.length ≤ f) :
    byzantineState (eigProtocol n f V) F input byzMsg (f + 1) le_rfl i (j :: τ) =
      byzantineState (eigProtocol n f V) F input byzMsg (f + 1) le_rfl j τ := by
  have h1 : τ.length + 1 ≤ f + 1 := Nat.succ_le_succ hlen
  rw [eig_persist F input byzMsg h1 le_rfl i (σ := j :: τ) (by simp),
    eig_persist F input byzMsg (Nat.le_of_succ_le h1) le_rfl j (σ := τ) le_rfl]
  simp [byzantineState_succ, eigProtocol, hj]

private theorem eigChildren_honest_majority {n f : ℕ} (hn : 3 * f + 1 ≤ n)
    {F : Finset (Fin n)} (hF : F.card ≤ f) {σ : List (Fin n)} (hlen : σ.length ≤ f) :
    (eigChildren n σ).card < 2 * ((eigChildren n σ).filter (fun x => x ∉ F)).card := by
  let S := eigChildren n σ
  have hcompl : (Finset.univ \ S).card ≤ σ.length := by
    have hsub : Finset.univ \ S ⊆ σ.toFinset := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, eigChildren,
        Finset.mem_filter, not_not, List.mem_toFinset] at hx ⊢
      exact hx
    exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le σ)
  have hScard : n ≤ S.card + σ.length := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at hsum; omega
  have hFpart : (S.filter (fun x => x ∈ F)).card ≤ f :=
    le_trans (Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)) hF
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x ∈ F)
  change S.card < 2 * (S.filter (fun x => x ∉ F)).card; omega

private theorem eig_common_value_persistence {n f : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    (hn : 3 * f + 1 ≤ n) {F : Finset (Fin n)} (hF : F.card ≤ f)
    (input : Fin n → V) (byzMsg : Fin (f + 1) → Fin n → Fin n → List (Fin n) → V) :
    ∀ (d : ℕ) (σ : List (Fin n)), σ.length + d = f + 1 →
      ∀ (v : V),
        (∀ i, i ∉ F →
          byzantineState (eigProtocol n f V) F input byzMsg (f + 1) le_rfl i σ = v) →
        ∀ i, i ∉ F →
          eigResolve (byzantineState (eigProtocol n f V) F input byzMsg (f + 1) le_rfl i) d σ =
            v := by
  intro d
  induction d with
  | zero => intro σ _ v hv i hi; exact hv i hi
  | succ d ih =>
    intro σ hlen v hv i hi
    rw [eigResolve_succ]
    have hσle : σ.length ≤ f := by omega
    have hchild : ∀ k ∈ eigChildren n σ, k ∉ F →
        eigResolve (byzantineState (eigProtocol n f V) F input byzMsg (f + 1) le_rfl i)
          d (k :: σ) = v := by
      intro k _ hk
      refine ih (k :: σ) (by simp; omega) v (fun m _ => ?_) i hi
      rw [eig_honest_relay F input byzMsg hk hσle]; exact hv k hk
    refine strictMajority_eq_of_lt ?_
    have hsub : (eigChildren n σ).filter (fun x => x ∉ F) ⊆
        (eigChildren n σ).filter (fun x =>
          eigResolve (byzantineState (eigProtocol n f V) F input byzMsg (f + 1) le_rfl i)
            d (x :: σ) = v) := by
      intro x hx
      obtain ⟨hxS, hxF⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, hchild x hxS hxF⟩
    have hle := Finset.card_le_card hsub
    have hmaj := eigChildren_honest_majority hn hF hσle
    omega

private theorem eig_common_frontier {n f : ℕ} {V : Type u} [DecidableEq V] [Inhabited V]
    (hn : 3 * f + 1 ≤ n) {F : Finset (Fin n)} (hF : F.card ≤ f)
    (input : Fin n → V) (byzMsg : Fin (f + 1) → Fin n → Fin n → List (Fin n) → V) :
    ∀ (d : ℕ) (σ : List (Fin n)), σ.Nodup → σ.length + d = f + 1 →
      (∀ p ∈ σ, p ∈ F) →
      ∀ i, i ∉ F → ∀ j, j ∉ F →
        eigResolve (byzantineState (eigProtocol n f V) F input byzMsg (f + 1) le_rfl i) d σ =
          eigResolve (byzantineState (eigProtocol n f V) F input byzMsg (f + 1) le_rfl j) d σ := by
  intro d
  induction d with
  | zero =>
    intro σ hnodup hlen hall
    have hcard : σ.length ≤ F.card := by
      rw [← List.toFinset_card_of_nodup hnodup]
      exact Finset.card_le_card (fun p hp => hall p (List.mem_toFinset.mp hp))
    omega
  | succ d ih =>
    intro σ hnodup hlen hall i hi j hj
    rw [eigResolve_succ, eigResolve_succ]
    refine strictMajority_congr fun k hk => ?_
    have hk_not_mem : k ∉ σ := (Finset.mem_filter.mp hk).2
    by_cases hkF : k ∈ F
    · refine ih (k :: σ) (List.nodup_cons.mpr ⟨hk_not_mem, hnodup⟩) (by simp; omega)
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hkF) (hall p)) i hi j hj
    · have hσle : σ.length ≤ f := by omega
      let vk := byzantineState (eigProtocol n f V) F input byzMsg (f + 1) le_rfl k σ
      have hconst := eig_common_value_persistence hn hF input byzMsg d (k :: σ) (by simp; omega) vk
        (fun m _ => eig_honest_relay F input byzMsg hkF hσle)
      exact (hconst i hi).trans (hconst j hj).symm

/-- Correctness of the `(f + 1)`-round EIG protocol: whenever `3f + 1 <= n`, `eigProtocol n f V`
solves `f`-resilient Byzantine Agreement. -/
theorem eigProtocol_solvesByzantineAgreement {n f : ℕ} (hn : 3 * f + 1 ≤ n)
    (V : Type u) [DecidableEq V] [Inhabited V] :
    SolvesByzantineAgreement (eigProtocol n f V) f := by
  intro F hF input byzMsg
  refine ⟨fun i hi j hj => ?_, fun v hv i hi => ?_⟩
  · rw [byzantineDecision_def, byzantineDecision_def, eigProtocol_decide, eigProtocol_decide]
    exact eig_common_frontier hn hF input byzMsg (f + 1) [] List.nodup_nil (by simp)
      (fun _ hp => absurd hp List.not_mem_nil) i hi j hj
  · rw [byzantineDecision_def, eigProtocol_decide]
    refine eig_common_value_persistence hn hF input byzMsg (f + 1) [] (by simp) v ?_ i hi
    intro m hm; rw [eig_root_val]; exact hv m hm

/-- Exact Byzantine Agreement threshold theorem: for `2 <= n`, `1 <= f`, and any inhabited
nontrivial value domain `V`, deterministic synchronous `f`-resilient Byzantine Agreement is
solvable if and only if `3f + 1 <= n`. -/
theorem byzantineAgreement_solvable_iff (n f : ℕ) (hn : 2 ≤ n) (hf : 1 ≤ f)
    (V : Type u) [Inhabited V] [Nontrivial V] :
    (∃ (r : ℕ) (State : Type u) (Msg : Type u)
      (P : SynchronousProtocol n r V State Msg), SolvesByzantineAgreement P f) ↔
    3 * f + 1 ≤ n := by
  classical
  constructor
  · rintro ⟨r, State, Msg, P, hP⟩
    by_contra hlt
    exact byzantineThreeGenerals_nLe3f_impossibility hf hn (by omega) P hP
  · intro hge
    exact ⟨f + 1, List (Fin n) → V, List (Fin n) → V, eigProtocol n f V,
      eigProtocol_solvesByzantineAgreement hge V⟩

end Computability.MyhillKernelLamport
