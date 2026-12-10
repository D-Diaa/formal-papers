/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Interactive
public import CslibFrontier.Crypto.Protocols.PIR.SingleServer
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Single-Server Computational Private Information Retrieval (cPIR)

Foundations for one-round single-server computational Private Information Retrieval (cPIR),
following Kushilevitz and Ostrovsky (FOCS 1997), together with formal communication-complexity
separations against the single-server information-theoretic PIR lower bound of Chor, Kushilevitz,
Goldreich, and Sudan (JACM 1998), proved under standard Lean axioms.

## Main definitions

* `SingleServerCPIR`: one-round single-server cPIR protocol parameterized by a security
  parameter `n : ℕ`, with query, answer, and reconstruction algorithms.
* `SingleServerCPIR.run`, `SingleServerCPIR.serverQuery`: execution and server-view distributions.
* `SingleServerCPIR.IsCorrect`, `SingleServerCPIR.IsStatCorrect`: perfect and `δ`-statistical
  correctness.
* `SingleServerCPIR.IsCompPrivate`: computational indistinguishability of query distributions for
  every pair of database indices.
* `ChosenIndexAdversary`, `SingleServerCPIR.IsChosenIndexPrivate`: adaptive chosen-index
  computational privacy against uniform strict PPT adversaries.
* `SingleServerCPIR.HasCommBound`: worst-case wire-length bound on query plus answer.
* `SingleServerCPIR.comap`, `SingleServerCPIR.padDatabase`: reindexing / padding combinator
  embedding databases `ι → β` into a protocol for `ι' → β'`.
* `pkCiphertextQuery`, `queryDistinguisherToWordAdversary`: generic public-key encrypted query
  distribution and its reduction to word-level IND-CPA.
* `oneHotBits`, `multiOneHotBits`, `natToBits`, `bitsToNat`: indicator-vector and fixed-width
  binary representation helpers shared by concrete constructions.
* `matrixComm`, `recursiveComm`: abstract 2D matrix and `d`-dimensional recursive cPIR
  communication costs.

## Main results

* `wordINDCPA_pkCiphertextQuery_indistinguishable`,
  `wordINDCPA_pkCiphertextQuery_const_indistinguishable`: `WordINDCPA` implies computational
  indistinguishability of public-key ciphertext queries for equal-length messages.
* `wordINDCPA_chosenIndexPrivate`, `wordINDCPA_chosenIndexPrivate_of_finite`: `WordINDCPA` implies
  adaptive chosen-index computational privacy for any scheme whose server query is a public-key
  ciphertext of a polytime (or fixed finite-domain) equal-length index encoding.
* `SingleServerCPIR.isCorrect_iff_forall_mem_support`: support characterization of correctness.
* `SingleServerCPIR.IsCorrect.comap`, `SingleServerCPIR.IsStatCorrect.comap`,
  `SingleServerCPIR.IsCompPrivate.comap`, `SingleServerCPIR.IsChosenIndexPrivate.comap`,
  `SingleServerCPIR.HasCommBound.comap`: `comap` preserves correctness, privacy, and
  communication bounds.
* `bitsToNat_natToBits`: exact round-trip recovery of integers `< 2 ^ L` from `L` bits.
* `matrixComm_sqrt_lt_of_gt`, `recursiveComm_lt_cube`, `exists_recursiveComm_lt_of_eps`:
  strictly sublinear `O(L √n)` and `O(d L n ^ (1 / d))` communication bounds.
* `cpir_beats_itpir_matrix`, `cpir_beats_itpir_recursive`: formal communication separation
  showing that both 2D matrix and `d`-dimensional recursive cPIR bounds strictly beat every
  perfectly correct, perfectly private one-round single-server information-theoretic PIR scheme
  (`Cslib.Crypto.Protocols.PIR.Scheme.card_le_communication`).
* `cpir_beats_interactive_itpir_matrix`, `cpir_beats_interactive_itpir_recursive`: the same
  separations against multi-round single-server IT-PIR
  (`Cslib.Crypto.Protocols.PIR.InteractiveScheme.card_le_depth`).

## Scope and modeling boundaries

* **Efficiency vs. security**: Mirroring upstream `Cslib.Crypto.Protocols.PIR.Scheme`,
  `SingleServerCPIR` does not bundle client/server polynomial-time (`IsPPT` /
  `ComputableInPolyTime`) efficiency certificates for `query`, `answer`, or `reconstruct`.
  Computational privacy (`IsCompPrivate`, `IsChosenIndexPrivate`) is stated and proved against
  uniform strict-PPT adversaries. Honest-party efficiency is certified for growing families in
  `ComputationalPIR.Family` (`SingleServerCPIRFamily.IsEfficient`).
* **Fixed database shape vs. security parameter**: The database index and entry types `(ι, β)` in
  `SingleServerCPIR ι β` are fixed outside the security parameter `n : ℕ`, so for finite `ι`
  chosen-index privacy reduces to finite case dispatch (`wordINDCPA_chosenIndexPrivate_of_finite`).
  Growing databases `ι n`, genuinely asymptotic privacy, and sublinearity as `n → ∞` are treated
  by `SingleServerCPIRFamily` in `ComputationalPIR.Family`.
* **Abstract vs. concrete framed separations**: `cpir_beats_itpir_matrix` and
  `cpir_beats_itpir_recursive` compare the unframed abstract formulas `matrixComm` and
  `recursiveComm` against `Protocols.PIR.communication`; concrete separations for full framed wire
  bounds (including ephemeral public-key overhead) are proved in `GoldwasserMicali` and `Paillier`.

## References

* E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*, Proceedings of the 38th Annual Symposium on
  Foundations of Computer Science (FOCS 1997), pp. 364–373, doi:10.1109/SFCS.1997.646125,
  Zbl 8202945.
* B. Chor, E. Kushilevitz, O. Goldreich, and M. Sudan, *Private information retrieval*,
  Journal of the ACM 45(6) (1998), 965–982, doi:10.1145/293347.293350, Zbl 1065.68524.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Single-Server Computational PIR Interface -/

/-- A one-round single-server computational Private Information Retrieval (cPIR) protocol for
databases indexed by `ι` with entries in `β` (defaulting to `Bool`), parameterized by a security
parameter `n : ℕ`. -/
structure SingleServerCPIR (ι : Type) (β : Type := Bool) where
  /-- Randomized client query generation on security parameter `n` and target index `i`,
  returning `(state, serverQuery)` as bit strings. -/
  query : ℕ → ι → ProbComp (List Bool × List Bool)
  /-- Deterministic server answer algorithm on security parameter `n`, database `x`, and
  client query `q`. -/
  answer : ℕ → (ι → β) → List Bool → List Bool
  /-- Deterministic client reconstruction algorithm on security parameter `n`, target index `i`,
  saved client state `state`, and server answer `ans`. -/
  reconstruct : ℕ → ι → List Bool → List Bool → β

namespace SingleServerCPIR

variable {ι β : Type}

/-- One-round execution of a single-server cPIR protocol on security parameter `n`, database `x`,
and target index `i`. -/
@[expose] def run (P : SingleServerCPIR ι β) (n : ℕ) (x : ι → β) (i : ι) : ProbComp β := do
  let rq ← P.query n i
  return P.reconstruct n i rq.1 (P.answer n x rq.2)

/-- Marginal distribution of the query bit string sent to the server on security parameter `n`
and target index `i`. -/
@[expose] def serverQuery (P : SingleServerCPIR ι β) (n : ℕ) (i : ι) : ProbComp (List Bool) :=
  Prod.snd <$> P.query n i

/-- Perfect correctness: for every security parameter `n`, database `x`, and index `i`,
execution always outputs `x i`. -/
@[expose] def IsCorrect (P : SingleServerCPIR ι β) : Prop :=
  ∀ n x i, ProbComp.eval (P.run n x i) = PMF.pure (x i)

/-- Statistical correctness with error bound `δ : ℕ → ℝ≥0`: for every `n`, `x`, and `i`, the
output distribution is within statistical distance `δ n` of `PMF.pure (x i)`. -/
@[expose] def IsStatCorrect (P : SingleServerCPIR ι β) (δ : ℕ → ℝ≥0) : Prop :=
  ∀ n x i, CloseTo (ProbComp.eval (P.run n x i)) (PMF.pure (x i)) (δ n)

/-- Query-level computational privacy: for any two target indices `i₀, i₁ : ι`, the ensembles of
server queries generated for `i₀` and `i₁` are computationally indistinguishable against all
uniform strict PPT distinguishers. -/
@[expose] def IsCompPrivate (P : SingleServerCPIR ι β) : Prop :=
  ∀ i₀ i₁ : ι,
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval (P.serverQuery n i₀))
      (fun n => ProbComp.eval (P.serverQuery n i₁))

/-- Worst-case communication bound `B : ℕ → ℕ`: every supported `(state, q)` pair produces total
wire length `q.length + (P.answer n x q).length ≤ B n`. -/
@[expose] def HasCommBound (P : SingleServerCPIR ι β) (B : ℕ → ℕ) : Prop :=
  ∀ n x i r q, (r, q) ∈ (ProbComp.eval (P.query n i)).support →
    q.length + (P.answer n x q).length ≤ B n

/-- Perfect correctness implies `0`-statistical correctness. -/
theorem IsCorrect.isStatCorrect_zero {P : SingleServerCPIR ι β} (h : P.IsCorrect) :
    P.IsStatCorrect 0 := by
  intro n x i
  rw [h n x i]
  exact CloseTo.refl _

/-- Enlarging the error bound preserves statistical correctness. -/
theorem IsStatCorrect.mono {P : SingleServerCPIR ι β} {δ δ' : ℕ → ℝ≥0}
    (h : P.IsStatCorrect δ) (hle : ∀ n, δ n ≤ δ' n) : P.IsStatCorrect δ' :=
  fun n x i => (h n x i).mono (ENNReal.coe_le_coe.mpr (hle n))

/-- Enlarging the communication bound preserves `HasCommBound`. -/
theorem HasCommBound.mono {P : SingleServerCPIR ι β} {B B' : ℕ → ℕ}
    (h : P.HasCommBound B) (hle : ∀ n, B n ≤ B' n) : P.HasCommBound B' :=
  fun n x i r q hsupp => (h n x i r q hsupp).trans (hle n)

/-- Perfect correctness holds exactly when every possible output of every execution is the
requested entry. -/
theorem isCorrect_iff_forall_mem_support {P : SingleServerCPIR ι β} :
    P.IsCorrect ↔ ∀ n x i, ∀ b ∈ (ProbComp.eval (P.run n x i)).support, b = x i := by
  refine forall₃_congr fun n x i => ?_
  conv_lhs => rw [← PMF.map_id (ProbComp.eval (P.run n x i))]
  exact Cslib.Probability.PMF.map_eq_pure_iff

/-! #### Reindexing and Padding -/

/-- Reindexing / padding combinator: run a protocol `P` for databases `ι' → β'` on databases
`ι → β` by sending the query for the embedded index `e i`, answering on the extended database
`embed x`, and projecting the reconstructed entry back along `proj`. Padding a small database into
a larger shape (e.g. `N` bits into a `⌈√N⌉ × ⌈√N⌉` matrix) is the special case
`embed := padDatabase dec pad`. -/
@[expose] def comap {ι' β' : Type} (P : SingleServerCPIR ι' β') (e : ι → ι')
    (embed : (ι → β) → ι' → β') (proj : β' → β) : SingleServerCPIR ι β where
  query n i := P.query n (e i)
  answer n x q := P.answer n (embed x) q
  reconstruct n i st ans := proj (P.reconstruct n (e i) st ans)

section Comap

variable {ι' β' : Type} {P : SingleServerCPIR ι' β'} {e : ι → ι'}
  {embed : (ι → β) → ι' → β'} {proj : β' → β}

/-- The server query of `P.comap e embed proj` for `i` is the server query of `P` for `e i`. -/
theorem serverQuery_comap (n : ℕ) (i : ι) :
    (P.comap e embed proj).serverQuery n i = P.serverQuery n (e i) :=
  rfl

/-- Executing `P.comap e embed proj` is executing `P` on `embed x` and `e i`, then projecting. -/
theorem eval_run_comap (n : ℕ) (x : ι → β) (i : ι) :
    ProbComp.eval ((P.comap e embed proj).run n x i) =
      (ProbComp.eval (P.run n (embed x) (e i))).map proj := by
  simp only [run, comap, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]

/-- `comap` preserves perfect correctness whenever projecting the embedded database at the
embedded index recovers the original entry. -/
theorem IsCorrect.comap (h : P.IsCorrect) (hproj : ∀ x i, proj (embed x (e i)) = x i) :
    (P.comap e embed proj).IsCorrect := by
  intro n x i
  rw [eval_run_comap, h n (embed x) (e i), PMF.pure_map, hproj]

/-- `comap` preserves statistical correctness whenever projecting the embedded database at the
embedded index recovers the original entry. -/
theorem IsStatCorrect.comap {δ : ℕ → ℝ≥0} (h : P.IsStatCorrect δ)
    (hproj : ∀ x i, proj (embed x (e i)) = x i) :
    (P.comap e embed proj).IsStatCorrect δ := by
  intro n x i
  have hmap := (h n (embed x) (e i)).map proj
  rwa [PMF.pure_map, hproj, ← eval_run_comap] at hmap

/-- `comap` preserves query-level computational privacy for every index map `e`. -/
theorem IsCompPrivate.comap (h : P.IsCompPrivate) : (P.comap e embed proj).IsCompPrivate :=
  fun i₀ i₁ => h (e i₀) (e i₁)

/-- `comap` preserves every worst-case communication bound. -/
theorem HasCommBound.comap {B : ℕ → ℕ} (h : P.HasCommBound B) :
    (P.comap e embed proj).HasCommBound B :=
  fun n x i r q hsupp => h n (embed x) (e i) r q hsupp

end Comap

/-- Pad a database `x : ι → β` to `ι' → β` along a partial decoding `dec : ι' → Option ι`:
positions decoding to `some i` read `x i`, and all other positions hold `pad`. -/
@[expose] def padDatabase {ι' : Type} (dec : ι' → Option ι) (pad : β) (x : ι → β) : ι' → β :=
  fun j => (dec j).elim pad x

/-- `padDatabase` reads the original entry at every position decoding to `some i`. -/
theorem padDatabase_apply_of_dec {ι' : Type} {dec : ι' → Option ι} {pad : β} {x : ι → β}
    {j : ι'} {i : ι} (h : dec j = some i) : padDatabase dec pad x j = x i := by
  simp [padDatabase, h]

/-- Padding preserves perfect correctness along any embedding `e` decoded by `dec`. -/
theorem IsCorrect.comap_padDatabase {ι' : Type} {P : SingleServerCPIR ι' β} (h : P.IsCorrect)
    {e : ι → ι'} {dec : ι' → Option ι} (hdec : ∀ i, dec (e i) = some i) (pad : β) :
    (P.comap e (padDatabase dec pad) id).IsCorrect :=
  h.comap fun _ i => padDatabase_apply_of_dec (hdec i)

end SingleServerCPIR

/-! ### 2. Master Privacy Reduction (`WordINDCPA` → Query Privacy) -/

/-- Standard public-key ciphertext query distribution: sample `(pk, sk) ← keyGen n`, encrypt
`msg n` under `pk`, and emit the framed pair `(pk, ct)`. -/
@[expose] def pkCiphertextQuery
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (msg : ℕ → List Bool) (n : ℕ) : ProbComp (List Bool) := do
  let keys ← keyGen n
  let ct ← encryptWord n keys.1 (msg n)
  return encPair encBits encBits (keys.1, ct)

/-- Lift a query distinguisher `D` into a `WordAdversary` that submits challenge words
`(m₀ n, m₁ n)`, stores `pk` in its state, and runs `D n (encPair encBits encBits (pk, ct))`. -/
@[expose] def queryDistinguisherToWordAdversary
    (m₀ m₁ : ℕ → List Bool) (D : Distinguisher) : Encryption.WordAdversary where
  choose n pk := pure ((m₀ n, m₁ n), pk)
  guess n pk ct := D n (encPair encBits encBits (pk, ct))

private theorem isPPT_queryDistinguisherToWordAdversary
    {m₀ m₁ : ℕ → List Bool} {D : Distinguisher}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hD : IsPPT encBool D) :
    (queryDistinguisherToWordAdversary m₀ m₁ D).IsPPT where
  choose := by
    change IsPPT (Encryption.encChoiceOut encBits)
      (fun n pk => pure ((m₀ n, m₁ n), pk))
    ppt
  guess := by
    change IsPPTOn Encryption.encGuessInput encBool
      (fun p => D p.1 (encPair encBits encBits (p.2.1, p.2.2)))
    ppt

private theorem eval_gameOn_queryDistinguisherToWordAdversary
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (m₀ m₁ : ℕ → List Bool) (D : Distinguisher) (bit : Bool) (n : ℕ)
    (hlen : (m₀ n).length = (m₁ n).length) :
    ProbComp.eval
        (Encryption.gameOn (fun _ _ a b => a.length == b.length) keyGen encryptWord
          (queryDistinguisherToWordAdversary m₀ m₁ D) bit n) =
      distinguishingGame
        (ProbComp.eval (pkCiphertextQuery keyGen encryptWord (if bit then m₁ else m₀) n))
        (D n) := by
  rw [Encryption.eval_gameOn]
  simp only [queryDistinguisherToWordAdversary, Encryption.ChoiceOut.msg₀_mk,
    Encryption.ChoiceOut.msg₁_mk, Encryption.ChoiceOut.state_mk, hlen, beq_self_eq_true,
    ↓reduceIte, distinguishingGame_eq_bind, pkCiphertextQuery, pmf_norm]
  cases bit <;> simp

/-- **Master privacy bridge**: if `(keyGen, encryptWord)` is `WordINDCPA`-secure, then for any
two polynomial-time message families `m₀, m₁` of equal length at every security parameter `n`,
the public-key ciphertext query ensembles `(pk, Enc(pk, m₀ n))` and `(pk, Enc(pk, m₁ n))` are
computationally indistinguishable. -/
theorem wordINDCPA_pkCiphertextQuery_indistinguishable
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hIND : Encryption.WordINDCPA keyGen encryptWord)
    {m₀ m₁ : ℕ → List Bool}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hlen : ∀ n, (m₀ n).length = (m₁ n).length) :
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval (pkCiphertextQuery keyGen encryptWord m₀ n))
      (fun n => ProbComp.eval (pkCiphertextQuery keyGen encryptWord m₁ n)) := by
  intro D hD
  have hadv := hIND (queryDistinguisherToWordAdversary m₀ m₁ D)
    (isPPT_queryDistinguisherToWordAdversary hm₀ hm₁ hD)
  refine Eq.mp ?_ hadv
  congr 1
  funext n
  dsimp only
  rw [eval_gameOn_queryDistinguisherToWordAdversary keyGen encryptWord m₀ m₁ D false n (hlen n),
    eval_gameOn_queryDistinguisherToWordAdversary keyGen encryptWord m₀ m₁ D true n (hlen n)]
  rfl

/-- Specialization of `wordINDCPA_pkCiphertextQuery_indistinguishable` to constant bit-words
`m₀, m₁ : List Bool` of equal length. -/
theorem wordINDCPA_pkCiphertextQuery_const_indistinguishable
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hIND : Encryption.WordINDCPA keyGen encryptWord)
    {m₀ m₁ : List Bool} (hlen : m₀.length = m₁.length) :
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval (pkCiphertextQuery keyGen encryptWord (fun _ => m₀) n))
      (fun n => ProbComp.eval (pkCiphertextQuery keyGen encryptWord (fun _ => m₁) n)) :=
  wordINDCPA_pkCiphertextQuery_indistinguishable hIND (by polytime) (by polytime) (fun _ => hlen)

/-! #### Adaptive Chosen-Index Privacy -/

/-- An adaptive chosen-index adversary for a single-server cPIR protocol over index type `ι`:
first chooses a challenge index pair `(i₀, i₁)` and state `st`, then receives a server query `q`
and outputs a distinguishing bit. -/
structure ChosenIndexAdversary (ι : Type) where
  /-- Choose two challenge indices `(i₀, i₁)` and save a state word `st`. -/
  choose : ℕ → ProbComp ((ι × ι) × List Bool)
  /-- Receive the saved state and server query, then output a distinguishing bit. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

/-- Uniform strict PPT admissibility for a `ChosenIndexAdversary` over index encoding `encIdx`. -/
@[expose] def ChosenIndexAdversary.IsPPT {ι : Type} (encIdx : ι ↪ List Bool)
    (A : ChosenIndexAdversary ι) : Prop :=
  IsPPTOn encUnary (Encryption.encChoiceOut encIdx) A.choose ∧
    IsPPTOn Encryption.encGuessInput encBool (fun ⟨n, st, q⟩ => A.guess n st q)

/-- The adaptive chosen-index privacy experiment for a single-server cPIR protocol `P`. -/
@[expose] def SingleServerCPIR.chosenIndexGame {ι β : Type} (P : SingleServerCPIR ι β)
    (A : ChosenIndexAdversary ι) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let choice ← A.choose n
  let q ← P.serverQuery n (if bit then choice.1.2 else choice.1.1)
  A.guess n choice.2 q

/-- Adaptive chosen-index computational privacy: every uniform strict PPT `ChosenIndexAdversary`
has negligible advantage in distinguishing queries for its chosen indices `i₀` and `i₁`. -/
@[expose] def SingleServerCPIR.IsChosenIndexPrivate {ι β : Type} (P : SingleServerCPIR ι β)
    (encIdx : ι ↪ List Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (P.chosenIndexGame A false n))
    (fun A n => ProbComp.eval (P.chosenIndexGame A true n))
    (ChosenIndexAdversary.IsPPT encIdx)

private def chosenIndexToWordAdversary {ι : Type} (encodeIdx : ℕ → ι → List Bool)
    (A : ChosenIndexAdversary ι) : Encryption.WordAdversary where
  choose n pk := do
    let c ← A.choose n
    return ((encodeIdx n c.1.1, encodeIdx n c.1.2), encPair encBits encBits (pk, c.2))
  guess n st ct := A.guess n (dropFrame st) (encPair encBits encBits (unframe st, ct))

private theorem isPPT_chosenIndexToWordAdversary {ι : Type} {encIdx : ι ↪ List Bool}
    {encodeIdx : ℕ → ι → List Bool} {A : ChosenIndexAdversary ι}
    (henc : ComputableInPolyTime (fun p : ℕ × ι => encodeIdx p.1 p.2)
      (encPair encUnary encIdx) encBits)
    (hA : A.IsPPT encIdx) :
    (chosenIndexToWordAdversary encodeIdx A).IsPPT := by
  rcases hA with ⟨hchoose, hguess⟩
  refine ⟨?_, ?_⟩
  · change IsPPT (Encryption.encChoiceOut encBits) fun n pk => do
      let c ← A.choose n
      return ((encodeIdx n c.1.1, encodeIdx n c.1.2), encPair encBits encBits (pk, c.2))
    ppt
  · change IsPPTOn Encryption.encGuessInput encBool fun p =>
      A.guess p.1 (dropFrame p.2.1) (encPair encBits encBits (unframe p.2.1, p.2.2))
    ppt

/-- `WordINDCPA` implies adaptive chosen-index computational privacy whenever the server query
law equals `pkCiphertextQuery` on a polynomial-time equal-length index encoding `encodeIdx`. -/
theorem wordINDCPA_chosenIndexPrivate {ι β : Type} {encIdx : ι ↪ List Bool}
    {P : SingleServerCPIR ι β}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeIdx : ℕ → ι → List Bool}
    (hIND : Encryption.WordINDCPA keyGen encryptWord)
    (henc : ComputableInPolyTime (fun p : ℕ × ι => encodeIdx p.1 p.2)
      (encPair encUnary encIdx) encBits)
    (hlen : ∀ n i₀ i₁, (encodeIdx n i₀).length = (encodeIdx n i₁).length)
    (hquery : ∀ n i,
      ProbComp.eval (P.serverQuery n i) =
        ProbComp.eval (pkCiphertextQuery keyGen encryptWord (fun k => encodeIdx k i) n)) :
    P.IsChosenIndexPrivate encIdx := by
  intro A hA
  have hadv := hIND (chosenIndexToWordAdversary encodeIdx A)
    (isPPT_chosenIndexToWordAdversary henc hA)
  suffices hEq : ∀ bit n,
      ProbComp.eval
          (Encryption.gameOn (fun _ _ a b => a.length == b.length) keyGen encryptWord
            (chosenIndexToWordAdversary encodeIdx A) bit n) =
        ProbComp.eval (P.chosenIndexGame A bit n) by
    refine Eq.mp ?_ hadv
    congr 1
    funext n
    dsimp only
    rw [hEq false n, hEq true n]
  intro bit n
  rw [Encryption.eval_gameOn]
  simp only [chosenIndexToWordAdversary, SingleServerCPIR.chosenIndexGame, pmf_norm]
  rw [PMF.bind_comm]
  congr 1
  funext c
  rw [hquery n (if bit then c.1.2 else c.1.1)]
  simp only [pkCiphertextQuery, Encryption.ChoiceOut.msg₀_mk, Encryption.ChoiceOut.msg₁_mk,
    Encryption.ChoiceOut.state_mk, hlen n c.1.1 c.1.2, beq_self_eq_true, ↓reduceIte,
    unframe_encPair_encBits, dropFrame_encPair_encBits, pmf_norm]
  cases bit <;> rfl

/-- Specialization of `wordINDCPA_chosenIndexPrivate` to any fixed finite index type `ι` and any
index encoding `encIdx : ι ↪ List Bool`: since `ι` is finite, any fixed-length index encoding
`encodeIdx : ι → List Bool` is computable in polynomial time via finite dispatch, so `WordINDCPA`
immediately implies adaptive chosen-index privacy. -/
theorem wordINDCPA_chosenIndexPrivate_of_finite {ι β : Type} [Finite ι]
    (encIdx : ι ↪ List Bool) {P : SingleServerCPIR ι β}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeIdx : ι → List Bool}
    (hIND : Encryption.WordINDCPA keyGen encryptWord)
    (hlen : ∀ i₀ i₁, (encodeIdx i₀).length = (encodeIdx i₁).length)
    (hquery : ∀ n i,
      ProbComp.eval (P.serverQuery n i) =
        ProbComp.eval (pkCiphertextQuery keyGen encryptWord (fun _ => encodeIdx i) n)) :
    P.IsChosenIndexPrivate encIdx :=
  wordINDCPA_chosenIndexPrivate hIND
    (ComputableInPolyTime.finite_cases (tag := Prod.snd) (tagEncoding := encIdx)
      (branch := fun i _ => encodeIdx i) (by polytime) fun _ => by polytime)
    (fun _ => hlen) hquery

/-- `comap` preserves adaptive chosen-index privacy along every polynomial-time index map `e`. -/
theorem SingleServerCPIR.IsChosenIndexPrivate.comap {ι β ι' β' : Type}
    {encIdx : ι ↪ List Bool} {encIdx' : ι' ↪ List Bool} {P : SingleServerCPIR ι' β'}
    (h : P.IsChosenIndexPrivate encIdx') {e : ι → ι'} (he : ComputableInPolyTime e encIdx encIdx')
    (embed : (ι → β) → ι' → β') (proj : β' → β) :
    (P.comap e embed proj).IsChosenIndexPrivate encIdx := by
  intro A hA
  let A' : ChosenIndexAdversary ι' :=
    { choose := fun n => (fun c => ((e c.1.1, e c.1.2), c.2)) <$> A.choose n
      guess := A.guess }
  have hA' : A'.IsPPT encIdx' := by
    rcases hA with ⟨hchoose, hguess⟩
    refine ⟨?_, hguess⟩
    change IsPPTOn encUnary (Encryption.encChoiceOut encIdx')
      (fun n => (fun c : (ι × ι) × List Bool => ((e c.1.1, e c.1.2), c.2)) <$> A.choose n)
    ppt
  refine Eq.mp ?_ (h A' hA')
  congr 1
  funext n
  simp [A', SingleServerCPIR.chosenIndexGame, SingleServerCPIR.serverQuery_comap, pmf_norm]

/-- Adaptive chosen-index computational privacy implies static pairwise query privacy
`IsCompPrivate`. -/
theorem SingleServerCPIR.IsChosenIndexPrivate.isCompPrivate {ι β : Type}
    {encIdx : ι ↪ List Bool} {P : SingleServerCPIR ι β}
    (h : P.IsChosenIndexPrivate encIdx) : P.IsCompPrivate := by
  intro i₀ i₁ D hD
  let A : ChosenIndexAdversary ι :=
    { choose := fun _ => pure ((i₀, i₁), [])
      guess := fun n _ q => D n q }
  have hA : A.IsPPT encIdx := by
    refine ⟨?_, ?_⟩
    · change IsPPTOn encUnary (Encryption.encChoiceOut encIdx) (fun _ => pure ((i₀, i₁), []))
      ppt
    · change IsPPTOn Encryption.encGuessInput encBool (fun p => D p.1 p.2.2)
      ppt
  have hadv := h A hA
  refine Eq.mp ?_ hadv
  congr 1
  funext n
  simp [A, SingleServerCPIR.chosenIndexGame, distinguishingGame_eq_bind, pmf_norm]

/-! ### 3. Indicator-Vector and Fixed-Width Bit Helpers -/

/-- One-hot Boolean indicator list of length `len` with `true` at position `idx` and `false`
elsewhere. -/
@[expose] def oneHotBits (len : ℕ) (idx : Fin len) : List Bool :=
  (List.finRange len).map (fun j => decide (j = idx))

/-- Length of `oneHotBits len idx` is `len`. -/
@[simp] theorem length_oneHotBits (len : ℕ) (idx : Fin len) :
    (oneHotBits len idx).length = len := by
  simp [oneHotBits]

/-- Entry `j` of `oneHotBits len idx` is `decide (j = idx.val)`. -/
@[simp] theorem getElem_oneHotBits {len : ℕ} (idx : Fin len) (j : ℕ)
    (hj : j < (oneHotBits len idx).length) :
    (oneHotBits len idx)[j] = decide (j = idx.val) := by
  simp [oneHotBits, Fin.ext_iff]

/-- Entry `idx.val` of `oneHotBits len idx` is `true`. -/
theorem getElem_oneHotBits_self {len : ℕ} (idx : Fin len) :
    (oneHotBits len idx)[idx.val]'(by simp) = true := by
  simp

/-- Entry `j ≠ idx.val` of `oneHotBits len idx` is `false`. -/
theorem getElem_oneHotBits_ne {len : ℕ} {idx : Fin len} {j : ℕ}
    (hj : j < len) (hne : j ≠ idx.val) :
    (oneHotBits len idx)[j]'(by simp [hj]) = false := by
  simp [hne]

/-- Concatenated `d`-fold one-hot Boolean indicator vector of length `d * s` for a
`d`-dimensional hypercube index `idx : Fin d → Fin s`. -/
@[expose] def multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) : List Bool :=
  (List.finRange d).flatMap (fun k => oneHotBits s (idx k))

/-- Length of `multiOneHotBits idx` is `d * s`. -/
@[simp] theorem length_multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) :
    (multiOneHotBits idx).length = d * s := by
  simp [multiOneHotBits, List.length_flatMap]

/-- `multiOneHotBits` on `Fin 0 → Fin s` is empty. -/
@[simp] theorem multiOneHotBits_zero {s : ℕ} (idx : Fin 0 → Fin s) :
    multiOneHotBits idx = [] :=
  rfl

/-- Inductive splitting of `multiOneHotBits` along the first coordinate of `Fin (d + 1)`. -/
theorem multiOneHotBits_succ {d s : ℕ} (idx : Fin (d + 1) → Fin s) :
    multiOneHotBits idx = oneHotBits s (idx 0) ++ multiOneHotBits (Fin.tail idx) := by
  simp [multiOneHotBits, List.finRange_succ, List.flatMap_map, Fin.tail]

/-- Taking the first `s` bits of `multiOneHotBits idx` recovers the first coordinate's one-hot
vector. -/
theorem take_multiOneHotBits_succ {d s : ℕ} (idx : Fin (d + 1) → Fin s) :
    (multiOneHotBits idx).take s = oneHotBits s (idx 0) := by
  rw [multiOneHotBits_succ, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]

/-- Dropping the first `s` bits of `multiOneHotBits idx` recovers the remaining coordinates. -/
theorem drop_multiOneHotBits_succ {d s : ℕ} (idx : Fin (d + 1) → Fin s) :
    (multiOneHotBits idx).drop s = multiOneHotBits (Fin.tail idx) := by
  rw [multiOneHotBits_succ, List.drop_append_of_le_length (by simp),
    List.drop_of_length_le (by simp), List.nil_append]

/-- Indexing into `multiOneHotBits idx` at block `k : Fin d` and offset `j : Fin s`. -/
theorem getElem_multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) (k : Fin d) (j : Fin s)
    (h : k.val * s + j.val < (multiOneHotBits idx).length) :
    (multiOneHotBits idx)[k.val * s + j.val] = decide (j = idx k) := by
  induction d with
  | zero => exact Fin.elim0 k
  | succ d ih =>
    revert h
    refine Fin.cases ?_ ?_ k
    · intro _
      simp only [Fin.val_zero, zero_mul, zero_add]
      have hlen : j.val < (oneHotBits s (idx 0)).length := by simp
      simp only [multiOneHotBits_succ, List.getElem_append_left hlen, getElem_oneHotBits,
        Fin.ext_iff]
    · intro k' h
      have hlen0 : (oneHotBits s (idx 0)).length = s := length_oneHotBits s (idx 0)
      have hge : (oneHotBits s (idx 0)).length ≤ (k'.succ.val) * s + j.val := by
        rw [hlen0, Fin.val_succ, Nat.succ_mul]
        omega
      have hsub : k'.succ.val * s + j.val - (oneHotBits s (idx 0)).length =
          k'.val * s + j.val := by
        rw [hlen0, Fin.val_succ, Nat.succ_mul]
        omega
      have hlt' : k'.val * s + j.val < (multiOneHotBits (Fin.tail idx)).length := by
        rw [length_multiOneHotBits]
        have hk' := k'.isLt
        have hj := j.isLt
        nlinarith
      calc
        (multiOneHotBits idx)[k'.succ.val * s + j.val]
            = (oneHotBits s (idx 0) ++ multiOneHotBits (Fin.tail idx))[
                k'.succ.val * s + j.val]'(by rwa [← multiOneHotBits_succ]) := by
              simp only [multiOneHotBits_succ]
        _ = (multiOneHotBits (Fin.tail idx))[
              k'.succ.val * s + j.val - (oneHotBits s (idx 0)).length]'(by
                rw [hsub]; exact hlt') := List.getElem_append_right hge
        _ = (multiOneHotBits (Fin.tail idx))[k'.val * s + j.val]'hlt' := by
              simp only [hsub]
        _ = decide (j = Fin.tail idx k') := ih (Fin.tail idx) k' hlt'
        _ = decide (j = idx k'.succ) := rfl

/-- Fixed-width `L`-bit little-endian binary expansion of a natural number `c`. -/
@[expose] def natToBits (L c : ℕ) : Fin L → Bool :=
  fun i => c.testBit i.val

/-- Reconstruct a natural number from its `L`-bit little-endian binary vector `v`. -/
@[expose] def bitsToNat (L : ℕ) (v : Fin L → Bool) : ℕ :=
  ∑ i : Fin L, if v i then 2 ^ i.val else 0

/-- Every `L`-bit vector reconstructs to a natural number strictly less than `2 ^ L`. -/
theorem bitsToNat_lt_two_pow (L : ℕ) (v : Fin L → Bool) : bitsToNat L v < 2 ^ L := by
  induction L with
  | zero => simp [bitsToNat]
  | succ L ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have htail :
        (∑ x : Fin L, if v x.succ then 2 ^ x.succ.val else 0) =
          2 * bitsToNat L (fun x => v x.succ) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases v x.succ <;> simp [pow_succ, mul_comm]
    rw [htail]
    have hlt := ih (fun x => v x.succ)
    cases v 0 <;> simp [pow_succ] <;> omega

/-- Little-endian binary round trip: for every `c < 2 ^ L`, `bitsToNat L (natToBits L c) = c`. -/
theorem bitsToNat_natToBits {L c : ℕ} (hc : c < 2 ^ L) :
    bitsToNat L (natToBits L c) = c := by
  induction L generalizing c with
  | zero =>
    simp only [pow_zero] at hc
    have hc0 : c = 0 := by omega
    subst hc0
    simp [bitsToNat]
  | succ L ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have hhead : (if natToBits (L + 1) c 0 then 2 ^ (0 : Fin (L + 1)).val else 0) = c % 2 := by
      simp only [natToBits, Fin.val_zero, pow_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
    have htail :
        (∑ x : Fin L, if natToBits (L + 1) c x.succ then 2 ^ x.succ.val else 0) =
          2 * bitsToNat L (natToBits L (c / 2)) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ]
      split_ifs <;> simp_all [pow_succ, mul_comm]
    rw [hhead, htail, ih (by rw [pow_succ] at hc; omega)]
    omega

/-- Testing bit `i` of `bitsToNat L v` recovers `v i`. -/
theorem testBit_bitsToNat (L : ℕ) (v : Fin L → Bool) (i : Fin L) :
    (bitsToNat L v).testBit i.val = v i := by
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have htail :
        (∑ x : Fin L, if v x.succ then 2 ^ x.succ.val else 0) =
          2 * bitsToNat L (fun x => v x.succ) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases v x.succ <;> simp [pow_succ, mul_comm]
    rw [htail]
    refine Fin.cases ?_ ?_ i
    · cases v 0 <;> simp [Nat.testBit_zero]
    · intro j
      have hdiv :
          ((if v 0 then 2 ^ (0 : Fin (L + 1)).val else 0) +
              2 * bitsToNat L (fun x => v x.succ)) / 2 =
            bitsToNat L (fun x => v x.succ) := by
        cases v 0 <;> simp; omega
      rw [Fin.val_succ, Nat.testBit_succ, hdiv]
      exact ih (fun x => v x.succ) j

/-- Round trip in the opposite direction: `natToBits L (bitsToNat L v) = v`. -/
theorem natToBits_bitsToNat (L : ℕ) (v : Fin L → Bool) :
    natToBits L (bitsToNat L v) = v := by
  funext i
  exact testBit_bitsToNat L v i

/-! #### Wire-Length Helpers -/

/-- A natural number below `2 ^ K` has binary encoding of length at most `K`. -/
theorem length_encNat_le_of_lt_two_pow {c K : ℕ} (hc : c < 2 ^ K) : (encNat c).length ≤ K := by
  rw [encNat_apply, Nat.size_eq_bits_len c]
  exact Nat.size_le.mpr hc

/-- A framed list of words, each of length at most `M`, has length at most
`l.length * (2 * M + 1)`. -/
theorem length_encList_encBits_le {l : List (List Bool)} {M : ℕ}
    (hl : ∀ w ∈ l, w.length ≤ M) :
    (encList encBits l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    have hw : w.length ≤ M := hl w (List.mem_cons_self ..)
    have hws : (encList encBits ws).length ≤ ws.length * (2 * M + 1) :=
      ih fun u hu => hl u (List.mem_cons_of_mem w hu)
    simp only [encList_cons, encBits_apply, List.length_append, length_frame, List.length_cons,
      Nat.add_mul, one_mul]
    omega

/-! ### 4. Communication Complexity and IT-PIR vs. cPIR Separation -/

/-- Communication cost (in bits) of a 2D `r × c` matrix single-server cPIR protocol with
ciphertext bit-length `L`: upload `c * L` plus download `r * L`. -/
@[expose] def matrixComm (r c L : ℕ) : ℕ := (r + c) * L

/-- Every natural number `n` fits inside a `(Nat.sqrt n + 1) × (Nat.sqrt n + 1)` matrix. -/
theorem le_sq_sqrt_succ (n : ℕ) : n ≤ (Nat.sqrt n + 1) ^ 2 := by
  have h := Nat.lt_succ_sqrt n
  nlinarith

/-- Symmetric `√n`-side matrix communication simplifies to `2 * L * (Nat.sqrt n + 1)`. -/
theorem matrixComm_sqrt_le (n L : ℕ) :
    matrixComm (Nat.sqrt n + 1) (Nat.sqrt n + 1) L = 2 * L * (Nat.sqrt n + 1) := by
  unfold matrixComm
  ring

/-- For `n > (2 * L + 2) ^ 2`, the 2D matrix cPIR communication `2 * L * (Nat.sqrt n + 1)` is
strictly smaller than the database size `n`. -/
theorem matrixComm_sqrt_lt_of_gt {n L : ℕ} (hn : (2 * L + 2) ^ 2 < n) :
    matrixComm (Nat.sqrt n + 1) (Nat.sqrt n + 1) L < n := by
  rw [matrixComm_sqrt_le]
  set m := Nat.sqrt n
  have hsq_le : m ^ 2 ≤ n := by
    simpa [sq] using Nat.sqrt_le n
  have hsq_lt : n < (m + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt n
  have hm : 2 * L + 2 ≤ m := by
    by_contra hlt
    have hle : m + 1 ≤ 2 * L + 2 := by omega
    have hpow : (m + 1) ^ 2 ≤ (2 * L + 2) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  nlinarith

/-- Communication cost (in bits) of the Kushilevitz–Ostrovsky `d`-dimensional recursive
single-server cPIR protocol on an `s ^ d`-bit hypercube with ciphertext bit-length `L`:
upload `d * s * L` plus download `L ^ d`. -/
@[expose] def recursiveComm (d s L : ℕ) : ℕ := d * s * L + L ^ d

/-- When `L ^ d ≤ s`, the `d`-dimensional recursive communication is linear in the side length
`s = n ^ (1 / d)`. -/
theorem recursiveComm_le_linear {d s L : ℕ} (hs : L ^ d ≤ s) :
    recursiveComm d s L ≤ (d * L + 1) * s := by
  unfold recursiveComm
  nlinarith

/-- For `d ≥ 2` and `d * L + L ^ d < s ^ (d - 1)`, the `d`-dimensional recursive cPIR
communication is strictly smaller than the hypercube database size `s ^ d`. -/
theorem recursiveComm_lt_cube {d s L : ℕ} (hd : 2 ≤ d) (hs : d * L + L ^ d < s ^ (d - 1)) :
    recursiveComm d s L < s ^ d := by
  have hd1 : 1 ≤ d := by omega
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hsEq : s = 0 := by omega
    have hd_sub : d - 1 ≠ 0 := by omega
    rw [hsEq, zero_pow hd_sub] at hs
    omega
  have hmul : (d * L + L ^ d) * s < s ^ (d - 1) * s := Nat.mul_lt_mul_of_pos_right hs hs_pos
  have hpow : s ^ (d - 1) * s = s ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel hd1]
  rw [hpow] at hmul
  unfold recursiveComm
  have hLd : L ^ d ≤ L ^ d * s := Nat.le_mul_of_pos_right _ hs_pos
  nlinarith

/-- **Sublinear `O(n ^ (1 / d))` communication**: for every dimension `d ≥ 2` and ciphertext
length `L`, there exists a threshold `S₀` such that for every hypercube side length `s ≥ S₀`,
the `d`-dimensional recursive cPIR communication is strictly less than `s ^ d` and bounded by
`(d * L + 1) * s`. -/
theorem exists_recursiveComm_lt_of_eps {d : ℕ} (hd : 2 ≤ d) (L : ℕ) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀,
      recursiveComm d s L < s ^ d ∧ recursiveComm d s L ≤ (d * L + 1) * s := by
  refine ⟨d * L + L ^ d + 1, fun s hs => ?_⟩
  have hlin : recursiveComm d s L ≤ (d * L + 1) * s :=
    recursiveComm_le_linear (by omega)
  have hs_pos : 1 ≤ s := by omega
  have hpow : s ≤ s ^ (d - 1) := by
    calc
      s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ (d - 1) := Nat.pow_le_pow_right hs_pos (by omega)
  have hlt : recursiveComm d s L < s ^ d :=
    recursiveComm_lt_cube hd (by omega)
  exact ⟨hlt, hlin⟩

/-- **Computational PIR beats one-round information-theoretic PIR (2D matrix separation).**
Every perfectly correct and perfectly private one-round single-server information-theoretic PIR
scheme (`Protocols.PIR.Scheme`: one query message, one answer message) over a database of size
`n = Fintype.card ι > (2 * L + 2) ^ 2` requires strictly more communication than
`matrixComm (Nat.sqrt n + 1) (Nat.sqrt n + 1) L`. See `cpir_beats_interactive_itpir_matrix` for
the multi-round version. -/
theorem cpir_beats_itpir_matrix {ι S R Q A : Type} [Fintype S] [Unique S] [Fintype ι]
    [Fintype Q] [Fintype A] {P : Protocols.PIR.Scheme ι S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate) {L : ℕ}
    (hcard : (2 * L + 2) ^ 2 < Fintype.card ι) :
    matrixComm (Nat.sqrt (Fintype.card ι) + 1) (Nat.sqrt (Fintype.card ι) + 1) L <
      Protocols.PIR.communication S Q A :=
  (matrixComm_sqrt_lt_of_gt hcard).trans_le (P.card_le_communication hcorr hpriv)

/-- **Computational PIR beats one-round information-theoretic PIR (`d`-dimensional recursive
separation).** Every perfectly correct and perfectly private one-round single-server
information-theoretic PIR scheme (`Protocols.PIR.Scheme`) over a database of size
`Fintype.card ι ≥ s ^ d` (with `d ≥ 2` and `d * L + L ^ d < s ^ (d - 1)`) requires strictly more
communication than `recursiveComm d s L`. See `cpir_beats_interactive_itpir_recursive` for the
multi-round version. -/
theorem cpir_beats_itpir_recursive {ι S R Q A : Type} [Fintype S] [Unique S] [Fintype ι]
    [Fintype Q] [Fintype A] {P : Protocols.PIR.Scheme ι S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate) {d s L : ℕ}
    (hd : 2 ≤ d) (hs : d * L + L ^ d < s ^ (d - 1))
    (hcard : s ^ d ≤ Fintype.card ι) :
    recursiveComm d s L < Protocols.PIR.communication S Q A :=
  (recursiveComm_lt_cube hd hs).trans_le (hcard.trans (P.card_le_communication hcorr hpriv))

/-- **Computational PIR beats interactive information-theoretic PIR (2D matrix separation).**
Every perfectly correct and perfectly private single-server information-theoretic PIR scheme with
arbitrarily many rounds of interaction (`Protocols.PIR.InteractiveScheme`, communication measured
by worst-case protocol-tree depth) over a database of size `n = Fintype.card ι > (2 * L + 2) ^ 2`
has protocol depth strictly larger than `matrixComm (Nat.sqrt n + 1) (Nat.sqrt n + 1) L`. -/
theorem cpir_beats_interactive_itpir_matrix {ι C D : Type} [Fintype ι]
    {P : Protocols.PIR.InteractiveScheme ι C D} (hcorr : P.IsCorrect) (hpriv : P.IsPrivate)
    {L : ℕ} (hcard : (2 * L + 2) ^ 2 < Fintype.card ι) :
    matrixComm (Nat.sqrt (Fintype.card ι) + 1) (Nat.sqrt (Fintype.card ι) + 1) L <
      P.protocol.depth :=
  (matrixComm_sqrt_lt_of_gt hcard).trans_le (P.card_le_depth hcorr hpriv)

/-- **Computational PIR beats interactive information-theoretic PIR (`d`-dimensional recursive
separation).** Every perfectly correct and perfectly private multi-round single-server
information-theoretic PIR scheme (`Protocols.PIR.InteractiveScheme`) over a database of size
`Fintype.card ι ≥ s ^ d` (with `d ≥ 2` and `d * L + L ^ d < s ^ (d - 1)`) has protocol depth
strictly larger than `recursiveComm d s L`. -/
theorem cpir_beats_interactive_itpir_recursive {ι C D : Type} [Fintype ι]
    {P : Protocols.PIR.InteractiveScheme ι C D} (hcorr : P.IsCorrect) (hpriv : P.IsPrivate)
    {d s L : ℕ} (hd : 2 ≤ d) (hs : d * L + L ^ d < s ^ (d - 1))
    (hcard : s ^ d ≤ Fintype.card ι) :
    recursiveComm d s L < P.protocol.depth :=
  (recursiveComm_lt_cube hd hs).trans_le (hcard.trans (P.card_le_depth hcorr hpriv))

/-! ### 5. Unconditional Non-Vacuity Witnesses -/

/-- Trivial whole-database download protocol viewed as a `SingleServerCPIR (Fin n) Bool`. -/
private def trivialDownloadCPIR (n : ℕ) : SingleServerCPIR (Fin n) Bool where
  query _ _ := pure ([], [])
  answer _ x _ := List.ofFn x
  reconstruct _ i _ ans := ans.getD i.val false

/-- Unconditional joint non-vacuity witness for `SingleServerCPIR`: the trivial download
protocol satisfies `IsCorrect`, `IsStatCorrect 0`, `IsCompPrivate`, `IsChosenIndexPrivate`,
and `HasCommBound (fun _ => n)`. -/
example (n : ℕ) :
    let P := trivialDownloadCPIR n
    P.IsCorrect ∧ P.IsStatCorrect 0 ∧ P.IsCompPrivate ∧
      P.IsChosenIndexPrivate (encFinEnum (Fin n)) ∧ P.HasCommBound (fun _ => n) := by
  intro P
  have hcorr : P.IsCorrect := by
    intro k x i
    simp [P, trivialDownloadCPIR, SingleServerCPIR.run, pmf_norm, List.getD_eq_getElem?_getD]
  refine ⟨hcorr, hcorr.isStatCorrect_zero, ?_, ?_, ?_⟩
  · intro i₀ i₁
    exact ComputationallyIndistinguishable.refl _
  · exact Game.Indistinguishable.refl
      (fun A k => ProbComp.eval (P.chosenIndexGame A false k)) _
  · intro k x i r q hsupp
    simp only [P, trivialDownloadCPIR, pmf_norm, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hsupp
    rcases hsupp with ⟨rfl, rfl⟩
    simp [P, trivialDownloadCPIR]

/-- Concrete numerical IT-vs-cPIR separation (2D matrix): for `L = 4` and a 400-bit database,
matrix cPIR communicates `168 < 400` bits, strictly below the single-server IT-PIR lower bound. -/
example :
    matrixComm (Nat.sqrt (Fintype.card (Fin 400)) + 1)
        (Nat.sqrt (Fintype.card (Fin 400)) + 1) 4 <
      Protocols.PIR.communication Unit Unit (Fin 400 → Bool) :=
  cpir_beats_itpir_matrix
    (Protocols.PIR.isCorrect_download (Fin 400))
    (Protocols.PIR.isPrivate_download (Fin 400))
    (by rw [Fintype.card_fin]; decide)

/-- Concrete numerical IT-vs-cPIR separation (`d = 3` recursive): for `L = 2`, `s = 4`
(64-bit database), recursive cPIR communicates `32 < 64` bits, strictly below the IT-PIR bound. -/
example :
    recursiveComm 3 4 2 < Protocols.PIR.communication Unit Unit (Fin 64 → Bool) :=
  cpir_beats_itpir_recursive
    (Protocols.PIR.isCorrect_download (Fin 64))
    (Protocols.PIR.isPrivate_download (Fin 64))
    (by decide) (by decide) (by rw [Fintype.card_fin]; decide)

/-- Concrete numerical interactive IT-vs-cPIR separation (2D matrix): for `L = 4` and a 400-bit
database, matrix cPIR communicates `168` bits, strictly below the depth of the (interactive)
download scheme, and hence of every perfectly correct, perfectly private interactive scheme. -/
example :
    matrixComm (Nat.sqrt (Fintype.card (Fin 400)) + 1)
        (Nat.sqrt (Fintype.card (Fin 400)) + 1) 4 <
      (Protocols.PIR.InteractiveScheme.download 400).protocol.depth :=
  cpir_beats_interactive_itpir_matrix
    (Protocols.PIR.InteractiveScheme.isCorrect_download 400)
    (Protocols.PIR.InteractiveScheme.isPrivate_download 400)
    (by rw [Fintype.card_fin]; decide)

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
