module

public import PaperLib.InformationTheory.Cryptography.IdentityBasedEncryption.BBGHIBE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum.Prime

/-!
# Selective-ID IND-sID-CPA security of BBG '05 from asymmetric Decision `ℓ`-BDHE

This module formalizes the asymmetric (Type-3) Decision `ℓ`-Bilinear Diffie–Hellman Exponent
(`ℓ`-BDHE) assumption, the typed selective-ID IND-sID-CPA game `bbgSelectiveGame`, the exact
selective-ID simulator and reduction ([BonehBoyenGoh2005], Theorem 3.1), its asymptotic corollary,
and concrete non-vacuity witnesses over `ZMod 11` (`ℓ = 3`).

## Main definitions

* `lbdheY0Low`, `lbdheY0High`, `lbdheY1Low`: the `ℓ`-BDHE group powers `α¹, …, α^ℓ` in `G₀` and
  `G₁`, and `α^(ℓ + 2), …, α^(2ℓ)` in `G₀` (no `G₁` powers above `ℓ` are required).
* `lbdheRealExperiment`, `lbdheRandomExperiment`, `lbdheAdvantage`: fixed-group experiments.
* `LBDHEInput`, `encLBDHEInput`, `LBDHEDistinguisher`, `LBDHEDistinguisher.IsPPT`,
  `lbdheRealGame`, `lbdheRandomGame`, `DecisionLBDHE`: asymptotic Decision `ℓ`-BDHE assumption
  mirroring `PairingGroupFamily.DecisionBDH`.
* `bbgKeySpec`, `BBGSelectiveAdversary`, `bbgRealKeyOracle`, `bbgSelectiveExperiment`,
  `bbgSelectiveGame`, `bbgSelectiveAdv`, `bbgSelectiveFamilyGame`: typed selective-ID game.
* `bbgFirstDiffIdx`, `bbgLbdhePow₀`, `bbgImplicitMSK`, `bbgSimMPK`, `bbgSimCT`, `bbgSimKeyAt`,
  `bbgSimKey`, `bbgSimKeyOracle`, `bbgSimDistinguisher`, `bbgSimFamilyDistinguisher`: simulator.

## Main results

* `bbgFirstDiffIdx_some_of_not_prefix`: every valid (`BBGValidID`) non-prefix identity differs
  from the zero-padded target `ID*` at some coordinate `j < ID.length`.
* `eval_lbdheReal_bbgSimDistinguisher`: exact `PMF` equality between the real `ℓ`-BDHE world and
  `bbgSelectiveGame`.
* `eval_lbdheRandom_bbgSimDistinguisher_eq`: exact `PMF` equality between `b = false` and
  `b = true` in the random `ℓ`-BDHE world.
* `bbg_selective_ind_sID_cpa_of_lBDHE`: zero-loss concrete bound
  `bbgSelectiveAdv P d ℓ A ≤ lbdheAdvantage (sim false) + lbdheAdvantage (sim true)`.
* `bbg_selective_family_adv_le`, `bbg_selective_negligible_of_decisionLBDHE`: family-level bound
  and asymptotic IND-sID-CPA security under `DecisionLBDHE`.

## Deviations from [BonehBoyenGoh2005]

* Written additively over an asymmetric (Type-3) pairing `G₀ × G₁ → G_T`, using only `α¹, …, α^ℓ`
  in `G₁` and `α¹, …, α^ℓ, α^(ℓ + 2), …, α^(2ℓ)` in `G₀`.
* Produces one distinguisher per challenge bit (`false` / `true`) instead of flipping an internal
  challenge bit, giving a direct sum bound via the triangle inequality.
* Requires `0 < ℓ` so that `α • g₀` and `α • g₁` appear in the `ℓ`-BDHE tuple.

## References

* [D. Boneh, X. Boyen, E.-J. Goh, *Hierarchical Identity Based Encryption with Constant Size
  Ciphertext*, EUROCRYPT 2005, LNCS 3494, pp. 440–456][BonehBoyenGoh2005], Section 2.2 and
  Theorem 3.1.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.IdentityBasedEncryption.BBGHIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.IdentityBasedEncryption.BonehBoyen
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Asymmetric Decision `ℓ`-BDHE assumption -/

/-- Canonical word encoding of a `Fin k`-indexed family of values given an encoding `enc`. -/
@[expose] def encodeFinWord {α : Type} (k : ℕ) (enc : α → List Bool) (v : Fin k → α) : List Bool :=
  encList encBits (List.ofFn fun i => enc (v i))

/-- `encodeFinWord k enc` is injective whenever `enc` is injective. -/
theorem encodeFinWord_injective {α : Type} (k : ℕ) {enc : α → List Bool}
    (henc : Function.Injective enc) : Function.Injective (encodeFinWord k enc) := by
  intro v₁ v₂ h
  have hl := List.ofFn_injective ((encList encBits).injective h)
  funext i
  exact henc (congrFun hl i)

section LBDHE

variable (P : PairingGroupFamily)

/-- Low `G₀` powers `i ↦ α ^ (i + 1) • g₀` for `i : Fin ℓ` (exponents `1, …, ℓ`). -/
@[expose] def lbdheY0Low (d : P.G₀.Desc) (ℓ : ℕ) (α : ZMod (P.G₀.order d)) :
    Fin ℓ → P.G₀.Carrier d :=
  fun i => α ^ (i.val + 1) • P.G₀.generator d

/-- High `G₀` powers `i ↦ α ^ (ℓ + 2 + i) • g₀` for `i : Fin (ℓ - 1)` (exponents
`ℓ + 2, …, 2ℓ`, omitting the target exponent `ℓ + 1`). -/
@[expose] def lbdheY0High (d : P.G₀.Desc) (ℓ : ℕ) (α : ZMod (P.G₀.order d)) :
    Fin (ℓ - 1) → P.G₀.Carrier d :=
  fun i => α ^ (ℓ + 2 + i.val) • P.G₀.generator d

/-- Low `G₁` powers `i ↦ α ^ (i + 1) • g₁` for `i : Fin ℓ` (exponents `1, …, ℓ`). No `G₁` powers
above `ℓ` are required by the Type-3 BBG '05 reduction. -/
@[expose] def lbdheY1Low (d : P.G₀.Desc) (ℓ : ℕ) (α : ZMod (P.G₀.order d)) :
    Fin ℓ → P.G₁.Carrier d :=
  fun i => α ^ (i.val + 1) • P.G₁.generator d

/-- Real world of the fixed-group asymmetric Decision `ℓ`-BDHE experiment ([BonehBoyenGoh2005],
Section 2.2): draw uniform `α, s : ZMod q` and pass the tuple with `Z = (s * α ^ (ℓ + 1)) • g_T`.
-/
@[expose] noncomputable def lbdheRealExperiment (d : P.G₀.Desc) (ℓ : ℕ)
    (D : (Fin ℓ → P.G₀.Carrier d) → (Fin (ℓ - 1) → P.G₀.Carrier d) →
      (Fin ℓ → P.G₁.Carrier d) → P.G₁.Carrier d → P.GT.Carrier d → ProbComp Bool) :
    Experiment := do
  let α ← $ᵗ ZMod (P.G₀.order d)
  let s ← $ᵗ ZMod (P.G₀.order d)
  D (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (lbdheY1Low P d ℓ α)
    (s • P.G₁.generator d) ((s * α ^ (ℓ + 1)) • P.GT.generator d)

/-- Random world of the fixed-group asymmetric Decision `ℓ`-BDHE experiment: draw uniform
`α, s, z : ZMod q` and pass the tuple with independent `Z = z • g_T`. -/
@[expose] noncomputable def lbdheRandomExperiment (d : P.G₀.Desc) (ℓ : ℕ)
    (D : (Fin ℓ → P.G₀.Carrier d) → (Fin (ℓ - 1) → P.G₀.Carrier d) →
      (Fin ℓ → P.G₁.Carrier d) → P.G₁.Carrier d → P.GT.Carrier d → ProbComp Bool) :
    Experiment := do
  let α ← $ᵗ ZMod (P.G₀.order d)
  let s ← $ᵗ ZMod (P.G₀.order d)
  let z ← $ᵗ ZMod (P.G₀.order d)
  D (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (lbdheY1Low P d ℓ α)
    (s • P.G₁.generator d) (z • P.GT.generator d)

/-- Fixed-group asymmetric Decision `ℓ`-BDHE distinguishing advantage of `D`. -/
@[expose] noncomputable def lbdheAdvantage (d : P.G₀.Desc) (ℓ : ℕ)
    (D : (Fin ℓ → P.G₀.Carrier d) → (Fin (ℓ - 1) → P.G₀.Carrier d) →
      (Fin ℓ → P.G₁.Carrier d) → P.G₁.Carrier d → P.GT.Carrier d → ProbComp Bool) : ℝ≥0 :=
  Experiment.advantage (lbdheRealExperiment P d ℓ D) (lbdheRandomExperiment P d ℓ D)

/-- Input of an asymptotic asymmetric Decision `ℓ`-BDHE distinguisher. -/
structure LBDHEInput (ℓ : ℕ) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Public group parameters `d`. -/
  groupParameters : P.G₀.Desc
  /-- Low `G₀` powers `α¹, …, α^ℓ`. -/
  y₀Low : Fin ℓ → P.G₀.Carrier groupParameters
  /-- High `G₀` powers `α^(ℓ + 2), …, α^(2ℓ)`. -/
  y₀High : Fin (ℓ - 1) → P.G₀.Carrier groupParameters
  /-- Low `G₁` powers `α¹, …, α^ℓ`. -/
  y₁Low : Fin ℓ → P.G₁.Carrier groupParameters
  /-- Challenge `G₁` element `s • g₁`. -/
  sG₁ : P.G₁.Carrier groupParameters
  /-- Candidate target element, either `(s * α ^ (ℓ + 1)) • g_T` or uniform `z • g_T`. -/
  candidateTarget : P.GT.Carrier groupParameters

/-- Encoding of an `LBDHEInput` via `enc_structure`, matching `PairingGroupFamily.encDBDHInput`. -/
enc_structure encLBDHEInput (P : PairingGroupFamily) (ℓ : ℕ) : LBDHEInput P ℓ where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  y₀Low : (encodeFinWord ℓ (P.G₀.encode groupParameters))
    using (encodeFinWord_injective ℓ (P.G₀.encode_injective groupParameters)),
  y₀High : (encodeFinWord (ℓ - 1) (P.G₀.encode groupParameters))
    using (encodeFinWord_injective (ℓ - 1) (P.G₀.encode_injective groupParameters)),
  y₁Low : (encodeFinWord ℓ (P.G₁.encode groupParameters))
    using (encodeFinWord_injective ℓ (P.G₁.encode_injective groupParameters)),
  sG₁ : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters),
  candidateTarget : (P.GT.encode groupParameters) using (P.GT.encode_injective groupParameters)

/-- An asymptotic asymmetric Decision `ℓ`-BDHE distinguisher over `P`. -/
abbrev LBDHEDistinguisher (ℓ : ℕ) : Type :=
  ℕ → (d : P.G₀.Desc) →
    (Fin ℓ → P.G₀.Carrier d) → (Fin (ℓ - 1) → P.G₀.Carrier d) →
    (Fin ℓ → P.G₁.Carrier d) → P.G₁.Carrier d → P.GT.Carrier d → ProbComp Bool

/-- Uniform strict PPT predicate for an `LBDHEDistinguisher`. -/
@[expose] def LBDHEDistinguisher.IsPPT {P : PairingGroupFamily} {ℓ : ℕ}
    (D : LBDHEDistinguisher P ℓ) : Prop :=
  IsPPTOn (encLBDHEInput P ℓ) encBool fun x =>
    D x.secParam x.groupParameters x.y₀Low x.y₀High x.y₁Low x.sG₁ x.candidateTarget

/-- Real asymptotic Decision `ℓ`-BDHE game under setup law `setup`. -/
@[expose] noncomputable def lbdheRealGame (ℓ : ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (D : LBDHEDistinguisher P ℓ) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => lbdheRealExperiment P d ℓ (D n d)

/-- Random asymptotic Decision `ℓ`-BDHE game under setup law `setup`. -/
@[expose] noncomputable def lbdheRandomGame (ℓ : ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (D : LBDHEDistinguisher P ℓ) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => lbdheRandomExperiment P d ℓ (D n d)

/-- The asymmetric **Decision `ℓ`-BDHE assumption** ([BonehBoyenGoh2005], Section 2.2) over
pairing family `P`, depth `ℓ`, and setup law `setup`: every uniform strict PPT distinguisher has
negligible distinguishing advantage between `lbdheRealGame` and `lbdheRandomGame`. -/
@[expose] def DecisionLBDHE (ℓ : ℕ) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  Game.Indistinguishable (lbdheRealGame P ℓ setup) (lbdheRandomGame P ℓ setup)
    LBDHEDistinguisher.IsPPT

/-! ### Typed selective-ID IND-sID-CPA game -/

/-- Oracle specification for BBG '05 key extraction: takes an identity `ID` and returns `some sk`
for valid non-prefix queries or `none` when rejected. -/
abbrev bbgKeySpec (d : P.G₀.Desc) : List (ZMod (P.G₀.order d)) → Type :=
  fun _ => Option (BBGSK P d)

/-- A typed selective-ID IND-sID-CPA adversary against BBG '05 over group `d` and max depth `ℓ`. -/
structure BBGSelectiveAdversary (d : P.G₀.Desc) (ℓ : ℕ) where
  /-- State saved between the target-commitment stage and the challenge-selection stage. -/
  TargetState : Type
  /-- State saved between the challenge-selection stage and the guessing stage. -/
  GuessState : Type
  /-- Commit to the target identity `ID*` before seeing `mpk`. -/
  target : ProbComp (List (ZMod (P.G₀.order d)) × TargetState)
  /-- Given `TargetState` and `mpk`, interact with the key oracle and output `(m₀, m₁)` and saved
  state. -/
  choose : TargetState → BBGMPK P d ℓ →
    ProbOracleComp (bbgKeySpec P d) ((P.GT.Carrier d × P.GT.Carrier d) × GuessState)
  /-- Given `GuessState` and challenge ciphertext `CT*`, interact with the key oracle and output a
  guess bit `b'`. -/
  guess : GuessState → BBGCT P d → ProbOracleComp (bbgKeySpec P d) Bool

/-- Honest logging key-extraction oracle in the selective-ID game: answers valid identities that
are **not** prefixes of `targetID`, logs answered queries, and returns `none` otherwise. -/
@[expose] noncomputable def bbgRealKeyOracle (d : P.G₀.Desc) (ℓ : ℕ) (msk : BBGMSK P d ℓ)
    (targetID ID : List (ZMod (P.G₀.order d))) :
    StateT (List (List (ZMod (P.G₀.order d)))) ProbComp (Option (BBGSK P d)) :=
  fun log =>
    if bbgValidIDBool ℓ ID && !decide (ID <+: targetID) then do
      let sk ← (bbgTypedHIBE P d ℓ).keyGen msk ID
      return (some sk, ID :: log)
    else
      return (none, log)

/-- The typed selective-ID IND-sID-CPA experiment for challenge bit `b` ([BonehBoyenGoh2005],
Section 2.1). Returns `false` if the adversary commits to an invalid target identity. -/
@[expose] noncomputable def bbgSelectiveExperiment (d : P.G₀.Desc) (ℓ : ℕ)
    (A : BBGSelectiveAdversary P d ℓ) (b : Bool) : Experiment := do
  let ⟨targetID, st₀⟩ ← A.target
  if bbgValidIDBool ℓ targetID then do
    let ⟨mpk, msk⟩ ← (bbgTypedHIBE P d ℓ).setup
    let oracle := bbgRealKeyOracle P d ℓ msk targetID
    let ⟨⟨⟨m₀, m₁⟩, st₁⟩, log₁⟩ ← (ProbOracleComp.runState (A.choose st₀ mpk) oracle).run []
    let ct ← (bbgTypedHIBE P d ℓ).encrypt mpk targetID (if b then m₁ else m₀)
    let ⟨b', _log₂⟩ ← (ProbOracleComp.runState (A.guess st₁ ct) oracle).run log₁
    return b'
  else
    return false

/-- The law (`Game`) of `bbgSelectiveExperiment`. -/
@[expose] noncomputable def bbgSelectiveGame (d : P.G₀.Desc) (ℓ : ℕ)
    (A : BBGSelectiveAdversary P d ℓ) (b : Bool) : Game :=
  ProbComp.eval (bbgSelectiveExperiment P d ℓ A b)

/-- The selective-ID IND-sID-CPA distinguishing advantage of `A` over fixed group `d`. -/
@[expose] noncomputable def bbgSelectiveAdv (d : P.G₀.Desc) (ℓ : ℕ)
    (A : BBGSelectiveAdversary P d ℓ) : ℝ≥0 :=
  Game.advantage (bbgSelectiveGame P d ℓ A false) (bbgSelectiveGame P d ℓ A true)

/-- Asymptotic selective-ID IND-sID-CPA game under setup law `setup`. -/
@[expose] noncomputable def bbgSelectiveFamilyGame (ℓ : ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (A : ℕ → (d : P.G₀.Desc) → BBGSelectiveAdversary P d ℓ) (b : Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => bbgSelectiveExperiment P d ℓ (A n d) b

/-! ### Selective-ID simulator and exact reduction to Decision `ℓ`-BDHE -/

/-- The first index `j < ID.length` where `ID[j] ≠ targetID.getD j 0`, if one exists. -/
@[expose] def bbgFirstDiffIdx {q : ℕ} (ID targetID : List (ZMod q)) : Option ℕ :=
  (List.range ID.length).find? fun j => decide (ID.getD j 0 ≠ targetID.getD j 0)

/-- **Key soundness consequence of `BBGValidID`**: if `ID` has all nonzero components and is not a
prefix of `targetID`, then `bbgFirstDiffIdx ID targetID` returns `some j` with `j < ID.length` and
`ID.getD j 0 ≠ targetID.getD j 0`. -/
theorem bbgFirstDiffIdx_some_of_not_prefix {q ℓ : ℕ}
    {ID targetID : List (ZMod q)} (hID : BBGValidID ℓ ID) (hnp : ¬ (ID <+: targetID)) :
    ∃ j, bbgFirstDiffIdx ID targetID = some j ∧ j < ID.length ∧
      ID.getD j 0 ≠ targetID.getD j 0 := by
  have hex : ∃ j ∈ List.range ID.length, decide (ID.getD j 0 ≠ targetID.getD j 0) = true := by
    by_contra hall
    push Not at hall
    have heq : ∀ j, j < ID.length → ID.getD j 0 = targetID.getD j 0 := by
      intro j hj
      simpa using hall j (List.mem_range.mpr hj)
    by_cases hlen : ID.length ≤ targetID.length
    · apply hnp
      refine ⟨targetID.drop ID.length, ?_⟩
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
      by_cases hi : i < ID.length
      · rw [List.getElem_append_left hi]
        have h := heq i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (lt_of_lt_of_le hi hlen), Option.getD_some] at h
        exact h
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
        simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]
    · have htlt : targetID.length < ID.length := Nat.lt_of_not_le hlen
      have h := heq targetID.length htlt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htlt,
        List.getElem?_eq_none le_rfl, Option.getD_some, Option.getD_none] at h
      exact hID.2 ID[targetID.length] (List.getElem_mem htlt) h
  cases hfind : bbgFirstDiffIdx ID targetID with
  | none =>
    obtain ⟨j, hjmem, hjtrue⟩ := hex
    simp only [bbgFirstDiffIdx, List.find?_eq_none] at hfind
    exact absurd hjtrue (hfind j hjmem)
  | some j =>
    have hjmem := List.mem_of_find?_eq_some hfind
    have hjpred := List.find?_some hfind
    exact ⟨j, rfl, List.mem_range.mp hjmem, by simpa using hjpred⟩

/-- Look up `α ^ e • g₀` from `(y₀Low, y₀High)` for `e ∈ [1, ℓ] ∪ [ℓ + 2, 2ℓ]`. -/
@[expose] def bbgLbdhePow₀ {d : P.G₀.Desc} {ℓ : ℕ}
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d) (e : ℕ) :
    P.G₀.Carrier d :=
  if h₁ : 1 ≤ e ∧ e ≤ ℓ then
    y₀Low ⟨e - 1, by omega⟩
  else if h₂ : ℓ + 2 ≤ e ∧ e ≤ 2 * ℓ then
    y₀High ⟨e - (ℓ + 2), by omega⟩
  else
    0

/-- On real `ℓ`-BDHE inputs, `bbgLbdhePow₀` returns `α ^ e • g₀` for every
`e ∈ [1, 2ℓ] \ {ℓ + 1}`. -/
theorem bbgLbdhePow₀_real {d : P.G₀.Desc} {ℓ : ℕ} (α : ZMod (P.G₀.order d)) {e : ℕ}
    (hlo : 1 ≤ e) (hhi : e ≤ 2 * ℓ) (hne : e ≠ ℓ + 1) :
    bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) e = α ^ e • P.G₀.generator d := by
  unfold bbgLbdhePow₀ lbdheY0Low lbdheY0High
  by_cases h : e ≤ ℓ
  · have h1 : 1 ≤ e ∧ e ≤ ℓ := ⟨hlo, h⟩
    simp only [h1, and_self, ↓reduceDIte, Nat.sub_add_cancel hlo]
  · have h1 : ¬ (1 ≤ e ∧ e ≤ ℓ) := by omega
    have h2 : ℓ + 2 ≤ e ∧ e ≤ 2 * ℓ := ⟨by omega, hhi⟩
    simp only [h1, ↓reduceDIte, h2, and_self, show ℓ + 2 + (e - (ℓ + 2)) = e by omega]

/-- The implicit master secret key programmed by the BBG '05 simulator for target `targetID`:
`β = α ^ ℓ + β'`, `h_i = γ_i + α ^ (ℓ - i)`, `δ = δ' - ∑ i, I*_i * α ^ (ℓ - i)`. -/
@[expose] def bbgImplicitMSK {d : P.G₀.Desc} {ℓ : ℕ}
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) : BBGMSK P d ℓ where
  α := α
  β := α ^ ℓ + β'
  δ := δ' - ∑ i : Fin ℓ, bbgPadID ℓ targetID i * α ^ (ℓ - i.val)
  h i := γ i + α ^ (ℓ - i.val)

/-- Simulated master public key constructed solely from `y₀Low`, `y₁Low`, `β'`, `δ'`, `γ`, and
`targetID` (requiring `0 < ℓ` for `α • g₁`). -/
@[expose] def bbgSimMPK {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₁Low : Fin ℓ → P.G₁.Carrier d)
    (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) : BBGMPK P d ℓ where
  u₁ := y₁Low ⟨0, hℓ⟩
  h₀Zero := δ' • P.G₀.generator d -
    ∑ i : Fin ℓ, bbgPadID ℓ targetID i • y₀Low ⟨ℓ - 1 - i.val, by omega⟩
  hsZero i := γ i • P.G₀.generator d + y₀Low ⟨ℓ - 1 - i.val, by omega⟩
  h₀One := δ' • P.G₁.generator d -
    ∑ i : Fin ℓ, bbgPadID ℓ targetID i • y₁Low ⟨ℓ - 1 - i.val, by omega⟩
  hsOne i := γ i • P.G₁.generator d + y₁Low ⟨ℓ - 1 - i.val, by omega⟩
  T := P.pair d (y₀Low ⟨ℓ - 1, by omega⟩ + β' • P.G₀.generator d) (y₁Low ⟨0, hℓ⟩)

/-- Simulated challenge ciphertext for `targetID` and message `m`: all `α`-powers cancel in `c₁`,
and `c₂ = Z + β' • e(α • g₀, s • g₁) + m`. -/
@[expose] def bbgSimCT {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (sG₁ : P.G₁.Carrier d) (Z : P.GT.Carrier d)
    (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) (m : P.GT.Carrier d) : BBGCT P d :=
  (sG₁,
    (δ' + ∑ i : Fin ℓ, bbgPadID ℓ targetID i * γ i) • sG₁,
    Z + β' • P.pair d (y₀Low ⟨0, hℓ⟩) sG₁ + m)

/-- Simulated secret key at a specified differing index `j < ℓ` with randomness `r'`. -/
@[expose] def bbgSimKeyAt {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d)
    (mpk : BBGMPK P d ℓ) (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) (j : ℕ) (hj : j < ℓ)
    (r' : ZMod (P.G₀.order d)) : BBGSK P d :=
  let Δ : Fin ℓ → ZMod (P.G₀.order d) := fun i => bbgPadID ℓ ID i - bbgPadID ℓ targetID i
  let jFin : Fin ℓ := ⟨j, hj⟩
  let inv := (Δ jFin)⁻¹
  let C := δ' + ∑ i : Fin ℓ, bbgPadID ℓ ID i * γ i
  let yj := y₀Low jFin
  let cross : P.G₀.Carrier d :=
    ∑ i ∈ Finset.univ.erase jFin,
      (inv * Δ i) • bbgLbdhePow₀ P y₀Low y₀High (ℓ - i.val + j + 1)
  { a₀ := β' • y₀Low ⟨0, hℓ⟩ + r' • bbgHash₀ P mpk ID - (inv * C) • yj - cross
    a₁ := r' • P.G₀.generator d - inv • yj
    bs := (List.range (ℓ - ID.length)).map fun m =>
      if hm : ID.length + m < ℓ then
        let kFin : Fin ℓ := ⟨ID.length + m, hm⟩
        r' • mpk.hsZero kFin - (inv * γ kFin) • yj -
          inv • bbgLbdhePow₀ P y₀Low y₀High (ℓ - (ID.length + m) + j + 1)
      else 0 }

/-- Simulated secret key using `bbgFirstDiffIdx ID targetID`. -/
@[expose] def bbgSimKey {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d)
    (mpk : BBGMPK P d ℓ) (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) (r' : ZMod (P.G₀.order d)) : BBGSK P d :=
  match bbgFirstDiffIdx ID targetID with
  | some j =>
    if hj : j < ℓ then
      bbgSimKeyAt P hℓ y₀Low y₀High mpk β' δ' γ targetID ID j hj r'
    else ⟨0, 0, []⟩
  | none => ⟨0, 0, []⟩

/-- Simulated logging key oracle answering valid non-prefix queries with `bbgSimKey`. -/
@[expose] noncomputable def bbgSimKeyOracle {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d)
    (mpk : BBGMPK P d ℓ) (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) :
    StateT (List (List (ZMod (P.G₀.order d)))) ProbComp (Option (BBGSK P d)) :=
  fun log =>
    if bbgValidIDBool ℓ ID && !decide (ID <+: targetID) then do
      let r' ← $ᵗ ZMod (P.G₀.order d)
      return (some (bbgSimKey P hℓ y₀Low y₀High mpk β' δ' γ targetID ID r'), ID :: log)
    else
      return (none, log)

/-- The fixed-group Decision `ℓ`-BDHE distinguisher simulating `bbgSelectiveExperiment` for
challenge bit `b`. -/
@[expose] noncomputable def bbgSimDistinguisher (d : P.G₀.Desc) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (A : BBGSelectiveAdversary P d ℓ) (b : Bool)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d)
    (y₁Low : Fin ℓ → P.G₁.Carrier d) (sG₁ : P.G₁.Carrier d) (Z : P.GT.Carrier d) :
    ProbComp Bool := do
  let ⟨targetID, st₀⟩ ← A.target
  if bbgValidIDBool ℓ targetID then do
    let β' ← $ᵗ ZMod (P.G₀.order d)
    let δ' ← $ᵗ ZMod (P.G₀.order d)
    let γ ← $ᵗ (Fin ℓ → ZMod (P.G₀.order d))
    let mpk := bbgSimMPK P hℓ y₀Low y₁Low β' δ' γ targetID
    let oracle := bbgSimKeyOracle P hℓ y₀Low y₀High mpk β' δ' γ targetID
    let ⟨⟨⟨m₀, m₁⟩, st₁⟩, log₁⟩ ← (ProbOracleComp.runState (A.choose st₀ mpk) oracle).run []
    let ct := bbgSimCT P hℓ y₀Low sG₁ Z β' δ' γ targetID (if b then m₁ else m₀)
    let ⟨b', _log₂⟩ ← (ProbOracleComp.runState (A.guess st₁ ct) oracle).run log₁
    return b'
  else
    return false

/-- Asymptotic family version of `bbgSimDistinguisher`. -/
@[expose] noncomputable def bbgSimFamilyDistinguisher (ℓ : ℕ) (hℓ : 0 < ℓ)
    (A : ℕ → (d : P.G₀.Desc) → BBGSelectiveAdversary P d ℓ) (b : Bool) :
    LBDHEDistinguisher P ℓ :=
  fun n d => bbgSimDistinguisher P d ℓ hℓ (A n d) b

/-! #### Proof of perfect simulation in the real `ℓ`-BDHE world -/

/-- `bbgSimMPK` on real `ℓ`-BDHE powers equals `bbgMPKOf (bbgImplicitMSK ...)`. -/
theorem bbgSimMPK_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) :
    bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID =
      bbgMPKOf P (bbgImplicitMSK P α β' δ' γ targetID) := by
  have hexp : ∀ i : Fin ℓ, ℓ - 1 - i.val + 1 = ℓ - i.val := fun i => by omega
  have hℓexp : ℓ - 1 + 1 = ℓ := by omega
  unfold bbgSimMPK bbgMPKOf bbgImplicitMSK lbdheY0Low lbdheY1Low
  congr 1
  · simp
  · rw [sub_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hexp i, smul_smul]
  · funext i
    simp [hexp i, add_smul]
  · rw [sub_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hexp i, smul_smul]
  · funext i
    simp [hexp i, add_smul]
  · simp only [hℓexp, zero_add, pow_one, ← add_smul, P.pair_smul_generator_smul_generator]
    exact congrArg (· • P.GT.generator d) (by ring)

/-- Expansion of `bbgIdSum` under `bbgImplicitMSK` into the `α`-free part and the `Δ`-weighted
`α`-powers. -/
private theorem bbgIdSum_implicit {d : P.G₀.Desc} {ℓ : ℕ}
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) (hID : ID.length ≤ ℓ) :
    let msk := bbgImplicitMSK P α β' δ' γ targetID
    bbgIdSum msk.δ msk.h ID =
      (δ' + ∑ i : Fin ℓ, bbgPadID ℓ ID i * γ i) +
        ∑ i : Fin ℓ, (bbgPadID ℓ ID i - bbgPadID ℓ targetID i) * α ^ (ℓ - i.val) := by
  dsimp only [bbgImplicitMSK]
  rw [bbgIdSum_eq_sum_padID _ _ _ hID]
  simp only [mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- `bbgSimCT` on a real `ℓ`-BDHE challenge equals `bbgCiphertext` under `bbgImplicitMSK`. -/
theorem bbgSimCT_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α s β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) (ht : targetID.length ≤ ℓ)
    (m : P.GT.Carrier d) :
    bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d)
        ((s * α ^ (ℓ + 1)) • P.GT.generator d) β' δ' γ targetID m =
      bbgCiphertext P (bbgMPKOf P (bbgImplicitMSK P α β' δ' γ targetID)) targetID s m := by
  have hsum : bbgIdSum (bbgImplicitMSK P α β' δ' γ targetID).δ
      (bbgImplicitMSK P α β' δ' γ targetID).h targetID =
      δ' + ∑ i : Fin ℓ, bbgPadID ℓ targetID i * γ i := by
    rw [bbgIdSum_implicit P α β' δ' γ targetID targetID ht]
    simp
  unfold bbgSimCT bbgCiphertext
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [bbgHash₁_mpkOf, hsum, smul_smul, smul_smul, mul_comm]
  · simp only [lbdheY0Low, zero_add, pow_one, P.pair_smul_generator_smul_generator,
      bbgMPKOf, bbgImplicitMSK, smul_smul, ← add_smul]
    congr 1
    exact congrArg (· • P.GT.generator d) (by ring)

/-- `bbgSimKeyAt` on real `ℓ`-BDHE powers equals `bbgSecretKey` under `bbgImplicitMSK` with
implicit randomness `r = r' - Δ_j⁻¹ * α ^ (j + 1)`. -/
theorem bbgSimKeyAt_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) (hID : ID.length ≤ ℓ)
    (j : ℕ) (hj : j < ID.length)
    (hdiff : ID.getD j 0 ≠ targetID.getD j 0) (r' : ZMod (P.G₀.order d)) :
    let hjℓ : j < ℓ := lt_of_lt_of_le hj hID
    let msk := bbgImplicitMSK P α β' δ' γ targetID
    let inv := (ID.getD j 0 - targetID.getD j 0)⁻¹
    bbgSimKeyAt P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
        (bbgMPKOf P msk) β' δ' γ targetID ID j hjℓ r' =
      bbgSecretKey P msk ID (r' - inv * α ^ (j + 1)) := by
  intro hjℓ msk inv
  have hΔne : ID.getD j 0 - targetID.getD j 0 ≠ 0 := sub_ne_zero.mpr hdiff
  have hinvΔ : inv * (ID.getD j 0 - targetID.getD j 0) = 1 := inv_mul_cancel₀ hΔne
  have hinv_eq : (bbgPadID ℓ ID ⟨j, hjℓ⟩ - bbgPadID ℓ targetID ⟨j, hjℓ⟩)⁻¹ = inv := rfl
  refine BBGSK.ext ?_ ?_ ?_
  · dsimp only [bbgSimKeyAt, bbgSecretKey]
    rw [bbgHash₀_mpkOf, hinv_eq]
    have hcross : (∑ i ∈ Finset.univ.erase (⟨j, hjℓ⟩ : Fin ℓ),
        (inv * (bbgPadID ℓ ID i - bbgPadID ℓ targetID i)) •
          bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (ℓ - i.val + j + 1)) =
        (∑ i ∈ Finset.univ.erase (⟨j, hjℓ⟩ : Fin ℓ),
          (inv * (bbgPadID ℓ ID i - bbgPadID ℓ targetID i)) * α ^ (ℓ - i.val + j + 1)) •
          P.G₀.generator d := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hine : i ≠ ⟨j, hjℓ⟩ := (Finset.mem_erase.mp hi).1
      have hvne : i.val ≠ j := fun h => hine (Fin.ext h)
      rw [bbgLbdhePow₀_real P α (by omega) (by omega) (by omega), smul_smul]
    rw [hcross]
    simp only [lbdheY0Low, zero_add, pow_one, smul_smul, ← add_smul, ← sub_smul]
    congr 1
    have hsplit : ∑ i : Fin ℓ,
        (inv * (bbgPadID ℓ ID i - bbgPadID ℓ targetID i)) * α ^ (ℓ - i.val + j + 1) =
        α ^ (ℓ + 1) + ∑ i ∈ Finset.univ.erase (⟨j, hjℓ⟩ : Fin ℓ),
          (inv * (bbgPadID ℓ ID i - bbgPadID ℓ targetID i)) * α ^ (ℓ - i.val + j + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hjℓ⟩ : Fin ℓ))]
      congr 1
      have hidx : ℓ - j + j + 1 = ℓ + 1 := by omega
      simp only [bbgPadID, hidx, hinvΔ, one_mul]
    have hmulsum : inv * α ^ (j + 1) *
        (∑ i : Fin ℓ, (bbgPadID ℓ ID i - bbgPadID ℓ targetID i) * α ^ (ℓ - i.val)) =
        ∑ i : Fin ℓ,
          (inv * (bbgPadID ℓ ID i - bbgPadID ℓ targetID i)) * α ^ (ℓ - i.val + j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpow : α ^ (j + 1) * α ^ (ℓ - i.val) = α ^ (ℓ - i.val + j + 1) := by
        rw [← pow_add]; congr 1; omega
      calc inv * α ^ (j + 1) * ((bbgPadID ℓ ID i - bbgPadID ℓ targetID i) * α ^ (ℓ - i.val))
          = inv * (bbgPadID ℓ ID i - bbgPadID ℓ targetID i) *
              (α ^ (j + 1) * α ^ (ℓ - i.val)) := by ring
        _ = _ := by rw [hpow]
    have hterm : inv * α ^ (j + 1) * bbgIdSum msk.δ msk.h ID =
        inv * (δ' + ∑ i : Fin ℓ, bbgPadID ℓ ID i * γ i) * α ^ (j + 1) +
          α ^ (ℓ + 1) + ∑ i ∈ Finset.univ.erase (⟨j, hjℓ⟩ : Fin ℓ),
            (inv * (bbgPadID ℓ ID i - bbgPadID ℓ targetID i)) * α ^ (ℓ - i.val + j + 1) := by
      rw [bbgIdSum_implicit P α β' δ' γ targetID ID hID, mul_add, hmulsum, hsplit]
      ring
    have hexpand : msk.α * msk.β + (r' - inv * α ^ (j + 1)) * bbgIdSum msk.δ msk.h ID =
        α ^ (ℓ + 1) + β' * α + r' * bbgIdSum msk.δ msk.h ID -
          inv * α ^ (j + 1) * bbgIdSum msk.δ msk.h ID := by
      dsimp only [msk, bbgImplicitMSK]; ring
    rw [hexpand, hterm]
    ring
  · dsimp only [bbgSimKeyAt, bbgSecretKey, lbdheY0Low]
    rw [hinv_eq]
    simp only [smul_smul, ← sub_smul]
  · dsimp only [bbgSimKeyAt, bbgSecretKey, bbgMPKOf]
    rw [hinv_eq]
    refine List.map_congr_left fun m hm => ?_
    have hmlt : m < ℓ - ID.length := List.mem_range.mp hm
    have hkm : ID.length + m < ℓ := by omega
    simp only [hkm, ↓reduceDIte]
    rw [bbgLbdhePow₀_real P α (by omega) (by omega) (by omega)]
    simp only [lbdheY0Low, smul_smul, ← sub_smul]
    congr 1
    dsimp only [msk, bbgImplicitMSK]
    have hpow : α ^ (j + 1) * α ^ (ℓ - (ID.length + m)) =
        α ^ (ℓ - (ID.length + m) + j + 1) := by
      rw [← pow_add]; congr 1; omega
    calc r' * (γ ⟨ID.length + m, hkm⟩ + α ^ (ℓ - (ID.length + m))) -
          inv * γ ⟨ID.length + m, hkm⟩ * α ^ (j + 1) -
          inv * α ^ (ℓ - (ID.length + m) + j + 1)
        = r' * (γ ⟨ID.length + m, hkm⟩ + α ^ (ℓ - (ID.length + m))) -
          inv * γ ⟨ID.length + m, hkm⟩ * α ^ (j + 1) -
          inv * (α ^ (j + 1) * α ^ (ℓ - (ID.length + m))) := by rw [hpow]
      _ = (r' - inv * α ^ (j + 1)) *
          (γ ⟨ID.length + m, hkm⟩ + α ^ (ℓ - (ID.length + m))) := by ring

/-- Pointwise `PMF` equality between `bbgSimKeyOracle` (on real `ℓ`-BDHE inputs) and
`bbgRealKeyOracle` (under `bbgImplicitMSK`). -/
private theorem eval_bbgSimKeyOracle_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d)))
    (log : List (List (ZMod (P.G₀.order d)))) :
    ProbComp.eval (bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
        (bbgMPKOf P (bbgImplicitMSK P α β' δ' γ targetID)) β' δ' γ targetID ID log) =
      ProbComp.eval (bbgRealKeyOracle P d ℓ
        (bbgImplicitMSK P α β' δ' γ targetID) targetID ID log) := by
  unfold bbgSimKeyOracle bbgRealKeyOracle
  by_cases hcond : (bbgValidIDBool ℓ ID && !decide (ID <+: targetID)) = true
  · simp only [hcond, ↓reduceIte, bbgTypedHIBE, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_map, Function.comp_def]
    have ⟨hvb, hnpb⟩ := Bool.and_eq_true_iff.mp hcond
    have hID : BBGValidID ℓ ID := bbgValidIDBool_eq_true_iff.mp hvb
    have hnp : ¬ (ID <+: targetID) := by simpa using hnpb
    obtain ⟨j, hfind, hjlt, hdiff⟩ := bbgFirstDiffIdx_some_of_not_prefix hID hnp
    have hjℓ : j < ℓ := lt_of_lt_of_le hjlt hID.1
    let shift : ZMod (P.G₀.order d) := (ID.getD j 0 - targetID.getD j 0)⁻¹ * α ^ (j + 1)
    have hfn : ∀ r' : ZMod (P.G₀.order d),
        bbgSimKey P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
          (bbgMPKOf P (bbgImplicitMSK P α β' δ' γ targetID)) β' δ' γ targetID ID r' =
        bbgSecretKey P (bbgImplicitMSK P α β' δ' γ targetID) ID (r' - shift) := by
      intro r'
      simp only [bbgSimKey, hfind, hjℓ, ↓reduceDIte]
      exact bbgSimKeyAt_eq P hℓ α β' δ' γ targetID ID hID.1 j hjlt hdiff r'
    simp_rw [hfn]
    exact PMF.uniformOfFintype_bind_equiv (Equiv.subRight shift)
      (fun r => PMF.pure (some (bbgSecretKey P (bbgImplicitMSK P α β' δ' γ targetID) ID r),
        ID :: log))
  · simp [hcond]

/-- **Perfect simulation in the real `ℓ`-BDHE world**: `lbdheRealExperiment` on
`bbgSimDistinguisher P d ℓ hℓ A b` has the **exact same `PMF`** as `bbgSelectiveGame P d ℓ A b`. -/
theorem eval_lbdheReal_bbgSimDistinguisher (d : P.G₀.Desc) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (A : BBGSelectiveAdversary P d ℓ) (b : Bool) :
    ProbComp.eval (lbdheRealExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A b)) =
      bbgSelectiveGame P d ℓ A b := by
  unfold lbdheRealExperiment bbgSimDistinguisher bbgSelectiveGame bbgSelectiveExperiment
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  -- Move `A.target` to the outside past uniform `α` and `s`.
  conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun ⟨targetID, st₀⟩ => ?_)
  by_cases ht : bbgValidIDBool ℓ targetID = true
  · simp only [ht, ↓reduceIte]
    have htlen : targetID.length ≤ ℓ := (bbgValidIDBool_eq_true_iff.mp ht).1
    simp only [bbgTypedHIBE, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
      ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun α => ?_)
    -- Move `s` inside past `β', δ', γ`.
    rw [PMF.bind_comm]
    conv_lhs => arg 2; ext β'; rw [PMF.bind_comm]
    conv_lhs => arg 2; ext β'; arg 2; ext δ'; rw [PMF.bind_comm]
    have hinner : ∀ β' δ' γ,
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun s =>
          (ProbComp.eval ((ProbOracleComp.runState (A.choose st₀
            (bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID))
            (bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
              (bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID)
              β' δ' γ targetID)).run [])).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, log₁⟩ =>
            (ProbComp.eval ((ProbOracleComp.runState (A.guess st₁
              (bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d)
                ((s * α ^ (ℓ + 1)) • P.GT.generator d) β' δ' γ targetID
                (if b then m₁ else m₀)))
              (bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
                (bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID)
                β' δ' γ targetID)).run log₁)).bind fun ⟨b', _⟩ => PMF.pure b') =
        (ProbComp.eval ((ProbOracleComp.runState (A.choose st₀
            (bbgMPKOf P (bbgImplicitMSK P α β' δ' γ targetID)))
            (bbgRealKeyOracle P d ℓ (bbgImplicitMSK P α β' δ' γ targetID) targetID)).run [])).bind
          fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, log₁⟩ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
              (ProbComp.eval ((ProbOracleComp.runState (A.guess st₁ (bbgCiphertext P
                (bbgMPKOf P (bbgImplicitMSK P α β' δ' γ targetID)) targetID s
                (if b then m₁ else m₀)))
                (bbgRealKeyOracle P d ℓ (bbgImplicitMSK P α β' δ' γ targetID)
                  targetID)).run log₁)).bind fun ⟨b', _⟩ => PMF.pure b' := by
      intro β' δ' γ
      have hor : (fun ID log => ProbComp.eval (bbgSimKeyOracle P hℓ
            (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
            (bbgMPKOf P (bbgImplicitMSK P α β' δ' γ targetID)) β' δ' γ targetID ID log)) =
          (fun ID log => ProbComp.eval (bbgRealKeyOracle P d ℓ
            (bbgImplicitMSK P α β' δ' γ targetID) targetID ID log)) :=
        funext₂ fun ID log => eval_bbgSimKeyOracle_eq P hℓ α β' δ' γ targetID ID log
      simp only [bbgSimMPK_eq P hℓ α β' δ' γ targetID,
        bbgSimCT_eq P hℓ α _ β' δ' γ targetID htlen,
        ProbOracleComp.eval_runState, hor]
      rw [PMF.bind_comm]
    simp_rw [hinner]
    let eβ : ZMod (P.G₀.order d) ≃ ZMod (P.G₀.order d) := Equiv.addLeft (α ^ ℓ)
    let eδ : ZMod (P.G₀.order d) ≃ ZMod (P.G₀.order d) :=
      Equiv.subRight (∑ i : Fin ℓ, bbgPadID ℓ targetID i * α ^ (ℓ - i.val))
    let eγ : (Fin ℓ → ZMod (P.G₀.order d)) ≃ (Fin ℓ → ZMod (P.G₀.order d)) :=
      Equiv.addRight (fun i => α ^ (ℓ - i.val))
    have hreparam : ∀ β' δ' γ,
        bbgImplicitMSK P α β' δ' γ targetID = ⟨α, eβ β', eδ δ', eγ γ⟩ :=
      fun _ _ _ => rfl
    simp_rw [hreparam]
    let F (β δ : ZMod (P.G₀.order d)) (h : Fin ℓ → ZMod (P.G₀.order d)) : PMF Bool :=
      let msk : BBGMSK P d ℓ := ⟨α, β, δ, h⟩
      (ProbComp.eval ((ProbOracleComp.runState (A.choose st₀ (bbgMPKOf P msk))
          (bbgRealKeyOracle P d ℓ msk targetID)).run [])).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          (ProbComp.eval ((ProbOracleComp.runState (A.guess x.1.2 (bbgCiphertext P
              (bbgMPKOf P msk) targetID s (if b then x.1.1.2 else x.1.1.1)))
            (bbgRealKeyOracle P d ℓ msk targetID)).run x.2)).bind fun r => PMF.pure r.1
    change ((PMF.uniformOfFintype _).bind fun β' =>
        (PMF.uniformOfFintype _).bind fun δ' =>
          (PMF.uniformOfFintype _).bind fun γ => F (eβ β') (eδ δ') (eγ γ)) =
      ((PMF.uniformOfFintype _).bind fun β =>
        (PMF.uniformOfFintype _).bind fun δ =>
          (PMF.uniformOfFintype _).bind fun h => F β δ h)
    rw [PMF.uniformOfFintype_bind_equiv eβ
      (fun β => (PMF.uniformOfFintype _).bind fun δ' =>
        (PMF.uniformOfFintype _).bind fun γ => F β (eδ δ') (eγ γ))]
    refine congrArg _ (funext fun β => ?_)
    rw [PMF.uniformOfFintype_bind_equiv eδ
      (fun δ => (PMF.uniformOfFintype _).bind fun γ => F β δ (eγ γ))]
    refine congrArg _ (funext fun δ => ?_)
    exact PMF.uniformOfFintype_bind_equiv eγ (F β δ)
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-- **Perfect hiding in the random `ℓ`-BDHE world**: when `Z = z • g_T` is uniform, `Z + m_b` is
uniform in `G_T` independent of `b`, so `bbgSimDistinguisher ... false` and `... true` have the
exact same `PMF`. -/
theorem eval_lbdheRandom_bbgSimDistinguisher_eq (d : P.G₀.Desc) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (A : BBGSelectiveAdversary P d ℓ) :
    ProbComp.eval (lbdheRandomExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false)) =
      ProbComp.eval (lbdheRandomExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A true)) := by
  unfold lbdheRandomExperiment bbgSimDistinguisher
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg _ (funext fun α => congrArg _ (funext fun s => ?_))
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg _ (funext fun ⟨targetID, st₀⟩ => ?_)
  by_cases ht : bbgValidIDBool ℓ targetID = true
  · simp only [ht, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg _ (funext fun β' => ?_)
    rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg _ (funext fun δ' => ?_)
    rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg _ (funext fun γ => ?_)
    rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg _ (funext fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, log₁⟩ => ?_)
    simp only [bbgSimCT, Bool.false_eq_true, ↓reduceIte]
    have hshift : ∀ m : P.GT.Carrier d,
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun z =>
          (ProbComp.eval ((ProbOracleComp.runState (A.guess st₁ (s • P.G₁.generator d,
              (δ' + ∑ i : Fin ℓ, bbgPadID ℓ targetID i * γ i) • (s • P.G₁.generator d),
              z • P.GT.generator d +
                β' • P.pair d (lbdheY0Low P d ℓ α ⟨0, hℓ⟩) (s • P.G₁.generator d) + m))
            (bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
              (bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID)
              β' δ' γ targetID)).run log₁)).bind fun ⟨b', _⟩ => PMF.pure b') =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun z =>
          (ProbComp.eval ((ProbOracleComp.runState (A.guess st₁ (s • P.G₁.generator d,
              (δ' + ∑ i : Fin ℓ, bbgPadID ℓ targetID i * γ i) • (s • P.G₁.generator d),
              z • P.GT.generator d))
            (bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
              (bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID)
              β' δ' γ targetID)).run log₁)).bind fun ⟨b', _⟩ => PMF.pure b') := by
      intro m
      obtain ⟨c, hc⟩ := P.GT.toFamily.smul_generator_surjective d
        (β' • P.pair d (lbdheY0Low P d ℓ α ⟨0, hℓ⟩) (s • P.G₁.generator d) + m)
      let c₀ : ZMod (P.G₀.order d) := c
      have hc₀ : c₀ • P.GT.generator d =
          β' • P.pair d (lbdheY0Low P d ℓ α ⟨0, hℓ⟩) (s • P.G₁.generator d) + m := hc
      let G (z : ZMod (P.G₀.order d)) : PMF Bool :=
        (ProbComp.eval ((ProbOracleComp.runState (A.guess st₁ (s • P.G₁.generator d,
            (δ' + ∑ i : Fin ℓ, bbgPadID ℓ targetID i * γ i) • (s • P.G₁.generator d),
            z • P.GT.generator d))
          (bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
            (bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID)
            β' δ' γ targetID)).run log₁)).bind fun ⟨b', _⟩ => PMF.pure b'
      have heq : ∀ z : ZMod (P.G₀.order d),
          z • P.GT.generator d +
            β' • P.pair d (lbdheY0Low P d ℓ α ⟨0, hℓ⟩) (s • P.G₁.generator d) + m =
          (Equiv.addRight c₀ z) • P.GT.generator d := fun z => by
        rw [add_assoc, ← hc₀, ← add_smul]; rfl
      simp_rw [heq]
      exact PMF.uniformOfFintype_bind_equiv (Equiv.addRight c₀) G
    rw [hshift m₀, hshift m₁]
  · simp [ht]

/-- **Selective-ID IND-sID-CPA security of BBG '05 from asymmetric Decision `ℓ`-BDHE**
([BonehBoyenGoh2005], Theorem 3.1): exact concrete bound with **zero loss per challenge bit**. -/
theorem bbg_selective_ind_sID_cpa_of_lBDHE (d : P.G₀.Desc) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (A : BBGSelectiveAdversary P d ℓ) :
    bbgSelectiveAdv P d ℓ A ≤
      lbdheAdvantage P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false) +
        lbdheAdvantage P d ℓ (bbgSimDistinguisher P d ℓ hℓ A true) := by
  rw [bbgSelectiveAdv,
    ← eval_lbdheReal_bbgSimDistinguisher P d ℓ hℓ A false,
    ← eval_lbdheReal_bbgSimDistinguisher P d ℓ hℓ A true]
  calc Game.advantage
        (ProbComp.eval (lbdheRealExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false)))
        (ProbComp.eval (lbdheRealExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A true)))
      ≤ Game.advantage
          (ProbComp.eval (lbdheRealExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false)))
          (ProbComp.eval (lbdheRandomExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false))) +
        Game.advantage
          (ProbComp.eval (lbdheRandomExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false)))
          (ProbComp.eval (lbdheRealExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A true))) :=
        Game.advantage_triangle _ _ _
    _ = lbdheAdvantage P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false) +
        lbdheAdvantage P d ℓ (bbgSimDistinguisher P d ℓ hℓ A true) := by
        congr 1
        rw [eval_lbdheRandom_bbgSimDistinguisher_eq P d ℓ hℓ A, Game.advantage_comm]
        rfl

/-- Concrete family-level bound averaging over any setup distribution `setup n`. -/
theorem bbg_selective_family_adv_le (ℓ : ℕ) (hℓ : 0 < ℓ) (setup : ℕ → PMF P.G₀.Desc)
    (A : ℕ → (d : P.G₀.Desc) → BBGSelectiveAdversary P d ℓ) (n : ℕ) :
    Game.advantage (bbgSelectiveFamilyGame P ℓ setup A false n)
        (bbgSelectiveFamilyGame P ℓ setup A true n) ≤
      Game.advantage
          (lbdheRealGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A false) n)
          (lbdheRandomGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A false) n) +
        Game.advantage
          (lbdheRealGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A true) n)
          (lbdheRandomGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A true) n) := by
  have hreal (b : Bool) :
      bbgSelectiveFamilyGame P ℓ setup A b n =
        lbdheRealGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A b) n := by
    unfold bbgSelectiveFamilyGame lbdheRealGame bbgSimFamilyDistinguisher Game.withSetup
    exact congrArg _ (funext fun d => (eval_lbdheReal_bbgSimDistinguisher P d ℓ hℓ (A n d) b).symm)
  have hrand :
      lbdheRandomGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A false) n =
        lbdheRandomGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A true) n := by
    unfold lbdheRandomGame bbgSimFamilyDistinguisher Game.withSetup
    exact congrArg _ (funext fun d => eval_lbdheRandom_bbgSimDistinguisher_eq P d ℓ hℓ (A n d))
  rw [hreal false, hreal true]
  calc Game.advantage _ _
      ≤ Game.advantage
          (lbdheRealGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A false) n)
          (lbdheRandomGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A false) n) +
        Game.advantage
          (lbdheRandomGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A false) n)
          (lbdheRealGame P ℓ setup (bbgSimFamilyDistinguisher P ℓ hℓ A true) n) :=
        Game.advantage_triangle _ _ _
    _ = _ := by
        congr 1
        rw [hrand, Game.advantage_comm]

/-- **Asymptotic selective-ID IND-sID-CPA security**: under `DecisionLBDHE P ℓ setup`, every
selective adversary family whose two induced `ℓ`-BDHE distinguishers are PPT has negligible
selective-ID distinguishing advantage. -/
theorem bbg_selective_negligible_of_decisionLBDHE (ℓ : ℕ) (hℓ : 0 < ℓ)
    {setup : ℕ → PMF P.G₀.Desc} (hBDHE : DecisionLBDHE P ℓ setup)
    (A : ℕ → (d : P.G₀.Desc) → BBGSelectiveAdversary P d ℓ)
    (hPPT₀ : (bbgSimFamilyDistinguisher P ℓ hℓ A false).IsPPT)
    (hPPT₁ : (bbgSimFamilyDistinguisher P ℓ hℓ A true).IsPPT) :
    Negligible fun n =>
      Game.advantage (bbgSelectiveFamilyGame P ℓ setup A false n)
        (bbgSelectiveFamilyGame P ℓ setup A true n) :=
  negligible_of_le ((hBDHE _ hPPT₀).add (hBDHE _ hPPT₁))
    (bbg_selective_family_adv_le P ℓ hℓ setup A)

end LBDHE

/-! ### Non-vacuity witnesses over `ZMod 11` (`ℓ = 3`) -/

private def encUnit11 : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩

/-- The additive prime-order group `ZMod 11` with generator `1` and binary residue encoding. -/
private abbrev zmod11Group : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit11
  order _ := 11
  prime_order _ := by norm_num
  Carrier _ := ZMod 11
  generator _ := 1
  card_carrier _ := Nat.card_zmod 11
  generator_ne_zero _ := by decide
  encode _ x := encNat x.val
  encode_injective _ x y h := ZMod.val_injective _ (encNat.injective h)
  add p := encNat ((ofBits p.2.1 + ofBits p.2.2) % 11)
  add_encode _ _ _ := by simp only [ofBits_encNat, ZMod.val_add]
  smul p := encNat (p.2.1 * ofBits p.2.2 % 11)
  smul_encode _ _ _ := by
    simp only [ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.const 11
  computableInPolyTime_generator := ComputableInPolyTime.const _
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encUnit11)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id' (encIn := encPair encUnit11 (encPair encNat encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp

/-- Concrete self-pairing `(u, v) ↦ u * v` on `ZMod 11` for non-vacuity witnesses. -/
private noncomputable abbrev zmodSelfPairing : PairingGroupFamily where
  G₀ := zmod11Group
  G₁ := zmod11Group.self
  GT := zmod11Group.self
  pair _ := LinearMap.mul (ZMod 11) (ZMod 11)
  pair_generator _ := by simp
  pairEncoded p := encNat (ofBits p.2.1 * ofBits p.2.2 % 11)
  pairEncoded_encode _ _ _ := by simp [ZMod.val_mul]
  computableInPolyTime_pairEncoded := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encUnit11)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp

private noncomputable def sampleMSK11 : BBGMSK zmodSelfPairing () 3 :=
  ⟨2, 5, 9, ![3, 4, 6]⟩

/-- Non-vacuity witness 1: `bbg_correct_allDepths` holds at `ℓ = 3`, and decryption succeeds at
depths `0, 1, 2, 3` (`[]`, `[2]`, `[2, 5]`, `[2, 5, 7]`). -/
example : (bbgTypedHIBE zmodSelfPairing () 3).Correct (fun ID => ID.length ≤ 3) :=
  bbg_correct_allDepths zmodSelfPairing () 3

example (r s m : ZMod 11) :
    bbgDecrypt zmodSelfPairing (bbgSecretKey zmodSelfPairing sampleMSK11 [] r)
        (bbgCiphertext zmodSelfPairing (bbgMPKOf zmodSelfPairing sampleMSK11) [] s m) = m ∧
      bbgDecrypt zmodSelfPairing (bbgSecretKey zmodSelfPairing sampleMSK11 [2] r)
        (bbgCiphertext zmodSelfPairing (bbgMPKOf zmodSelfPairing sampleMSK11) [2] s m) = m ∧
      bbgDecrypt zmodSelfPairing (bbgSecretKey zmodSelfPairing sampleMSK11 [2, 5] r)
        (bbgCiphertext zmodSelfPairing (bbgMPKOf zmodSelfPairing sampleMSK11) [2, 5] s m) = m ∧
      bbgDecrypt zmodSelfPairing (bbgSecretKey zmodSelfPairing sampleMSK11 [2, 5, 7] r)
        (bbgCiphertext zmodSelfPairing (bbgMPKOf zmodSelfPairing sampleMSK11) [2, 5, 7] s m) =
          m :=
  ⟨bbgDecrypt_ciphertext_allDepths zmodSelfPairing sampleMSK11 [] (by decide) r s m,
    bbgDecrypt_ciphertext_allDepths zmodSelfPairing sampleMSK11 [2] (by decide) r s m,
    bbgDecrypt_ciphertext_allDepths zmodSelfPairing sampleMSK11 [2, 5] (by decide) r s m,
    bbgDecrypt_ciphertext_allDepths zmodSelfPairing sampleMSK11 [2, 5, 7] (by decide) r s m⟩

/-- Non-vacuity witness 2: concrete `bbg_delegateDet_eq_secretKey` from `ID = [2, 5]` to
`[2, 5, 7]` (`idNext = 7`), plus decryption of a depth-3 ciphertext using the delegated key. -/
example (r t s m : ZMod 11) :
    let mpk := bbgMPKOf zmodSelfPairing sampleMSK11
    let sk₂ := bbgSecretKey zmodSelfPairing sampleMSK11 [2, 5] r
    let sk₃ := bbgDelegateDet zmodSelfPairing mpk [2, 5] sk₂ 7 t
    sk₃ = bbgSecretKey zmodSelfPairing sampleMSK11 [2, 5, 7] (r + t) ∧
      bbgDecrypt zmodSelfPairing sk₃ (bbgCiphertext zmodSelfPairing mpk [2, 5, 7] s m) = m := by
  dsimp only
  have hdel := bbg_delegateDet_eq_secretKey zmodSelfPairing sampleMSK11 [2, 5] (by decide) r 7 t
  exact ⟨hdel, hdel ▸ bbgDecrypt_ciphertext_allDepths zmodSelfPairing sampleMSK11 [2, 5, 7]
    (by decide) (r + t) s m⟩

example : (bbgTypedHIBE zmodSelfPairing () 3).DelegateCorrect (BBGValidID 3) :=
  bbg_delegate_correct_validID zmodSelfPairing () 3

/-- Non-vacuity witness 3: concrete simulation check on non-prefix `ID = [2, 5]` against target
`ID* = [2, 3]` (all nonzero in `ZMod 11`), where the first differing index is `j = 1`. -/
example :
    BBGValidID (q := 11) 3 [2, 5] ∧
      BBGValidID (q := 11) 3 [2, 3] ∧
      ¬ (([2, 5] : List (ZMod 11)) <+: [2, 3]) ∧
      bbgFirstDiffIdx ([2, 5] : List (ZMod 11)) [2, 3] = some 1 := by
  refine ⟨bbgValidIDBool_eq_true_iff.mp (by decide), bbgValidIDBool_eq_true_iff.mp (by decide),
    by decide, by decide⟩

example (α β' δ' r' : ZMod 11) (γ : Fin 3 → ZMod 11) :
    let hℓ : 0 < 3 := by decide
    let y₀L := lbdheY0Low zmodSelfPairing () 3 α
    let y₀H := lbdheY0High zmodSelfPairing () 3 α
    let y₁L := lbdheY1Low zmodSelfPairing () 3 α
    let mpk := bbgSimMPK zmodSelfPairing hℓ y₀L y₁L β' δ' γ [2, 3]
    bbgSimKey zmodSelfPairing hℓ y₀L y₀H mpk β' δ' γ [2, 3] [2, 5] r' =
      bbgSecretKey zmodSelfPairing (bbgImplicitMSK zmodSelfPairing α β' δ' γ [2, 3]) [2, 5]
        (r' - (5 - 3)⁻¹ * α ^ 2) := by
  have hmpk := bbgSimMPK_eq zmodSelfPairing (d := ()) (ℓ := 3) (by decide) α β' δ' γ [2, 3]
  have hkey := bbgSimKeyAt_eq zmodSelfPairing (d := ()) (ℓ := 3) (by decide) α β' δ' γ [2, 3]
    [2, 5] (by decide) 1 (by decide) (by decide) r'
  simpa [bbgSimKey, show bbgFirstDiffIdx ([2, 5] : List (ZMod 11)) [2, 3] = some 1 by decide,
    hmpk] using hkey

/-- A concrete selective adversary over `zmodSelfPairing` (`ℓ = 3`) committing to `ID* = [2, 3]`,
querying the non-prefix identity `ID = [2, 5]`, and challenging on `(1, 2)`. -/
private noncomputable def sampleAdv11 : BBGSelectiveAdversary zmodSelfPairing () 3 where
  TargetState := Unit
  GuessState := Unit
  target := pure ([2, 3], ())
  choose _ _ := do
    let _ ← ProbOracleComp.query ([2, 5] : List (ZMod 11))
    return ((1, 2), ())
  guess _ _ := pure false

example :
    bbgSelectiveAdv zmodSelfPairing () 3 sampleAdv11 ≤
      lbdheAdvantage zmodSelfPairing () 3
          (bbgSimDistinguisher zmodSelfPairing () 3 (by decide) sampleAdv11 false) +
        lbdheAdvantage zmodSelfPairing () 3
          (bbgSimDistinguisher zmodSelfPairing () 3 (by decide) sampleAdv11 true) :=
  bbg_selective_ind_sID_cpa_of_lBDHE zmodSelfPairing () 3 (by decide) sampleAdv11

/-- Witness for the soundness guard: `[2, 3, 0]` is not a prefix of `[2, 3]`, is rejected by
`BBGValidID`, and would decrypt `[2, 3]` ciphertexts if permitted. -/
example (r s m : ZMod 11) :
    ¬ BBGValidID (q := 11) 3 [2, 3, 0] ∧
      ¬ (([2, 3, 0] : List (ZMod 11)) <+: [2, 3]) ∧
      bbgDecrypt zmodSelfPairing (bbgSecretKey zmodSelfPairing sampleMSK11 [2, 3, 0] r)
        (bbgCiphertext zmodSelfPairing (bbgMPKOf zmodSelfPairing sampleMSK11) [2, 3] s m) = m :=
  ⟨fun h => h.2 0 (by simp) rfl,
    bbg_zero_component_collision zmodSelfPairing sampleMSK11 [2, 3] r s m⟩

end PaperLib.InformationTheory.Cryptography.IdentityBasedEncryption.BBGHIBE
