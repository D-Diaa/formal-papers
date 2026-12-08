/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.GMWOuterFacts
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTComposition
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTSimPPT

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Negligible.Dyadic
import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTPrimitives
import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTSecurity

/-!
# Asymptotic Plain-Model DDH-GMW: `ProtocolFamily.SemiHonestSecure` and Non-Vacuity

This module connects plain-model DDH-GMW to the asymptotic notion
`Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestSecure`:

1. **Protocol families and encodings** (`gmwDDHOTProbFamily`, `gmwDDHOTProbRandomizedFamily`,
   `gmwDDHOTProbEncoding`, `gmwDDHOTProbRandomizedEncoding`): for a fixed Boolean circuit `C`, the
   `otSpec Bool`-hybrid GMW protocol with every bit transfer realized by the fair-coin DDH
   oblivious transfer over a `PrimeOrderGroupFamily` (`plainDDHOTFamily`), with the natural word
   encoding of views (`plainDDHOTEncoding`).
2. **Certified efficiency**: the composed simulator families are uniform strict PPT
   (`isPPT_gmwDDHOTProbSimFamily`, `isPPT_gmwDDHOTProbRandomizedSimFamily`).
3. **Headline theorems** (`semiHonestSecure_gmwDDHOTProb`,
   `semiHonestSecure_gmwDDHOTProbRandomized`): under `F.DDH setup`, the families are
   `SemiHonestSecure` against every static (resp. proper) coalition, with the single uniform-hop
   DDH reductions of every PPT environment certified PPT (`isPPT_plainDDHOTDDHRoundEnv`), so no
   per-round `IsPPT` hypothesis is assumed. Sender-only coalitions are secure with no hardness
   assumption (`semiHonestSecure_gmwDDHOTProb_of_receiverRounds_empty`).
4. **Concrete bounds and setup-averaged corollaries** (`advantage_realGame_idealGame_*_le`,
   `negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`, …).
5. **Non-vacuity witnesses** on the order-`11` Schnorr subgroup of `(ZMod 23)ˣ`
   (`Cslib.Crypto.schnorrGroups`) and the 2-party AND / AND-with-coin circuits: the
   receiver-corrupted coalition `{1}` has `9` DDH-dependent rounds, a concrete PPT environment and
   its reductions are certified PPT, and the full chain to `SemiHonestSecure` is instantiated.

## Scope

`SemiHonestSecure` is the upstream two-stage stand-alone notion (uniform environments choosing the
inputs after the public group description; see `CslibFrontier/Crypto/Protocols/MPC/Asymptotic.lean`
for its differences from Goldreich's Definition 7.5.1). The DDH transfer is the checked
per-branch-coin variant of Boneh–Shoup's Figure 23.17. Randomized circuits are covered for proper
coalitions only, as in the hybrid-model theorem.

## References

* O. Goldreich, S. Micali, and A. Wigderson, *How to Play Any Mental Game*, STOC '87, ACM, 1987,
  pp. 218–229.
* M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*, SODA '01, SIAM, 2001,
  pp. 448–457.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, 2023,
  Section 23.5.7 (Figure 23.17, Theorem 23.7).
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press, 2004, Chapters 7.3 and 7.5.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Circuits
open scoped NNReal

section SenderOnly

variable (F : PrimeOrderGroupFamily)

/-- **Milestone C2 (deterministic, unconditional sender-only asymptotic corollary)**: whenever
`receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅`, the setup-averaged distinguishing advantage
is negligible for every setup law and every (unbounded) distinguisher family, with no DDH
assumption. -/
theorem negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty (setup : ℕ → PMF F.Desc)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hno : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbProtocol F nSec d m n k C) I) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) :=
  negligible_advantage_gmwDDHOTProb F setup m n k C I x D fun j hj => by simp [hno] at hj

/-- **Milestone C2 (randomized, unconditional zero-receiver-round bound)** for every proper
coalition `I ≠ Finset.univ`: whenever
`receiverOracleRounds I (gmwOT12RandomizedSchedule m coins n k C) = ∅`, the distinguishing
advantage is at most `senderRounds.card * (2 / 2 ^ nSec)`. -/
theorem advantage_gmwDDHOTProbRandomized_of_receiverRounds_empty (setup : ℕ → PMF F.Desc)
    (nSec m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (hno : receiverOracleRounds I (gmwOT12RandomizedSchedule m coins n k C) = ∅)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C) I) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) ≤
      ((senderOracleRounds I (gmwOT12RandomizedSchedule m coins n k C)).card : ℝ≥0) *
        (2 / 2 ^ nSec) := by
  simpa [hno] using advantage_gmwDDHOTProbRandomized_le F setup nSec m coins n k C hI x D

/-- **Milestone C2 (randomized, unconditional sender-only asymptotic corollary)** for every proper
coalition `I ≠ Finset.univ` with
`receiverOracleRounds I (gmwOT12RandomizedSchedule m coins n k C) = ∅`. -/
theorem negligible_advantage_gmwDDHOTProbRandomized_of_receiverRounds_empty
    (setup : ℕ → PMF F.Desc) (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (hno : receiverOracleRounds I (gmwOT12RandomizedSchedule m coins n k C) = ∅)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C) I) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) :=
  negligible_advantage_gmwDDHOTProbRandomized F setup m coins n k C hI x D fun j hj => by
    simp [hno] at hj

end SenderOnly

/-! ### DDH-GMW as Protocol Families -/

section Family

variable (F : PrimeOrderGroupFamily)

/-- **Deterministic plain-model fair-coin DDH-GMW protocol family** for a fixed Boolean circuit `C`:
`plainDDHOTFamily` of the `otSpec Bool`-hybrid GMW protocol `gmwOT12Protocol m n k C`, with every
bit transfer realized by `bitDDHOTProtocol F nSec d` (the same plain-model protocol as
`gmwDDHOTProbProtocol F nSec d m n k C`, composed in one step instead of two). -/
noncomputable abbrev gmwDDHOTProbFamily (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) : ProtocolFamily m :=
  plainDDHOTFamily F (gmwOT12Protocol m n k C)
    (Functionality.ofDeterministic (circuitFunctionality m n k C))

/-- The composed simulator family of `gmwDDHOTProbFamily` at the coalition `I`. -/
noncomputable abbrev gmwDDHOTProbSimFamily (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :
    SimulatorFamily (gmwDDHOTProbFamily F m n k C) I :=
  plainDDHOTSim F _ _ (gmwOT12Sim m n k C I)

/-- **Randomized plain-model fair-coin DDH-GMW protocol family** for a fixed randomized Boolean
circuit `C`: `plainDDHOTFamily` of `gmwOT12RandomizedProtocol m coins n k C`. -/
noncomputable abbrev gmwDDHOTProbRandomizedFamily (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) : ProtocolFamily m :=
  plainDDHOTFamily F (gmwOT12RandomizedProtocol m coins n k C)
    (randomizedCircuitFunctionality m coins n k C)

/-- The composed simulator family of `gmwDDHOTProbRandomizedFamily` at the coalition `I`. -/
noncomputable abbrev gmwDDHOTProbRandomizedSimFamily (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m)) :
    SimulatorFamily (gmwDDHOTProbRandomizedFamily F m coins n k C) I :=
  plainDDHOTSim F _ _ (gmwOT12RandomizedSim m coins n k C I)

/-- The machine encoding of `gmwDDHOTProbFamily`: `plainDDHOTEncoding` with the finite outer
encodings `gmwOT12OuterEncoding`. -/
noncomputable abbrev gmwDDHOTProbEncoding (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) : (gmwDDHOTProbFamily F m n k C).Encoding :=
  plainDDHOTEncoding F _ _ (gmwOT12OuterEncoding m n k C)

/-- The machine encoding of `gmwDDHOTProbRandomizedFamily`. -/
noncomputable abbrev gmwDDHOTProbRandomizedEncoding (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    (gmwDDHOTProbRandomizedFamily F m coins n k C).Encoding :=
  plainDDHOTEncoding F _ _ (gmwOT12RandomizedOuterEncoding m coins n k C)

/-- **The DDH-GMW simulator family is uniform strict PPT**, for every static coalition `I`. -/
theorem isPPT_gmwDDHOTProbSimFamily (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :
    (gmwDDHOTProbSimFamily F m n k C I).IsPPT (gmwDDHOTProbEncoding F m n k C) :=
  isPPT_plainDDHOTSim F _ _ _ (gmwOT12Sim m n k C I) (isDyadicPMF_gmwOT12Sim m n k C I)
    (isPPTOn_bitDDHOTSim F)

/-- **The randomized DDH-GMW simulator family is uniform strict PPT**, for every static
coalition `I`. -/
theorem isPPT_gmwDDHOTProbRandomizedSimFamily (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m)) :
    (gmwDDHOTProbRandomizedSimFamily F m coins n k C I).IsPPT
      (gmwDDHOTProbRandomizedEncoding F m coins n k C) :=
  isPPT_plainDDHOTSim F _ _ _ (gmwOT12RandomizedSim m coins n k C I)
    (isDyadicPMF_gmwOT12RandomizedSim m n k coins C I) (isPPTOn_bitDDHOTSim F)

/-- **Deterministic DDH-GMW, any-environment concrete bound**: for every static coalition `I`,
every setup law and **every** environment `Z`, the advantage between the real game and the ideal
game with `gmwDDHOTProbSimFamily` is at most the per-receiver-round DDH advantages of the single
reductions `F.roundEnvToDDHDistinguisher (plainDDHOTRoundEnv … Z j)` plus the statistical terms. -/
theorem advantage_realGame_idealGame_gmwDDHOTProb_le (setup : ℕ → PMF F.Desc) (m n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (Z : Environment (gmwDDHOTProbFamily F m n k C) I) (nSec : ℕ) :
    Game.advantage ((gmwDDHOTProbFamily F m n k C).realGame setup I Z nSec)
        ((gmwDDHOTProbFamily F m n k C).idealGame setup I (gmwDDHOTProbSimFamily F m n k C I) Z
          nSec) ≤
      (∑ j ∈ receiverOracleRounds I (gmwOT12Schedule m n k C),
        ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher
          (plainDDHOTDDHRoundEnv F _ _ I Z j)) nSec) +
        ((senderOracleRounds I (gmwOT12Schedule m n k C)).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I (gmwOT12Schedule m n k C)).card : ℝ≥0) * (14 / 2 ^ nSec) :=
  advantage_realGame_idealGame_plainDDHOT_le F _ _ setup I (gmwOT12Sim m n k C)
    (perfectSemiHonestPrivate_gmwOT12 m n k C I) Z nSec

/-- **Plain-model DDH-GMW is semi-honest secure (deterministic circuits).** Under `F.DDH setup`,
the fixed-circuit plain-model fair-coin DDH-GMW family `gmwDDHOTProbFamily F m n k C` satisfies
`ProtocolFamily.SemiHonestSecure` against every static coalition `I`, for its natural encoding
`gmwDDHOTProbEncoding F m n k C`: the composed simulator family is certified uniform strict PPT
(`isPPT_gmwDDHOTProbSimFamily`) and every PPT environment's single uniform-hop DDH reductions are
certified uniform strict PPT (`isPPT_plainDDHOTDDHRoundEnv`), so no efficiency hypothesis is
assumed. -/
theorem semiHonestSecure_gmwDDHOTProb {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :
    (gmwDDHOTProbFamily F m n k C).SemiHonestSecure setup I (gmwDDHOTProbEncoding F m n k C) :=
  semiHonestSecure_plainDDHOT F _ _ _ hDDH I (gmwOT12Sim m n k C)
    (perfectSemiHonestPrivate_gmwOT12 m n k C I) (isDyadicPMF_gmwOT12Sim m n k C I)
    (isDyadicPMF_gmwOT12_sampleCoins m n k C)

/-- **Certified PPT reductions for DDH-GMW**: for every PPT environment `Z`, the single uniform-hop
DDH reduction of every hybrid hop is uniform strict PPT. -/
theorem isPPT_gmwDDHOTProbRoundEnv (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (Z : Environment (gmwDDHOTProbFamily F m n k C) I)
    (hZ : Z.IsPPT (gmwDDHOTProbEncoding F m n k C)) (j : ℕ) :
    (F.roundEnvToDDHDistinguisher (plainDDHOTDDHRoundEnv F _ _ I Z j)).IsPPT :=
  isPPT_plainDDHOTDDHRoundEnv F _ _ _ (isDyadicPMF_gmwOT12_sampleCoins m n k C) I Z hZ j

/-- **Deterministic DDH-GMW, negligible advantage of every PPT environment** against the composed
simulator family `gmwDDHOTProbSimFamily`, under `F.DDH setup`. -/
theorem negligible_advantage_realGame_idealGame_gmwDDHOTProb {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (Z : Environment (gmwDDHOTProbFamily F m n k C) I)
    (hZ : Z.IsPPT (gmwDDHOTProbEncoding F m n k C)) :
    Negligible fun nSec => Game.advantage ((gmwDDHOTProbFamily F m n k C).realGame setup I Z nSec)
      ((gmwDDHOTProbFamily F m n k C).idealGame setup I (gmwDDHOTProbSimFamily F m n k C I) Z
        nSec) :=
  negligible_advantage_plainDDHOT F _ _ hDDH I (gmwOT12Sim m n k C)
    (perfectSemiHonestPrivate_gmwOT12 m n k C I) Z fun j _ =>
      isPPT_gmwDDHOTProbRoundEnv F m n k C I Z hZ j

/-- **Deterministic DDH-GMW, sender-only `SemiHonestSecure` without hardness**: whenever
`receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅`, `gmwDDHOTProbFamily F m n k C` is
semi-honest secure against `I` for every setup law, with no DDH assumption. -/
theorem semiHonestSecure_gmwDDHOTProb_of_receiverRounds_empty (setup : ℕ → PMF F.Desc)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hno : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅) :
    (gmwDDHOTProbFamily F m n k C).SemiHonestSecure setup I (gmwDDHOTProbEncoding F m n k C) :=
  semiHonestSecure_plainDDHOT_of_receiverRounds_empty F _ _ setup I (gmwOT12Sim m n k C)
    (perfectSemiHonestPrivate_gmwOT12 m n k C I) hno _ (isPPT_gmwDDHOTProbSimFamily F m n k C I)

/-- **Randomized DDH-GMW, any-environment concrete bound** for every proper coalition
`I ≠ Finset.univ`. -/
theorem advantage_realGame_idealGame_gmwDDHOTProbRandomized_le (setup : ℕ → PMF F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (Z : Environment (gmwDDHOTProbRandomizedFamily F m coins n k C) I) (nSec : ℕ) :
    Game.advantage ((gmwDDHOTProbRandomizedFamily F m coins n k C).realGame setup I Z nSec)
        ((gmwDDHOTProbRandomizedFamily F m coins n k C).idealGame setup I
          (gmwDDHOTProbRandomizedSimFamily F m coins n k C I) Z nSec) ≤
      (∑ j ∈ receiverOracleRounds I (gmwOT12RandomizedSchedule m coins n k C),
        ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher
          (plainDDHOTDDHRoundEnv F _ _ I Z j)) nSec) +
        ((senderOracleRounds I (gmwOT12RandomizedSchedule m coins n k C)).card : ℝ≥0) *
          (2 / 2 ^ nSec) +
        ((receiverOracleRounds I (gmwOT12RandomizedSchedule m coins n k C)).card : ℝ≥0) *
          (14 / 2 ^ nSec) :=
  advantage_realGame_idealGame_plainDDHOT_le F _ _ setup I (gmwOT12RandomizedSim m coins n k C)
    (perfectSemiHonestPrivateProper_gmwOT12Randomized m coins n k C I hI) Z nSec

/-- **Plain-model DDH-GMW is semi-honest secure (randomized circuits).** Under `F.DDH setup`,
`gmwDDHOTProbRandomizedFamily F m coins n k C` satisfies `ProtocolFamily.SemiHonestSecure`
against every proper static coalition `I ≠ Finset.univ`, for its natural encoding, with certified
uniform strict-PPT simulators and reductions. -/
theorem semiHonestSecure_gmwDDHOTProbRandomized {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) :
    (gmwDDHOTProbRandomizedFamily F m coins n k C).SemiHonestSecure setup I
      (gmwDDHOTProbRandomizedEncoding F m coins n k C) :=
  semiHonestSecure_plainDDHOT F _ _ _ hDDH I (gmwOT12RandomizedSim m coins n k C)
    (perfectSemiHonestPrivateProper_gmwOT12Randomized m coins n k C I hI)
    (isDyadicPMF_gmwOT12RandomizedSim m n k coins C I)
    (isDyadicPMF_gmwOT12Randomized_sampleCoins m n k coins C)

end Family

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete 2-party Boolean AND circuit (`m = 2, n = 1, k = 1`). -/
private def andCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input j⟩
  outputs := fun _ => Wire.gate 0

/-- Concrete randomized 2-party circuit (`m = 2, coins = 1, n = 1, k = 1`): both parties receive
`x 0 0 && r` for the shared uniform coin `r`. -/
private def andCoinCircuit : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input (if j.val = 0 then 0 else 2)⟩
  outputs := fun _ => Wire.gate 0

/-- The order-`11` Schnorr subgroup of `(ZMod 23)ˣ` generated by `2`. -/
private noncomputable def schnorrDesc23 : schnorrGroups.Desc := ⟨(23, 11, 2), {
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide }⟩

/-- A concrete environment against the receiver-corrupted coalition `{1}` of the deterministic
DDH-GMW family on `schnorrGroups` and the AND circuit: it fixes both inputs to `true` and guesses
`true`. -/
private noncomputable def constEnvAnd :
    Environment (gmwDDHOTProbFamily schnorrGroups 2 1 1 andCircuit) {1} where
  choose _ _ := pure ⟨fun _ _ => true, []⟩
  guess _ _ _ _ := pure true

private theorem isPPT_constEnvAnd :
    constEnvAnd.IsPPT (gmwDDHOTProbEncoding schnorrGroups 2 1 1 andCircuit) :=
  ⟨(Turing.MultiTapeTM.ComputableInPolyTime.const
      (((fun _ _ => true), []) : ((i : Fin 2) → BitString 1) × List Bool)).isPPTOn.congr
      fun _ => by simp [constEnvAnd]; rfl,
    (Turing.MultiTapeTM.ComputableInPolyTime.const true).isPPTOn.congr fun _ => rfl⟩

private theorem receiverOracleRounds_andCircuit_sender :
    receiverOracleRounds ({0} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 andCircuit) = ∅ := by
  decide

private theorem senderOracleRounds_andCircuit_card :
    (senderOracleRounds ({0} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 andCircuit)).card = 9 := by
  decide

private theorem receiverOracleRounds_andCircuit_receiver_card :
    (receiverOracleRounds ({1} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 andCircuit)).card = 9 := by
  decide

private theorem receiverOracleRounds_andCoinCircuit_sender :
    receiverOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12RandomizedSchedule 2 1 1 1 andCoinCircuit) = ∅ := by
  decide

private theorem senderOracleRounds_andCoinCircuit_card :
    (senderOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12RandomizedSchedule 2 1 1 1 andCoinCircuit)).card = 27 := by
  decide

/-- **Milestone C2 non-vacuity on `schnorrGroups` (deterministic)**: for the 2-party AND circuit
and the deterministic setup law at the order-`11` Schnorr group, the sender-corrupted coalition
`{0}` has no receiver round (so the per-round `IsPPT` hypothesis holds vacuously), the
unconditional bound is `9 * (2 / 2 ^ nSec)` for every distinguisher family, the advantage is
negligible both unconditionally and through `negligible_advantage_gmwDDHOTProb_of_ddh`, while the
receiver-corrupted coalition `{1}` has `9` genuinely DDH-dependent rounds. -/
example :
    receiverOracleRounds ({0} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 andCircuit) = ∅ ∧
    (receiverOracleRounds ({1} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 andCircuit)).card = 9 ∧
    ∀ (x : (nSec : ℕ) → schnorrGroups.Desc → (i : Fin 2) → BitString 1)
      (D : (nSec : ℕ) → (d : schnorrGroups.Desc) →
        ProtocolDistinguisher (gmwDDHOTProbProtocol schnorrGroups nSec d 2 1 1 andCircuit) {0}),
      (∀ j ∈ receiverOracleRounds ({0} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 andCircuit),
        PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
          (schnorrGroups.roundEnvToDDHDistinguisher
            (gmwDDHOTProbRoundEnv schnorrGroups 2 1 1 andCircuit {0} x D j))) ∧
      (∀ nSec, setupSemiHonestAdvantage (PMF.pure schnorrDesc23)
          (fun d => gmwDDHOTProbProtocol schnorrGroups nSec d 2 1 1 andCircuit)
          (fun _ => noOracleWorld)
          (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 andCircuit)) {0}
          (fun d => gmwDDHOTProbSim schnorrGroups nSec d 2 1 1 andCircuit {0}) (x nSec) (D nSec) ≤
        9 * (2 / 2 ^ nSec)) ∧
      (Negligible fun nSec => setupSemiHonestAdvantage (PMF.pure schnorrDesc23)
          (fun d => gmwDDHOTProbProtocol schnorrGroups nSec d 2 1 1 andCircuit)
          (fun _ => noOracleWorld)
          (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 andCircuit)) {0}
          (fun d => gmwDDHOTProbSim schnorrGroups nSec d 2 1 1 andCircuit {0}) (x nSec)
          (D nSec)) := by
  refine ⟨receiverOracleRounds_andCircuit_sender, receiverOracleRounds_andCircuit_receiver_card,
    fun x D => ⟨fun j hj => by simp [receiverOracleRounds_andCircuit_sender] at hj, fun nSec => ?_,
      negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty schnorrGroups
        (fun _ => PMF.pure schnorrDesc23) 2 1 1 andCircuit {0}
        receiverOracleRounds_andCircuit_sender x D⟩⟩
  have h := advantage_gmwDDHOTProb_of_receiverRounds_empty schnorrGroups
    (fun _ => PMF.pure schnorrDesc23) nSec 2 1 1 andCircuit {0}
    receiverOracleRounds_andCircuit_sender x D
  rwa [senderOracleRounds_andCircuit_card, Nat.cast_ofNat] at h

/-- **Randomized GMW non-vacuity**: for the randomized 2-party circuit `x 0 0 && r`, the
`otSpec Bool`-hybrid and group-OT-hybrid protocols are perfectly private against every proper
coalition, and on `schnorrGroups` the sender-corrupted coalition `{0} ≠ Finset.univ` has no
receiver round, giving the unconditional bound `27 * (2 / 2 ^ nSec)` and a negligible advantage. -/
example :
    PerfectSemiHonestPrivateProper (gmwOT12RandomizedProtocol 2 1 1 1 andCoinCircuit)
        (otWorld Bool) (randomizedCircuitFunctionality 2 1 1 1 andCoinCircuit)
        (gmwOT12RandomizedSim 2 1 1 1 andCoinCircuit) ∧
    PerfectSemiHonestPrivateProper
        (gmwGroupOTRandomizedProtocol (1 : ZMod 5) 2 1 1 1 andCoinCircuit) (otWorld (ZMod 5))
        (randomizedCircuitFunctionality 2 1 1 1 andCoinCircuit)
        (gmwGroupOTRandomizedSim (1 : ZMod 5) 2 1 1 1 andCoinCircuit) ∧
    receiverOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12RandomizedSchedule 2 1 1 1 andCoinCircuit) = ∅ ∧
    ∀ (x : (nSec : ℕ) → schnorrGroups.Desc → (i : Fin 2) → BitString 1)
      (D : (nSec : ℕ) → (d : schnorrGroups.Desc) → ProtocolDistinguisher
        (gmwDDHOTProbRandomizedProtocol schnorrGroups nSec d 2 1 1 1 andCoinCircuit) {0}),
      (∀ nSec, setupSemiHonestAdvantage (PMF.pure schnorrDesc23)
          (fun d => gmwDDHOTProbRandomizedProtocol schnorrGroups nSec d 2 1 1 1 andCoinCircuit)
          (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality 2 1 1 1 andCoinCircuit)
          {0} (fun d => gmwDDHOTProbRandomizedSim schnorrGroups nSec d 2 1 1 1 andCoinCircuit {0})
          (x nSec) (D nSec) ≤ 27 * (2 / 2 ^ nSec)) ∧
      (Negligible fun nSec => setupSemiHonestAdvantage (PMF.pure schnorrDesc23)
          (fun d => gmwDDHOTProbRandomizedProtocol schnorrGroups nSec d 2 1 1 1 andCoinCircuit)
          (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality 2 1 1 1 andCoinCircuit)
          {0} (fun d => gmwDDHOTProbRandomizedSim schnorrGroups nSec d 2 1 1 1 andCoinCircuit {0})
          (x nSec) (D nSec)) := by
  have hI : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hg : (1 : ZMod 5) ≠ 0 := by decide
  refine ⟨perfectSemiHonestPrivateProper_gmwOT12Randomized 2 1 1 1 andCoinCircuit,
    perfectSemiHonestPrivateProper_gmwGroupOTRandomized hg 2 1 1 1 andCoinCircuit,
    receiverOracleRounds_andCoinCircuit_sender, fun x D => ⟨fun nSec => ?_,
      negligible_advantage_gmwDDHOTProbRandomized_of_receiverRounds_empty schnorrGroups
        (fun _ => PMF.pure schnorrDesc23) 2 1 1 1 andCoinCircuit hI
        receiverOracleRounds_andCoinCircuit_sender x D⟩⟩
  have h := advantage_gmwDDHOTProbRandomized_of_receiverRounds_empty schnorrGroups
    (fun _ => PMF.pure schnorrDesc23) nSec 2 1 1 1 andCoinCircuit hI
    receiverOracleRounds_andCoinCircuit_sender x D
  rwa [senderOracleRounds_andCoinCircuit_card, Nat.cast_ofNat] at h

/-- **Full-chain `SemiHonestSecure` non-vacuity on `schnorrGroups`** for the 2-party AND circuit:
the receiver-corrupted coalition `{1}` has `9` genuinely DDH-dependent rounds; the composed
simulator family and the concrete environment `constEnvAnd` are PPT, so are all its single-hop DDH
reductions; under `schnorrGroups.DDH setup` the family is `SemiHonestSecure` at `{1}` and
`constEnvAnd` has negligible advantage; at the sender-corrupted coalition `{0}` the family is
`SemiHonestSecure` for every setup law with no hardness assumption; and the randomized family on
the AND-with-coin circuit is `SemiHonestSecure` at `{1} ≠ Finset.univ` under DDH. -/
example :
    (receiverOracleRounds ({1} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 andCircuit)).card = 9 ∧
    (gmwDDHOTProbSimFamily schnorrGroups 2 1 1 andCircuit {1}).IsPPT
      (gmwDDHOTProbEncoding schnorrGroups 2 1 1 andCircuit) ∧
    constEnvAnd.IsPPT (gmwDDHOTProbEncoding schnorrGroups 2 1 1 andCircuit) ∧
    (∀ j, (schnorrGroups.roundEnvToDDHDistinguisher
      (plainDDHOTDDHRoundEnv schnorrGroups _ _ {1} constEnvAnd j)).IsPPT) ∧
    (∀ setup, (gmwDDHOTProbFamily schnorrGroups 2 1 1 andCircuit).SemiHonestSecure setup {0}
      (gmwDDHOTProbEncoding schnorrGroups 2 1 1 andCircuit)) ∧
    (∀ setup, schnorrGroups.DDH setup →
      (gmwDDHOTProbFamily schnorrGroups 2 1 1 andCircuit).SemiHonestSecure setup {1}
        (gmwDDHOTProbEncoding schnorrGroups 2 1 1 andCircuit) ∧
      (Negligible fun n => Game.advantage
        ((gmwDDHOTProbFamily schnorrGroups 2 1 1 andCircuit).realGame setup {1} constEnvAnd n)
        ((gmwDDHOTProbFamily schnorrGroups 2 1 1 andCircuit).idealGame setup {1}
          (gmwDDHOTProbSimFamily schnorrGroups 2 1 1 andCircuit {1}) constEnvAnd n)) ∧
      (gmwDDHOTProbRandomizedFamily schnorrGroups 2 1 1 1 andCoinCircuit).SemiHonestSecure setup
        {1} (gmwDDHOTProbRandomizedEncoding schnorrGroups 2 1 1 1 andCoinCircuit)) := by
  refine ⟨receiverOracleRounds_andCircuit_receiver_card,
    isPPT_gmwDDHOTProbSimFamily schnorrGroups 2 1 1 andCircuit {1}, isPPT_constEnvAnd,
    isPPT_gmwDDHOTProbRoundEnv schnorrGroups 2 1 1 andCircuit {1} constEnvAnd isPPT_constEnvAnd,
    fun setup => semiHonestSecure_gmwDDHOTProb_of_receiverRounds_empty schnorrGroups setup 2 1 1
      andCircuit {0} receiverOracleRounds_andCircuit_sender, fun setup hDDH =>
    ⟨semiHonestSecure_gmwDDHOTProb schnorrGroups hDDH 2 1 1 andCircuit {1},
      negligible_advantage_realGame_idealGame_gmwDDHOTProb schnorrGroups hDDH 2 1 1 andCircuit {1}
        constEnvAnd isPPT_constEnvAnd,
      semiHonestSecure_gmwDDHOTProbRandomized schnorrGroups hDDH 2 1 1 1 andCoinCircuit
        (by decide)⟩⟩

end NonVacuity

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
