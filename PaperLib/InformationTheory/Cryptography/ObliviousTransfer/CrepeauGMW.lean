/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Protocols.MPC.Composition.Hybrid
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridGame
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.GMWBridge
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.Crepeau
public import Mathlib.Analysis.Complex.Exponential

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# Rabin-OT Completeness for Semi-Honest Multi-Party Computation

This module composes the Goldreich–Micali–Wigderson (1987) $\mathrm{OT}_1^2$-hybrid protocol
`gmwOT12Protocol` with Crépeau's (1987) statistically private realization `crepeauOTProtocol k`
of 1-out-of-2 bit oblivious transfer from `3 * k` Rabin oblivious transfers. The result is an
`m`-party protocol for every Boolean circuit in the Rabin-OT-hybrid model whose semi-honest
advantage, against every static coalition and every computationally unbounded distinguisher, is
at most the number of $\mathrm{OT}_1^2$ calls of the GMW protocol times `2 * exp (-k / 6)`, hence
negligible in `k` for a fixed circuit.

The composition step is a statistical instance of Goldreich's composition theorem: when the outer
protocol is perfectly private and every subprotocol call has advantage at most `ε`, the hybrid bound
`Composition.replacementBound` is at most the number of oracle rounds times `ε`
(`replacementBound_le_mul_oracleRounds`).

## Main definitions

* `gmwRabinOTProtocol`: the GMW protocol with every $\mathrm{OT}_1^2$ call replaced by
  `crepeauOTProtocol k`.
* `gmwRabinOTSim`: its composed coalition simulator.

## Main results

* `replacementBound_le_mul_oracleRounds`: the hybrid bound is at most `oracleRounds * ε`.
* `semiHonestAdvantage_compose_le_mul_oracleRounds`: statistical composition over a perfectly
  private outer protocol.
* `semiHonestAdvantage_gmwOT12_compose_le`: GMW over any statistically private bit OT.
* `oracleRounds_gmwRabinOTSchedule`: the composed protocol makes `3 * k` Rabin-OT calls per
  $\mathrm{OT}_1^2$ call.
* `semiHonestAdvantage_gmwRabinOT_le`: the concrete bound for GMW over Crépeau's protocol.
* `negligible_semiHonestAdvantage_gmwRabinOT`: the advantage is negligible in `k`, uniformly over
  input tuples and distinguishers.

All names are in the namespace `PaperLib.InformationTheory.Cryptography.ObliviousTransfer`.

## Scope

The bounds are information-theoretic: the distinguishers are arbitrary functions, and no
efficiency of the protocols, simulators or distinguishers is claimed. The oracle-round count is
`Schedule.oracleRounds` of the GMW schedule `gmwOT12Schedule m n out C`.

## References

* O. Goldreich, S. Micali, and A. Wigderson, *How to Play Any Mental Game*, STOC '87, ACM, 1987,
  pp. 218–229.
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press, 2004, Section 7.5 (Theorem 7.5.7).
* C. Crépeau, *Equivalence Between Two Flavours of Oblivious Transfers*, Advances in Cryptology —
  CRYPTO '87, LNCS 293, Springer, 1988, pp. 350–354.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Circuits
open Cslib.Crypto.Protocols.MPC.Composition
open scoped ENNReal NNReal

/-! ### Statistical composition along the oracle rounds -/

section Generic

variable {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
  {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
  {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}

/-- **The hybrid bound is at most the number of oracle rounds times the per-round advantage.** If
every distinguisher has semi-honest advantage at most `ε` against every subprotocol `Sub op`, for
the functionality `W₁ op` with the simulator `S₂ op J`, for every sub-coalition `J` and every query
tuple, then `Composition.replacementBound` along outer steps of schedule `sc₁` is at most
`sc₁.oracleRounds * ε`. -/
theorem replacementBound_le_mul_oracleRounds (W₁ : MultiOracleWorld spec₁)
    (W₂ : MultiOracleWorld spec₂)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (I : Finset (Fin m)) (ε : ℝ≥0∞)
    (hε : ∀ op J q D',
      (semiHonestAdvantage (Sub op) W₂ (W₁ op) J (S₂ op J) q D' : ℝ≥0∞) ≤ ε)
    {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.1 ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.1) × ((i : Fin m) → Out i) →
        ProbComp Bool) :
    replacementBound W₁ W₂ Sub S₂ I steps st D ≤ (sc₁.oracleRounds : ℝ≥0∞) * ε := by
  induction steps with
  | done output =>
    rw [replacementBound]
    exact zero_le
  | @message _ _ s₀ r₀ _ _ send next ih =>
    rw [replacementBound, Schedule.oracleRounds]
    exact ih _ _
  | @oracle _ _ op parties rest query next ih =>
    rw [replacementBound, Schedule.oracleRounds]
    calc _ ≤ ε + ∑' r, (Sub op).realJoint W₂ (subCoalition parties I)
            (fun s => query s (st (parties s))) r * ((rest.oracleRounds : ℝ≥0∞) * ε) :=
          add_le_add (hε _ _ _ _) (tsum_le_tsum fun r => mul_le_mul' le_rfl (ih _ _))
      _ = ((rest.oracleRounds + 1 : ℕ) : ℝ≥0∞) * ε := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Nat.cast_succ, add_mul, one_mul,
            add_comm]

/-- **Statistical composition over a perfectly private outer protocol.** Let `P` be perfectly
semi-honest private in the oracle world `W₁` for `f` with simulators `S₁`, and let every
subprotocol `Sub op` have semi-honest advantage at most `ε` in `W₂`, for the functionality `W₁ op`
with the simulators `S₂ op J`, against every sub-coalition, query tuple and distinguisher. Then
every distinguisher has semi-honest advantage at most `sc₁.oracleRounds * ε` against
`P.compose Sub` with `composeSim P (S₁ I) S₂`. This is a concrete, statistical instance of
Goldreich's composition theorem (Theorem 7.5.7) with computationally unbounded distinguishers. -/
theorem semiHonestAdvantage_compose_le_mul_oracleRounds {sc₁ : Schedule m spec₁}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m spec₁ sc₁ In Coins₁ Out)
    (W₁ : MultiOracleWorld spec₁) (W₂ : MultiOracleWorld spec₂) (f : Functionality m In Out)
    (S₁ : (I : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out I)
    (hP : PerfectSemiHonestPrivate P W₁ f S₁)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ op J q D', (semiHonestAdvantage (Sub op) W₂ (W₁ op) J (S₂ op J) q D' : ℝ) ≤ ε)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
      (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool) :
    (semiHonestAdvantage (P.compose Sub) W₂ f I (composeSim P (S₁ I) S₂) x D : ℝ) ≤
      (sc₁.oracleRounds : ℝ) * ε := by
  have hε' : ∀ op J q D',
      (semiHonestAdvantage (Sub op) W₂ (W₁ op) J (S₂ op J) q D' : ℝ≥0∞) ≤ ENNReal.ofReal ε :=
    fun op J q D' => by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hε op J q D')
  have h := semiHonestAdvantage_compose_le_replacementBound P W₁ W₂ f I (S₁ I) Sub S₂ x D
  rw [hP.semiHonestAdvantage_eq_zero, ENNReal.coe_zero, zero_add] at h
  have h2 : (semiHonestAdvantage (P.compose Sub) W₂ f I (composeSim P (S₁ I) S₂) x D : ℝ≥0∞) ≤
      ENNReal.ofReal ((sc₁.oracleRounds : ℝ) * ε) := by
    refine h.trans ?_
    calc _ ≤ ∑' c₁, ProbComp.eval (OracleComp.pi P.sampleCoins) c₁ *
            ((sc₁.oracleRounds : ℝ≥0∞) * ENNReal.ofReal ε) :=
          tsum_le_tsum fun c₁ => mul_le_mul' le_rfl
            (replacementBound_le_mul_oracleRounds W₁ W₂ Sub S₂ I _ hε' _ _ _)
      _ = ENNReal.ofReal ((sc₁.oracleRounds : ℝ) * ε) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_coe_nnreal] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hε0)).mp h2

end Generic

/-! ### GMW over a statistically private bit oblivious transfer -/

/-- **GMW over any statistically private 1-out-of-2 bit OT.** Replacing every
$\mathrm{OT}_1^2$ call of `gmwOT12Protocol` by a two-party protocol `Sub` in a world `W₂` whose
semi-honest advantage, for the ideal bit OT with simulators `S₂`, is at most `ε` for every
sub-coalition, input pair and distinguisher, yields advantage at most
`(gmwOT12Schedule m n out C).oracleRounds * ε` against every coalition `I`. -/
theorem semiHonestAdvantage_gmwOT12_compose_le (m n out : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out)) {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type} (W₂ : MultiOracleWorld spec₂)
    (Sub : Protocol 2 spec₂ sc₂ ((otSpec Bool).Query ()) Coins₂ ((otSpec Bool).Answer ()))
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((otSpec Bool).Query ()) Coins₂ ((otSpec Bool).Answer ()) J)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ J q D', (semiHonestAdvantage Sub W₂ (otWorld Bool ()) J (S₂ J) q D' : ℝ) ≤ ε)
    (I : Finset (Fin m)) (x : (i : Fin m) → BitString n)
    (D : ProtocolDistinguisher ((gmwOT12Protocol m n out C).compose fun _ => Sub) I) :
    (semiHonestAdvantage ((gmwOT12Protocol m n out C).compose fun _ => Sub) W₂
        (Functionality.ofDeterministic (circuitFunctionality m n out C)) I
        (composeSim (gmwOT12Protocol m n out C) (gmwOT12Sim m n out C I) fun _ => S₂) x D : ℝ) ≤
      ((gmwOT12Schedule m n out C).oracleRounds : ℝ) * ε :=
  semiHonestAdvantage_compose_le_mul_oracleRounds (gmwOT12Protocol m n out C) (otWorld Bool) W₂
    _ (gmwOT12Sim m n out C) (perfectSemiHonestPrivate_gmwOT12 m n out C) (fun _ => Sub)
    (fun _ => S₂) ε hε0 (fun _ => hε) I x D

/-! ### Exponentially decaying bounds -/

/-- An exponentially decaying real bound `c * exp (-k / a)` with `0 < a` is negligible in `k`
after truncation to `ℝ≥0`. -/
theorem negligible_toNNReal_mul_exp_neg_div (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Negligible fun k : ℕ => Real.toNNReal (c * Real.exp (-(k : ℝ) / a)) := by
  have hr : Real.exp (-1 / a) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ha)
  have hg := (negligible_geometric (ratio := Real.toNNReal (Real.exp (-1 / a)))
    (Real.toNNReal_lt_one.mpr hr)).const_mul (Real.toNNReal c)
  refine negligible_of_le hg fun k => ?_
  rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_mul, NNReal.coe_pow,
    Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal']
  have hk : Real.exp (-(k : ℝ) / a) = Real.exp (-1 / a) ^ k := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hk]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ### GMW over Crépeau's Rabin-OT construction -/

/-- **GMW in the Rabin-OT-hybrid model**: `gmwOT12Protocol` with every $\mathrm{OT}_1^2$ call
replaced by Crépeau's `3 * k`-call Rabin-OT protocol `crepeauOTProtocol k`. -/
@[expose] noncomputable def gmwRabinOTProtocol (m n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out)) :=
  (gmwOT12Protocol m n out C).compose fun _ => crepeauOTProtocol k

/-- Composed coalition simulator for `gmwRabinOTProtocol m n out k C`. -/
@[expose] noncomputable def gmwRabinOTSim (m n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out)) (I : Finset (Fin m)) :=
  composeSim (gmwOT12Protocol m n out C) (gmwOT12Sim m n out C I) fun _ => crepeauOTSim k

/-- `gmwRabinOTProtocol m n out k C` makes `3 * k` Rabin-OT calls per $\mathrm{OT}_1^2$ call of
`gmwOT12Protocol m n out C`. -/
theorem oracleRounds_gmwRabinOTSchedule (m n out k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * out)) :
    (Schedule.compose (fun _ => crepeauOTSchedule k) (gmwOT12Schedule m n out C)).oracleRounds =
      3 * k * (gmwOT12Schedule m n out C).oracleRounds :=
  oracleRounds_compose_const _ _ _ fun _ => oracleRounds_crepeauOTSchedule k

/-- **Rabin-OT completeness for semi-honest multi-party computation** (concrete form). For
`0 < k`, every Boolean circuit `C`, every static coalition `I`, every input tuple `x` and every
(computationally unbounded) distinguisher `D`, the semi-honest advantage against
`gmwRabinOTProtocol m n out k C` in the Rabin-OT world, for the circuit functionality of `C` with
the simulator `gmwRabinOTSim m n out k C I`, is at most the number of $\mathrm{OT}_1^2$ calls of
`gmwOT12Protocol m n out C` times Crépeau's bound `2 * exp (-k / 6)`. -/
theorem semiHonestAdvantage_gmwRabinOT_le {m n out k : ℕ} [NeZero m] (hk : 0 < k)
    (C : Circuit Boolean.signature (m * n) (m * out)) (I : Finset (Fin m))
    (x : (i : Fin m) → BitString n) (D : ProtocolDistinguisher (gmwRabinOTProtocol m n out k C) I) :
    (semiHonestAdvantage (gmwRabinOTProtocol m n out k C) rabinOTWorld
        (Functionality.ofDeterministic (circuitFunctionality m n out C)) I
        (gmwRabinOTSim m n out k C I) x D : ℝ) ≤
      ((gmwOT12Schedule m n out C).oracleRounds : ℝ) * (2 * Real.exp (-(k : ℝ) / 6)) :=
  semiHonestAdvantage_gmwOT12_compose_le m n out C rabinOTWorld (crepeauOTProtocol k)
    (crepeauOTSim k) _ (by positivity) (fun J q D' => semiHonestAdvantage_crepeauOT_le hk J q D')
    I x D

/-- **Negligible security of GMW over Crépeau's Rabin-OT protocol.** For a fixed circuit `C` and
coalition `I`, and arbitrary input tuples `x k` and distinguishers `D k` chosen for each value of
Crépeau's parameter `k`, the semi-honest advantage against `gmwRabinOTProtocol m n out k C` is
negligible in `k`. -/
theorem negligible_semiHonestAdvantage_gmwRabinOT (m n out : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out)) (I : Finset (Fin m))
    (x : ℕ → (i : Fin m) → BitString n)
    (D : (k : ℕ) → ProtocolDistinguisher (gmwRabinOTProtocol m n out k C) I) :
    Negligible fun k => semiHonestAdvantage (gmwRabinOTProtocol m n out k C) rabinOTWorld
      (Functionality.ofDeterministic (circuitFunctionality m n out C)) I
      (gmwRabinOTSim m n out k C I) (x k) (D k) := by
  refine negligible_of_eventually_coe_le
    (B := fun k : ℕ => ((gmwOT12Schedule m n out C).oracleRounds : ℝ) * 2 *
      Real.exp (-(k : ℝ) / 6))
    (negligible_toNNReal_mul_exp_neg_div _ (by norm_num))
    (Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
  rw [mul_assoc]
  exact semiHonestAdvantage_gmwRabinOT_le hk C I (x k) (D k)

/-- The 2-party Boolean AND circuit (`m = 2`, `n = 1`, `out = 1`). -/
private def twoPartyAndCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input j⟩
  outputs := fun _ => Wire.gate 0

/-- Non-vacuity: at `k = 18`, Crépeau's protocol has semi-honest advantage `< 1` against every
coalition, input pair and distinguisher. -/
example (I : Finset (Fin 2)) (x : (s : Fin 2) → (otSpec Bool).Query () s)
    (D : ((i : I) → PartyView ((otSpec Bool).Query ()) (CrepeauCoins 18)
      (crepeauOTSchedule 18) i) × ((i : Fin 2) → (otSpec Bool).Answer () i) → ProbComp Bool) :
    (semiHonestAdvantage (crepeauOTProtocol 18) rabinOTWorld (otWorld Bool ()) I
      (crepeauOTSim 18 I) x D : ℝ) < 1 :=
  (semiHonestAdvantage_crepeauOT_le (by norm_num) I x D).trans_lt
    two_mul_exp_neg_eighteen_div_six_lt_one

/-- Non-vacuity: the concrete bound instantiated on the 2-party AND circuit. -/
example (k : ℕ) (hk : 0 < k) (I : Finset (Fin 2)) (x : (i : Fin 2) → BitString 1)
    (D : ProtocolDistinguisher (gmwRabinOTProtocol 2 1 1 k twoPartyAndCircuit) I) :
    (semiHonestAdvantage (gmwRabinOTProtocol 2 1 1 k twoPartyAndCircuit) rabinOTWorld
        (Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) I
        (gmwRabinOTSim 2 1 1 k twoPartyAndCircuit I) x D : ℝ) ≤
      ((gmwOT12Schedule 2 1 1 twoPartyAndCircuit).oracleRounds : ℝ) *
        (2 * Real.exp (-(k : ℝ) / 6)) :=
  semiHonestAdvantage_gmwRabinOT_le hk twoPartyAndCircuit I x D

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
