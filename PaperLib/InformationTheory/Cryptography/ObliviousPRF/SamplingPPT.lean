/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.GMWBridge
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import Mathlib.FieldTheory.Finite.Basic

/-!
# Fair-coin sampling of units modulo a prime

Strict probabilistic polynomial-time (PPT) machines flip fair coins, so they cannot sample the
uniform distribution on `(ZMod q)ˣ` exactly unless `q - 1` is a power of two. This module provides
the standard approximate replacement: read `width` fair bits as a number `t` and output
`t % (q - 1) + 1 ∈ [1, q - 1]`, which for prime `q` is within statistical distance
`(q - 1) / 2 ^ width` of uniform on `(ZMod q)ˣ`. It also provides the generic *coin replacement*
step for semi-honest protocols: replacing the parties' coin laws (or a simulator's output laws)
by `ε`-close ones changes every distinguishing advantage by at most `ε`.

## Main definitions

* `sampleZModUnitNat q width`: `width` fair bits `t`, output `t % (q - 1) + 1`.
* `zmodUnitOfNat q v`: `v` read as a unit of `ZMod q` (`1` when `v` is not coprime to `q`).
* `sampleZModUnitProb q width`, `sampleZModUnitsProb q L width`: one and `L` independent
  approximately uniform units.

## Main results

* `closeTo_eval_sampleZModUnitProb`, `dist_eval_sampleZModUnitProb_le`: one draw is within
  `(q - 1) / 2 ^ width` of uniform; `dist_eval_sampleZModUnitProb_le_slack`: at most
  `1 / 2 ^ slack` when `q ≤ 2 ^ B` and `width = B + slack`.
* `closeTo_eval_sampleZModUnitsProb`, `closeTo_eval_uniform_sampleZModUnitsProb`: `L` draws are
  within `L * ((q - 1) / 2 ^ width)` of uniform tuples.
* `advantage_bind_sampleZModUnitProb_le`, `advantage_bind_sampleZModUnitsProb_le`: game-level
  corollaries against arbitrary randomized distinguishers.
* `closeTo_eval_pi`: independent coordinates add their statistical errors.
* `closeTo_realJoint_of_closeTo_coins`, `closeTo_idealJoint_of_closeTo`: coin and simulator
  replacement for real and ideal joint view distributions.
* `advantage_setupReal_le_of_closeTo_coins`, `advantage_setupIdeal_le_of_closeTo_sim`,
  `setupSemiHonestAdvantage_le_of_closeTo_coins`, `setupSemiHonestAdvantage_le_of_closeTo_sim`:
  the same replacements inside setup-averaged semi-honest advantages.
* `isPPTOn_sampleZModUnitNat`: the natural-number sampler is uniformly strict PPT.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, 2023,
  Section 3.11 (statistical distance) and Section 2.3 (sampling by reduction modulo `q`).
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press, 2004, Chapter 7.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.ObliviousTransfer
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Samplers -/

/-- Read `width` fair bits as a number `t` and output `t % (q - 1) + 1`, a value in `[1, q - 1]`
whenever `q ≥ 2`. -/
noncomputable def sampleZModUnitNat (q width : ℕ) : ProbComp ℕ :=
  (· + 1) <$> ProbComp.sampleModNat width (q - 1)

/-- Read `v` as a unit of `ZMod q`; values not coprime to `q` are sent to `1`. -/
def zmodUnitOfNat (q v : ℕ) : (ZMod q)ˣ :=
  if h : v.Coprime q then ZMod.unitOfCoprime v h else 1

/-- An approximately uniform unit of `ZMod q` from `width` fair bits. -/
noncomputable def sampleZModUnitProb (q width : ℕ) : ProbComp (ZMod q)ˣ :=
  zmodUnitOfNat q <$> sampleZModUnitNat q width

/-- `L` independent approximately uniform units of `ZMod q`, each from `width` fair bits. -/
noncomputable def sampleZModUnitsProb (q L width : ℕ) : ProbComp (Fin L → (ZMod q)ˣ) :=
  OracleComp.pi fun _ : Fin L => sampleZModUnitProb q width

/-- The law of `sampleZModUnitNat`. -/
theorem eval_sampleZModUnitNat (q width : ℕ) :
    ProbComp.eval (sampleZModUnitNat q width) =
      (PMF.uniformOfFintype (Fin (2 ^ width))).map fun x => x.val % (q - 1) + 1 := by
  rw [sampleZModUnitNat, ProbComp.eval_map, ProbComp.eval_sampleModNat, PMF.map_comp]
  rfl

/-- Every output of `sampleZModUnitNat` lies in `[1, q - 1]` when `q ≥ 2`. -/
theorem mem_Icc_of_mem_support_sampleZModUnitNat {q width v : ℕ} (hq : 2 ≤ q)
    (hv : v ∈ (ProbComp.eval (sampleZModUnitNat q width)).support) : v ∈ Finset.Icc 1 (q - 1) := by
  rw [eval_sampleZModUnitNat, PMF.support_map] at hv
  obtain ⟨x, -, rfl⟩ := hv
  have := Nat.mod_lt x.val (show 0 < q - 1 by omega)
  simp only [Finset.mem_Icc]
  omega

/-! ### Statistical distance from uniform -/

section Distance

variable (q : ℕ) [hq : Fact q.Prime]

/-- The residue map `r ↦ r.val + 1` from `ZMod (q - 1)` onto `(ZMod q)ˣ`. -/
private def residueToUnit (r : ZMod (q - 1)) : (ZMod q)ˣ := zmodUnitOfNat q (r.val + 1)

private instance : NeZero (q - 1) := ⟨by have := hq.out.two_le; omega⟩

private theorem residueToUnit_coe (r : ZMod (q - 1)) :
    ((residueToUnit q r : (ZMod q)ˣ) : ZMod q) = ((r.val + 1 : ℕ) : ZMod q) := by
  have hlt : r.val < q - 1 := ZMod.val_lt r
  have hcop : (r.val + 1).Coprime q := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq.out]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  unfold residueToUnit zmodUnitOfNat
  split_ifs
  exact ZMod.coe_unitOfCoprime _ _

private theorem residueToUnit_bijective : Function.Bijective (residueToUnit q) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun r s h => ?_, by rw [ZMod.card, ZMod.card_units]⟩
  have h' := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) h
  simp only [residueToUnit_coe] at h'
  have hr : r.val < q - 1 := ZMod.val_lt r
  have hs : s.val < q - 1 := ZMod.val_lt s
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact ZMod.val_injective _ (by omega)

private theorem eval_sampleZModUnitProb_eq (width : ℕ) :
    ProbComp.eval (sampleZModUnitProb q width) =
      ((PMF.uniformOfFintype (Fin (2 ^ width))).map fun x => (x.val : ZMod (q - 1))).map
        (residueToUnit q) := by
  rw [sampleZModUnitProb, ProbComp.eval_map, eval_sampleZModUnitNat, PMF.map_comp, PMF.map_comp]
  congr 1
  funext x
  simp [residueToUnit, ZMod.val_natCast]

private theorem uniform_units_eq :
    PMF.uniformOfFintype (ZMod q)ˣ =
      (PMF.uniformOfFintype (ZMod (q - 1))).map (residueToUnit q) :=
  (PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ (residueToUnit_bijective q))).symm

/-- **Approximately uniform units.** One draw of `sampleZModUnitProb q width` is within statistical
distance `(q - 1) / 2 ^ width` of the uniform distribution on `(ZMod q)ˣ`. -/
theorem closeTo_eval_sampleZModUnitProb (width : ℕ) :
    CloseTo (ProbComp.eval (sampleZModUnitProb q width)) (PMF.uniformOfFintype (ZMod q)ˣ)
      (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width : ℝ≥0) := by
  rw [eval_sampleZModUnitProb_eq, uniform_units_eq]
  refine CloseTo.map (closeTo_of_dist_le ?_) _
  have h := PMF.dist_map_natCast_uniformOfFintype_le_div (2 ^ width) (q - 1)
  simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
    Nat.cast_pow, Nat.cast_ofNat] using h

/-- `dist` form of `closeTo_eval_sampleZModUnitProb`. -/
theorem dist_eval_sampleZModUnitProb_le (width : ℕ) :
    dist (ProbComp.eval (sampleZModUnitProb q width)) (PMF.uniformOfFintype (ZMod q)ˣ) ≤
      ((q - 1 : ℕ) : ℝ) / 2 ^ width := by
  have h := (closeTo_coe_iff_dist_le).1 (closeTo_eval_sampleZModUnitProb q width)
  simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using h

/-- With `q ≤ 2 ^ B` and `width = B + slack`, one draw is within `1 / 2 ^ slack` of uniform. -/
theorem dist_eval_sampleZModUnitProb_le_slack {B : ℕ} (hB : q ≤ 2 ^ B) (slack : ℕ) :
    dist (ProbComp.eval (sampleZModUnitProb q (B + slack))) (PMF.uniformOfFintype (ZMod q)ˣ) ≤
      1 / 2 ^ slack := by
  refine (dist_eval_sampleZModUnitProb_le q (B + slack)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
  have : ((q - 1 : ℕ) : ℝ) ≤ 2 ^ B := by
    have : q - 1 ≤ 2 ^ B := by omega
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- `L` independent draws are within `L * ((q - 1) / 2 ^ width)` of uniform on tuples. -/
theorem closeTo_eval_sampleZModUnitsProb (L width : ℕ) :
    CloseTo (ProbComp.eval (sampleZModUnitsProb q L width))
      (PMF.uniformOfFintype (Fin L → (ZMod q)ˣ))
      ((L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width) : ℝ≥0) := by
  have hu : PMF.uniformOfFintype (Fin L → (ZMod q)ˣ) =
      PMF.piFin fun _ : Fin L => PMF.uniformOfFintype (ZMod q)ˣ := by
    rw [← ProbComp.eval_pi_uniform (α := fun _ : Fin L => (ZMod q)ˣ),
      ProbComp.eval_pi_eq_piFin]
    simp only [ProbComp.eval_uniform]
  rw [sampleZModUnitsProb, ProbComp.eval_pi_eq_piFin, hu]
  have h := CloseTo.piFin (k := L) fun _ => closeTo_eval_sampleZModUnitProb q width
  push_cast at h ⊢
  exact h

/-- Exact uniform unit-tuple coins (`ProbComp.uniform`) are `L * ((q - 1) / 2 ^ width)`-close to
the fair-coin replacement `sampleZModUnitsProb q L width`; the form consumed by coin replacement. -/
theorem closeTo_eval_uniform_sampleZModUnitsProb (L width : ℕ) :
    CloseTo (ProbComp.eval (ProbComp.uniform (Fin L → (ZMod q)ˣ)))
      (ProbComp.eval (sampleZModUnitsProb q L width))
      ((L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width) : ℝ≥0) := by
  rw [ProbComp.eval_uniform]
  exact (closeTo_eval_sampleZModUnitsProb q L width).symm

/-- Game-level form for one unit: any randomized distinguisher has advantage at most
`(q - 1) / 2 ^ width`. -/
theorem advantage_bind_sampleZModUnitProb_le (width : ℕ) (f : (ZMod q)ˣ → PMF Bool) :
    Game.advantage ((ProbComp.eval (sampleZModUnitProb q width)).bind f)
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind f) ≤ ((q - 1 : ℕ) : ℝ≥0) / 2 ^ width :=
  Game.advantage_bind_le_of_closeTo (closeTo_eval_sampleZModUnitProb q width) f

/-- Game-level form for `L` units: any randomized distinguisher has advantage at most
`L * ((q - 1) / 2 ^ width)`. -/
theorem advantage_bind_sampleZModUnitsProb_le (L width : ℕ)
    (f : (Fin L → (ZMod q)ˣ) → PMF Bool) :
    Game.advantage ((ProbComp.eval (sampleZModUnitsProb q L width)).bind f)
      ((PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).bind f) ≤
        (L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width) :=
  Game.advantage_bind_le_of_closeTo (closeTo_eval_sampleZModUnitsProb q L width) f

end Distance

/-! ### Coin and simulator replacement -/

/-- Independent coordinates add their statistical errors. -/
theorem closeTo_eval_pi : ∀ {m : ℕ} {α : Fin m → Type} (c c' : (i : Fin m) → ProbComp (α i))
    (ε : Fin m → ℝ≥0∞), (∀ i, CloseTo (ProbComp.eval (c i)) (ProbComp.eval (c' i)) (ε i)) →
      CloseTo (ProbComp.eval (OracleComp.pi c)) (ProbComp.eval (OracleComp.pi c')) (∑ i, ε i)
  | 0, _, _, _, _, _ => by simp
  | _ + 1, _, c, c', ε, h => by
    rw [OracleComp.pi_succ, OracleComp.pi_succ, ProbComp.eval_bind, ProbComp.eval_bind,
      Fin.sum_univ_succ]
    refine (h 0).bind fun a _ => ?_
    simp only [ProbComp.eval_map]
    exact (closeTo_eval_pi (fun i => c i.succ) (fun i => c' i.succ) (fun i => ε i.succ)
      fun i => h i.succ).map _

variable {m : ℕ}

/-- **Coin replacement.** Two protocols with the same steps whose joint coin laws are `ε`-close
have `ε`-close real joint view distributions. -/
theorem closeTo_realJoint_of_closeTo_coins {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (P P' : Protocol m spec sc In Coins Out)
    (hsteps : P.steps = P'.steps) {ε : ℝ≥0∞}
    (hcoins : CloseTo (ProbComp.eval (OracleComp.pi P.sampleCoins))
      (ProbComp.eval (OracleComp.pi P'.sampleCoins)) ε)
    (W : MultiOracleWorld spec) (I : Finset (Fin m)) (x : (i : Fin m) → In i) :
    CloseTo (P.realJoint W I x) (P'.realJoint W I x) ε := by
  obtain ⟨c, s⟩ := P
  obtain ⟨c', s'⟩ := P'
  obtain rfl : s = s' := hsteps
  simp only [Protocol.realJoint, Protocol.evalWith_eq]
  exact (hcoins.bind_left _).map _

/-- **Simulator replacement.** Two simulators with pointwise `ε`-close output laws have `ε`-close
ideal joint distributions. -/
theorem closeTo_idealJoint_of_closeTo {spec : MultiOracleSpec} {sc : Schedule m spec}
    {X In Coins Out : Fin m → Type} (f : Functionality m X Out) (I : Finset (Fin m))
    (S S' : SetupSimulator sc X In Coins Out I) {ε : ℝ≥0∞}
    (hS : ∀ xI yI, CloseTo (ProbComp.eval (S xI yI)) (ProbComp.eval (S' xI yI)) ε)
    (x : (i : Fin m) → X i) :
    CloseTo (ProbComp.eval (idealJoint f I S x)) (ProbComp.eval (idealJoint f I S' x)) ε := by
  rw [eval_idealJoint, eval_idealJoint]
  exact CloseTo.bind_right _ fun y _ => (hS _ _).map _

private theorem advantage_le_add_of_closeTo_right {g₁ g₂ g₃ : PMF Bool} {ε : ℝ≥0}
    (h : CloseTo g₂ g₃ ε) : Game.advantage g₁ g₂ ≤ Game.advantage g₁ g₃ + ε :=
  (Game.advantage_triangle g₁ g₃ g₂).trans
    (add_le_add_right (Game.closeTo_iff_advantage_le.1 h.symm) _)

private theorem advantage_le_add_of_closeTo_left {g₁ g₂ g₃ : PMF Bool} {ε : ℝ≥0}
    (h : CloseTo g₁ g₂ ε) : Game.advantage g₁ g₃ ≤ Game.advantage g₂ g₃ + ε := by
  rw [Game.advantage_comm g₁, Game.advantage_comm g₂]
  exact advantage_le_add_of_closeTo_right h

section Setup

variable {Desc : Type} {spec : Desc → MultiOracleSpec} {sc : (d : Desc) → Schedule m (spec d)}

/-- **Setup-averaged coin replacement** (setup-dependent oracle specifications): replacing each
protocol's coins by `ε`-close coins changes the ideal-vs-real advantage by at most `ε`. Matches
the unfolded form of `setupSemiHonestAdvantage` and its setup-dependent variants. -/
theorem advantage_setupReal_le_of_closeTo_coins {X In Coins Out : Desc → Fin m → Type}
    (setup : PMF Desc) (P P' : (d : Desc) → Protocol m (spec d) (sc d) (In d) (Coins d) (Out d))
    (hsteps : ∀ d, (P d).steps = (P' d).steps) {ε : ℝ≥0}
    (hcoins : ∀ d, CloseTo (ProbComp.eval (OracleComp.pi (P d).sampleCoins))
      (ProbComp.eval (OracleComp.pi (P' d).sampleCoins)) ε)
    (W : (d : Desc) → MultiOracleWorld (spec d)) (f : (d : Desc) → Functionality m (X d) (Out d))
    (I : Finset (Fin m)) (S : (d : Desc) → SetupSimulator (sc d) (X d) (In d) (Coins d) (Out d) I)
    (xf : (d : Desc) → (i : Fin m) → X d i) (x : (d : Desc) → (i : Fin m) → In d i)
    (D : (d : Desc) → ((i : I) → PartyView (In d) (Coins d) (sc d) i) × ((i : Fin m) → Out d i) →
      ProbComp Bool) :
    Game.advantage
      (setup.bind fun d =>
        (ProbComp.eval (idealJoint (f d) I (S d) (xf d))).bind fun r => ProbComp.eval (D d r))
      (setup.bind fun d => ((P d).realJoint (W d) I (x d)).bind fun r => ProbComp.eval (D d r)) ≤
    Game.advantage
      (setup.bind fun d =>
        (ProbComp.eval (idealJoint (f d) I (S d) (xf d))).bind fun r => ProbComp.eval (D d r))
      (setup.bind fun d => ((P' d).realJoint (W d) I (x d)).bind fun r => ProbComp.eval (D d r))
      + ε :=
  advantage_le_add_of_closeTo_right <| CloseTo.bind_right _ fun d _ =>
    (closeTo_realJoint_of_closeTo_coins (P d) (P' d) (hsteps d) (hcoins d) (W d) I
      (x d)).bind_left _

/-- **Setup-averaged simulator replacement** (setup-dependent oracle specifications): replacing
each simulator by one with pointwise `ε`-close output laws changes the ideal-vs-real advantage by
at most `ε`. -/
theorem advantage_setupIdeal_le_of_closeTo_sim {X In Coins Out : Desc → Fin m → Type}
    (setup : PMF Desc) (f : (d : Desc) → Functionality m (X d) (Out d)) (I : Finset (Fin m))
    (S S' : (d : Desc) → SetupSimulator (sc d) (X d) (In d) (Coins d) (Out d) I) {ε : ℝ≥0}
    (hS : ∀ d xI yI, CloseTo (ProbComp.eval (S d xI yI)) (ProbComp.eval (S' d xI yI)) ε)
    (xf : (d : Desc) → (i : Fin m) → X d i) (real : Desc → PMF Bool)
    (D : (d : Desc) → ((i : I) → PartyView (In d) (Coins d) (sc d) i) × ((i : Fin m) → Out d i) →
      ProbComp Bool) :
    Game.advantage
      (setup.bind fun d =>
        (ProbComp.eval (idealJoint (f d) I (S d) (xf d))).bind fun r => ProbComp.eval (D d r))
      (setup.bind real) ≤
    Game.advantage
      (setup.bind fun d =>
        (ProbComp.eval (idealJoint (f d) I (S' d) (xf d))).bind fun r => ProbComp.eval (D d r))
      (setup.bind real) + ε :=
  advantage_le_add_of_closeTo_left <| CloseTo.bind_right _ fun d _ =>
    (closeTo_idealJoint_of_closeTo (f d) I (S d) (S' d) (hS d) (xf d)).bind_left _

end Setup

section SemiHonest

variable {Desc : Type} {spec : MultiOracleSpec} {sc : Desc → Schedule m spec}
  {In Coins Out : Desc → Fin m → Type}

/-- Coin replacement inside `setupSemiHonestAdvantage`. -/
theorem setupSemiHonestAdvantage_le_of_closeTo_coins (setup : PMF Desc)
    (P P' : (d : Desc) → Protocol m spec (sc d) (In d) (Coins d) (Out d))
    (hsteps : ∀ d, (P d).steps = (P' d).steps) {ε : ℝ≥0}
    (hcoins : ∀ d, CloseTo (ProbComp.eval (OracleComp.pi (P d).sampleCoins))
      (ProbComp.eval (OracleComp.pi (P' d).sampleCoins)) ε)
    (W : (d : Desc) → MultiOracleWorld spec) (f : (d : Desc) → Functionality m (In d) (Out d))
    (I : Finset (Fin m)) (S : (d : Desc) → CoalitionSimulator (sc d) (In d) (Coins d) (Out d) I)
    (x : (d : Desc) → (i : Fin m) → In d i) (D : (d : Desc) → ProtocolDistinguisher (P d) I) :
    setupSemiHonestAdvantage setup P W f I S x D ≤
      setupSemiHonestAdvantage setup P' W f I S x D + ε :=
  advantage_setupReal_le_of_closeTo_coins setup P P' hsteps hcoins W f I S x x D

/-- Simulator replacement inside `setupSemiHonestAdvantage`. -/
theorem setupSemiHonestAdvantage_le_of_closeTo_sim (setup : PMF Desc)
    (P : (d : Desc) → Protocol m spec (sc d) (In d) (Coins d) (Out d))
    (W : (d : Desc) → MultiOracleWorld spec) (f : (d : Desc) → Functionality m (In d) (Out d))
    (I : Finset (Fin m)) (S S' : (d : Desc) → CoalitionSimulator (sc d) (In d) (Coins d) (Out d) I)
    {ε : ℝ≥0} (hS : ∀ d xI yI, CloseTo (ProbComp.eval (S d xI yI)) (ProbComp.eval (S' d xI yI)) ε)
    (x : (d : Desc) → (i : Fin m) → In d i) (D : (d : Desc) → ProtocolDistinguisher (P d) I) :
    setupSemiHonestAdvantage setup P W f I S x D ≤
      setupSemiHonestAdvantage setup P W f I S' x D + ε :=
  advantage_setupIdeal_le_of_closeTo_sim setup f I S S' hS x _ D

end SemiHonest

/-! ### Strict PPT certificate -/

/-- `sampleZModUnitNat` is uniformly strict PPT for a binary modulus and a unary bit width, with
binary output. -/
@[fun_prop]
theorem isPPTOn_sampleZModUnitNat {α : Type} {input : α ↪ List Bool} {q width : α → ℕ}
    (hq : ComputableInPolyTime q input encNat)
    (hwidth : ComputableInPolyTime width input encUnary) :
    IsPPTOn input encNat (fun a => sampleZModUnitNat (q a) (width a)) := by
  unfold sampleZModUnitNat
  exact (isPPTOn_sampleModNat hwidth (by fun_prop)).map (by fun_prop)

/-! ### Non-vacuity -/

/-- For `q = 11` and `8` fair bits, every output is a genuine unit index in `[1, 10]` and the law
is within `10 / 256` of uniform on `(ZMod 11)ˣ`. -/
example : (∀ v ∈ (ProbComp.eval (sampleZModUnitNat 11 8)).support, v ∈ Finset.Icc 1 10) ∧
    dist (ProbComp.eval (sampleZModUnitProb 11 8)) (PMF.uniformOfFintype (ZMod 11)ˣ) ≤
      10 / 256 := by
  refine ⟨fun v hv => mem_Icc_of_mem_support_sampleZModUnitNat (by norm_num) hv, ?_⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := dist_eval_sampleZModUnitProb_le 11 8
  norm_num at h ⊢
  exact h

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
