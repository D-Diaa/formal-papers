/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Computability.Complexity.StatisticalDifference
public import PaperLib.InformationTheory.Entropy.Shannon
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.OutputDistribution
public import CslibFrontier.Computability.Complexity.Classes.IP.Guessing
public import CslibFrontier.Computability.Probabilistic.Sampling
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.InformationTheory.KullbackLeibler.JensenShannonBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Zero-Knowledge Protocols for Statistical Difference

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
honest-verifier statistical zero-knowledge (`TwoMessageProtocol.IsHVSZK`) for two-message
private-coin interactive protocols, exact completeness/soundness/simulator-distance bounds for the
`t`-parallel Statistical Difference distinguishability protocol, constant-gap two-message HVSZK via
Sahai–Vadhan polarization, strict polynomial-time word-level verifier/simulator realizations built
directly on `CslibFrontier`, and entropy-difference bounds relating `SDInstance.distance` to the
Jensen–Shannon mixture entropy gap.

## Main definitions

* `PaperLib.Computability.Complexity.TwoMessageProtocol`,
  `PaperLib.Computability.Complexity.TwoMessageProtocol.acceptProb`,
  `PaperLib.Computability.Complexity.TwoMessageProtocol.honestView`,
  `PaperLib.Computability.Complexity.TwoMessageProtocol.IsHVSZK`,
  `PaperLib.Computability.Complexity.TwoMessageProtocol.pullback`: two-message private-coin
  interactive protocols and honest-verifier statistical zero-knowledge.
* `PaperLib.Computability.Complexity.sdDistinguishProtocol`,
  `PaperLib.Computability.Complexity.sdSimulator`: the `t`-parallel distinguishability protocol and
  its simulator for `SDInstance`.
* `PaperLib.Computability.Complexity.sdSampleMessage`,
  `PaperLib.Computability.Complexity.sdGuessingVerifier`,
  `PaperLib.Computability.Complexity.sdWordSimulator`: strict PPT word-level challenge sampler,
  guessing-round verifier, and simulator on encoded `SDInstance`s.
* `PaperLib.Computability.Complexity.sdMixture`,
  `PaperLib.Computability.Complexity.sdEntropyGap`: equal-weight mixture and Jensen–Shannon
  mixture entropy gap of an `SDInstance`.

## Main results

* `PaperLib.Computability.Complexity.TwoMessageProtocol.IsHVSZK.mono`,
  `PaperLib.Computability.Complexity.TwoMessageProtocol.IsHVSZK.pullback`: threshold monotonicity
  and promise-reduction pullback for HVSZK.
* `PaperLib.Computability.Complexity.sdDistinguishProtocol_honest_acceptProb`,
  `PaperLib.Computability.Complexity.sdDistinguishProtocol_soundness_le`,
  `PaperLib.Computability.Complexity.sdDistinguishProtocol_dist_honestView_simulator`: exact
  completeness, soundness, and simulation error `1 - ((1 + x.distance) / 2) ^ t`.
* `PaperLib.Computability.Complexity.sdDistinguishProtocol_isHVSZK`,
  `PaperLib.Computability.Complexity.sdDistinguishProtocol_two_isHVSZK`,
  `PaperLib.Computability.Complexity.exists_polarized_twoMessage_isHVSZK`: two-message HVSZK for
  `SD_{1 - 2^{-r}, 2^{-r}}` and constant-gap `SD_{α, β}` via Sahai–Vadhan polarization.
* `PaperLib.Computability.Complexity.isPPTOn_sdSampleMessage`,
  `PaperLib.Computability.Complexity.isOraclePPTOn_sdGuessingVerifier`,
  `PaperLib.Computability.Complexity.acceptProb_sdGuessingVerifier_le`,
  `PaperLib.Computability.Complexity.exists_prover_acceptProb_sdGuessingVerifier`,
  `PaperLib.Computability.Complexity.isPPTOn_sdWordSimulator`: strict PPT complexity and tight
  completeness/soundness `(1 + x.distance) / 2` for the word-level guessing verifier.
* `PaperLib.Computability.Complexity.sdEntropyGap_nonneg`,
  `PaperLib.Computability.Complexity.sdEntropyGap_le_log_two_mul_distance`,
  `PaperLib.Computability.Complexity.half_distance_sq_le_sdEntropyGap`,
  `PaperLib.Computability.Complexity.log_two_sub_binEntropy_le_sdEntropyGap`,
  `PaperLib.Computability.Complexity.sdEntropyGap_polarization_separation`: two-sided
  Jensen–Shannon / Topsøe–Lin / binary-entropy bounds and polarized entropy-difference separation.

## References

* A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*, Journal of the ACM
  **50**(2) (2003), 196–249, `doi:10.1145/636865.636868`.
* S. Goldwasser, S. Micali, and C. Rackoff, *The knowledge complexity of interactive proof systems*,
  SIAM Journal on Computing **18**(1) (1989), 186–208, `doi:10.1137/0218012`.
* O. Goldreich, *Foundations of Cryptography, Volume I: Basic Tools*, Cambridge University Press,
  2001, `doi:10.1017/CBO9780511546891`.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, `ISBN 978-0-521-42426-4`.
-/

public section

namespace PaperLib.Computability.Complexity

open Cslib.Circuits Cslib.Complexity Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped BigOperators Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Two-Message Private-Coin Protocols and HVSZK -/

section TwoMessageHVSZK

universe u u' v

/-- A two-message private-coin interactive protocol on an instance type `I`. -/
structure TwoMessageProtocol (I : Type u) where
  /-- Type of verifier private coins for instance `x`. -/
  Coin : I → Type v
  /-- Type of verifier challenge messages for instance `x`. -/
  Msg : I → Type v
  /-- Type of prover replies for instance `x`. -/
  Resp : I → Type v
  /-- Distribution of the verifier's private coins. -/
  coinDist : ∀ x : I, PMF (Coin x)
  /-- Deterministic challenge message derived from the private coins. -/
  chal : ∀ x : I, Coin x → Msg x
  /-- Verification predicate on private coins and prover reply. -/
  verify : ∀ x : I, Coin x → Resp x → Bool
  /-- Honest prover response distribution. -/
  honestProver : ∀ x : I, Msg x → PMF (Resp x)

/-- Acceptance probability of a (possibly randomized) prover `P` in `proto` on instance `x`. -/
@[expose]
noncomputable def TwoMessageProtocol.acceptProb {I : Type u} (proto : TwoMessageProtocol.{u, v} I)
    (x : I) (P : proto.Msg x → PMF (proto.Resp x)) : ℝ :=
  (((proto.coinDist x).bind fun c => (P (proto.chal x c)).map fun r => proto.verify x c r)
    true).toReal

/-- Joint view `(c, r)` of the honest verifier interacting with `proto.honestProver` on `x`. -/
@[expose]
noncomputable def TwoMessageProtocol.honestView {I : Type u} (proto : TwoMessageProtocol.{u, v} I)
    (x : I) : PMF (proto.Coin x × proto.Resp x) :=
  (proto.coinDist x).bind fun c => (proto.honestProver x (proto.chal x c)).map fun r => (c, r)

/-- `(c₀, s₀, ε)`-honest-verifier statistical zero-knowledge (`HVSZK`) for promise problem `P`
with simulator `S`. -/
structure TwoMessageProtocol.IsHVSZK {I : Type u} (proto : TwoMessageProtocol.{u, v} I)
    [∀ x, Fintype (proto.Coin x)] [∀ x, Fintype (proto.Resp x)] (P : PromiseProblem I)
    (S : ∀ x : I, PMF (proto.Coin x × proto.Resp x)) (c₀ s₀ ε : ℝ) : Prop where
  /-- Completeness on yes-instances. -/
  complete : ∀ x ∈ P.yes, c₀ ≤ proto.acceptProb x (proto.honestProver x)
  /-- Soundness against unbounded randomized provers on no-instances. -/
  sound : ∀ x ∈ P.no, ∀ prov : proto.Msg x → PMF (proto.Resp x), proto.acceptProb x prov ≤ s₀
  /-- Statistical closeness of the honest verifier's view to `S x` on yes-instances. -/
  zeroKnowledge : ∀ x ∈ P.yes, dist (proto.honestView x) (S x) ≤ ε

/-- Monotonicity of `IsHVSZK` under weakening completeness, soundness, and simulation thresholds. -/
theorem TwoMessageProtocol.IsHVSZK.mono {I : Type u} {proto : TwoMessageProtocol.{u, v} I}
    [∀ x, Fintype (proto.Coin x)] [∀ x, Fintype (proto.Resp x)] {P : PromiseProblem I}
    {S : ∀ x : I, PMF (proto.Coin x × proto.Resp x)} {c₀ c₀' s₀ s₀' ε ε' : ℝ}
    (h : proto.IsHVSZK P S c₀ s₀ ε) (hc : c₀' ≤ c₀) (hs : s₀ ≤ s₀') (hε : ε ≤ ε') :
    proto.IsHVSZK P S c₀' s₀' ε' where
  complete x hx := hc.trans (h.complete x hx)
  sound x hx prov := (h.sound x hx prov).trans hs
  zeroKnowledge x hx := (h.zeroKnowledge x hx).trans hε

/-- Pullback of a two-message protocol along an instance map `f : I' → I`. -/
abbrev TwoMessageProtocol.pullback {I' : Type u'} {I : Type u}
    (proto : TwoMessageProtocol.{u, v} I) (f : I' → I) : TwoMessageProtocol.{u', v} I' where
  Coin x' := proto.Coin (f x')
  Msg x' := proto.Msg (f x')
  Resp x' := proto.Resp (f x')
  coinDist x' := proto.coinDist (f x')
  chal x' := proto.chal (f x')
  verify x' := proto.verify (f x')
  honestProver x' := proto.honestProver (f x')

/-- Pullback of an `HVSZK` protocol along a promise-problem reduction `f : I' → I`. -/
theorem TwoMessageProtocol.IsHVSZK.pullback {I' : Type u'} {I : Type u}
    {proto : TwoMessageProtocol.{u, v} I} [hCoin : ∀ x, Fintype (proto.Coin x)]
    [hResp : ∀ x, Fintype (proto.Resp x)] {P : PromiseProblem I}
    {S : ∀ x : I, PMF (proto.Coin x × proto.Resp x)} {c₀ s₀ ε : ℝ}
    (h : proto.IsHVSZK P S c₀ s₀ ε) {P' : PromiseProblem I'} (f : I' → I)
    (hyes : Set.MapsTo f P'.yes P.yes) (hno : Set.MapsTo f P'.no P.no) :
    @TwoMessageProtocol.IsHVSZK I' (proto.pullback f)
      (fun x' => hCoin (f x')) (fun x' => hResp (f x'))
      P' (fun x' => S (f x')) c₀ s₀ ε where
  complete x' hx' := h.complete (f x') (hyes hx')
  sound x' hx' prov := h.sound (f x') (hno hx') prov
  zeroKnowledge x' hx' := h.zeroKnowledge (f x') (hyes hx')

end TwoMessageHVSZK

/-! ### 2. The `t`-Parallel Distinguishing Protocol for Statistical Difference -/

section DistinguishProtocol

/-- The `t`-parallel two-message distinguishability protocol for `SDInstance`. -/
@[expose, reducible]
noncomputable def sdDistinguishProtocol (t : ℕ) : TwoMessageProtocol SDInstance where
  Coin x := (Fin t → Bool) × (Fin t → Cslib.BitString x.inputs)
  Msg x := Fin t → Cslib.BitString x.outputs
  Resp _ := Fin t → Bool
  coinDist x := uniformOfFintype ((Fin t → Bool) × (Fin t → Cslib.BitString x.inputs))
  chal x bw i := (if bw.1 i then x.right else x.left).eval Boolean.interpretation (bw.2 i)
  verify _ bw b' := decide (b' = bw.1)
  honestProver x z := PMF.pure fun i =>
    decide ((x.left.outputDist Boolean.interpretation (z i)).toReal <
      (x.right.outputDist Boolean.interpretation (z i)).toReal)

/-- Simulator for the `t`-parallel distinguishability protocol. -/
noncomputable def sdSimulator (t : ℕ) (x : SDInstance) :
    PMF (((Fin t → Bool) × (Fin t → Cslib.BitString x.inputs)) × (Fin t → Bool)) :=
  (uniformOfFintype ((Fin t → Bool) × (Fin t → Cslib.BitString x.inputs))).map fun bw =>
    (bw, bw.1)

private noncomputable def sdBranchDist (x : SDInstance) (b : Bool) :
    PMF (Cslib.BitString x.outputs) :=
  (if b then x.right else x.left).outputDist Boolean.interpretation

private lemma sdDistinguishProtocol_acceptProb_formula (t : ℕ) (x : SDInstance)
    (P : (Fin t → Cslib.BitString x.outputs) → PMF (Fin t → Bool)) :
    (sdDistinguishProtocol t).acceptProb x P =
      (2 : ℝ)⁻¹ ^ t *
        ∑ z : Fin t → Cslib.BitString x.outputs,
          ∑ b : Fin t → Bool,
            (∏ i : Fin t, (sdBranchDist x (b i) (z i)).toReal) * (P z b).toReal := by
  rw [TwoMessageProtocol.acceptProb]
  change (((uniformOfFintype ((Fin t → Bool) × (Fin t → Cslib.BitString x.inputs))).bind
    fun bw => (P (fun i =>
      (if bw.1 i then x.right else x.left).eval Boolean.interpretation (bw.2 i))).map
        fun r => decide (r = bw.1)) true).toReal = _
  rw [← uniformOfFintype_prod (Fin t → Bool) (Fin t → Cslib.BitString x.inputs)]
  rw [PMF.bind_bind]
  simp_rw [PMF.bind_map]
  rw [bind_apply_toReal]
  have hterm : ∀ b : Fin t → Bool,
      ((uniformOfFintype (Fin t → Bool) b).toReal *
        (((uniformOfFintype (Fin t → Cslib.BitString x.inputs)).bind fun w =>
          (P (fun i => (if b i then x.right else x.left).eval Boolean.interpretation (w i))).map
            fun r => decide (r = b)) true).toReal) =
      (2 : ℝ)⁻¹ ^ t *
        ∑ z : Fin t → Cslib.BitString x.outputs,
          (∏ i : Fin t, (sdBranchDist x (b i) (z i)).toReal) * (P z b).toReal := by
    intro b
    have hcard : (uniformOfFintype (Fin t → Bool) b).toReal = (2 : ℝ)⁻¹ ^ t := by
      rw [uniformOfFintype_apply, ENNReal.toReal_inv]
      simp [Fintype.card_bool, inv_pow]
    have hw :
        ((uniformOfFintype (Fin t → Cslib.BitString x.inputs)).map fun w i =>
          (if b i then x.right else x.left).eval Boolean.interpretation (w i)) =
        pi (fun i => sdBranchDist x (b i)) := by
      rw [← pi_uniformOfFintype (α := fun _ : Fin t => Cslib.BitString x.inputs), ← pi_map]
      congr 1
    have hbind :
        ((uniformOfFintype (Fin t → Cslib.BitString x.inputs)).bind fun w =>
          (P (fun i => (if b i then x.right else x.left).eval Boolean.interpretation (w i))).map
            fun r => decide (r = b)) =
        (pi (fun i => sdBranchDist x (b i))).bind fun z =>
          (P z).map fun r => decide (r = b) := by
      rw [← hw, PMF.bind_map]
      rfl
    rw [hcard, hbind, bind_apply_toReal]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pi_apply, ENNReal.toReal_prod]
    congr 1
    have hmap : ((P z).map fun r => decide (r = b)) true = P z b := by
      rw [PMF.map_apply]
      trans ∑' a : Fin t → Bool, if a = b then P z a else 0
      · refine tsum_congr fun a => ?_
        by_cases ha : a = b
        · simp only [ha, decide_true, ite_true]
        · simp only [ha, decide_false, Bool.true_eq_false, ite_false]
      · exact tsum_ite_eq b (P z)
    rw [hmap]
  dsimp only [Function.comp_def]
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

private lemma sd_sum_prod_max (t : ℕ) (x : SDInstance) :
    ∑ z : Fin t → Cslib.BitString x.outputs,
      ∏ i : Fin t,
        max (sdBranchDist x false (z i)).toReal (sdBranchDist x true (z i)).toReal =
      (1 + x.distance) ^ t := by
  have hpf := Fintype.prod_sum (fun (i : Fin t) (y : Cslib.BitString x.outputs) =>
    max (sdBranchDist x false y).toReal (sdBranchDist x true y).toReal)
  rw [← hpf]
  simp only [Finset.prod_const, Finset.card_fin]
  congr 1
  simpa [sdBranchDist, SDInstance.distance] using
    sum_max_toReal (x.left.outputDist Boolean.interpretation)
      (x.right.outputDist Boolean.interpretation)

/-- Exact completeness of the `t`-parallel distinguishability protocol. -/
theorem sdDistinguishProtocol_honest_acceptProb (t : ℕ) (x : SDInstance) :
    (sdDistinguishProtocol t).acceptProb x ((sdDistinguishProtocol t).honestProver x) =
      ((1 + x.distance) / 2) ^ t := by
  rw [sdDistinguishProtocol_acceptProb_formula]
  let bStar : (Fin t → Cslib.BitString x.outputs) → Fin t → Bool := fun z i =>
    decide ((sdBranchDist x false (z i)).toReal < (sdBranchDist x true (z i)).toReal)
  have hinner : ∀ z : Fin t → Cslib.BitString x.outputs,
      ∑ b : Fin t → Bool,
        (∏ i : Fin t, (sdBranchDist x (b i) (z i)).toReal) *
          ((sdDistinguishProtocol t).honestProver x z b).toReal =
      ∏ i : Fin t,
        max (sdBranchDist x false (z i)).toReal (sdBranchDist x true (z i)).toReal := by
    intro z
    have hp : ∀ b : Fin t → Bool,
        ((sdDistinguishProtocol t).honestProver x z b).toReal =
          if b = bStar z then 1 else 0 := by
      intro b
      change (PMF.pure (bStar z) b).toReal = if b = bStar z then 1 else 0
      by_cases hb : b = bStar z
      · simp [hb]
      · simp [PMF.pure_apply, hb]
    simp_rw [hp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [bStar]
    by_cases hlt : (sdBranchDist x false (z i)).toReal < (sdBranchDist x true (z i)).toReal
    · simp only [hlt, decide_true]
      exact (max_eq_right hlt.le).symm
    · have hle : (sdBranchDist x true (z i)).toReal ≤ (sdBranchDist x false (z i)).toReal :=
        not_lt.mp hlt
      simp only [hlt, decide_false]
      exact (max_eq_left hle).symm
  simp_rw [hinner, sd_sum_prod_max]
  rw [← mul_pow, inv_mul_eq_div]

/-- Exact soundness upper bound of the `t`-parallel distinguishability protocol against every
unbounded randomized prover `P`. -/
theorem sdDistinguishProtocol_soundness_le (t : ℕ) (x : SDInstance)
    (P : (Fin t → Cslib.BitString x.outputs) → PMF (Fin t → Bool)) :
    (sdDistinguishProtocol t).acceptProb x P ≤ ((1 + x.distance) / 2) ^ t := by
  rw [sdDistinguishProtocol_acceptProb_formula]
  have hbound :
      ∑ z : Fin t → Cslib.BitString x.outputs,
        ∑ b : Fin t → Bool,
          (∏ i : Fin t, (sdBranchDist x (b i) (z i)).toReal) * (P z b).toReal ≤
      ∑ z : Fin t → Cslib.BitString x.outputs,
        ∏ i : Fin t,
          max (sdBranchDist x false (z i)).toReal (sdBranchDist x true (z i)).toReal := by
    refine Finset.sum_le_sum fun z _ => ?_
    calc
      ∑ b : Fin t → Bool,
          (∏ i : Fin t, (sdBranchDist x (b i) (z i)).toReal) * (P z b).toReal
        ≤ ∑ b : Fin t → Bool,
            (∏ i : Fin t,
              max (sdBranchDist x false (z i)).toReal (sdBranchDist x true (z i)).toReal) *
              (P z b).toReal := by
          refine Finset.sum_le_sum fun b _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
          gcongr with i
          cases b i
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = ∏ i : Fin t,
            max (sdBranchDist x false (z i)).toReal (sdBranchDist x true (z i)).toReal := by
          rw [← Finset.mul_sum, sum_toReal, mul_one]
  calc
    (2 : ℝ)⁻¹ ^ t *
        ∑ z : Fin t → Cslib.BitString x.outputs,
          ∑ b : Fin t → Bool,
            (∏ i : Fin t, (sdBranchDist x (b i) (z i)).toReal) * (P z b).toReal
      ≤ (2 : ℝ)⁻¹ ^ t *
          ∑ z : Fin t → Cslib.BitString x.outputs,
            ∏ i : Fin t,
              max (sdBranchDist x false (z i)).toReal (sdBranchDist x true (z i)).toReal :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((1 + x.distance) / 2) ^ t := by
        rw [sd_sum_prod_max, ← mul_pow, inv_mul_eq_div]

/-- Exact statistical distance between the honest verifier's view and `sdSimulator t x`. -/
theorem sdDistinguishProtocol_dist_honestView_simulator (t : ℕ) (x : SDInstance) :
    dist ((sdDistinguishProtocol t).honestView x) (sdSimulator t x) =
      1 - ((1 + x.distance) / 2) ^ t := by
  let μ := (sdDistinguishProtocol t).coinDist x
  let h : (sdDistinguishProtocol t).Coin x → (sdDistinguishProtocol t).Resp x :=
    fun bw i =>
      decide ((x.left.outputDist Boolean.interpretation
          ((sdDistinguishProtocol t).chal x bw i)).toReal <
        (x.right.outputDist Boolean.interpretation
          ((sdDistinguishProtocol t).chal x bw i)).toReal)
  have hview :
      (sdDistinguishProtocol t).honestView x = μ.map fun bw => (bw, h bw) := by
    dsimp only [TwoMessageProtocol.honestView]
    rw [PMF.map]
    congr 1
    ext bw
    exact congrFun (congrArg DFunLike.coe (PMF.pure_map (fun r => (bw, r)) (h bw))) _
  rw [hview, dist_eq]
  have hsum_pair :
      ∑ p : (sdDistinguishProtocol t).Coin x × (sdDistinguishProtocol t).Resp x,
        |((μ.map fun bw => (bw, h bw)) p).toReal -
          ((sdSimulator t x) p).toReal| =
      ∑ bw : (sdDistinguishProtocol t).Coin x,
        ∑ r : (sdDistinguishProtocol t).Resp x,
          |((μ.map fun bw' => (bw', h bw')) (bw, r)).toReal -
            ((sdSimulator t x) (bw, r)).toReal| := by
    rw [Fintype.sum_prod_type]
  have hmap1 : ∀ (bw : (sdDistinguishProtocol t).Coin x) (r : (sdDistinguishProtocol t).Resp x),
      ((μ.map fun bw' => (bw', h bw')) (bw, r)).toReal =
        if r = h bw then (μ bw).toReal else 0 := by
    intro bw r
    have htsum :
        (μ.map fun bw' => (bw', h bw')) (bw, r) =
          if r = h bw then μ bw else 0 := by
      rw [PMF.map_apply]
      trans ∑' bw' : (sdDistinguishProtocol t).Coin x,
          if bw' = bw then (if r = h bw then μ bw else 0) else 0
      · refine tsum_congr fun bw' => ?_
        by_cases hbw : bw' = bw
        · subst hbw
          by_cases hr : r = h bw' <;> simp [hr]
        · have hne : (bw, r) ≠ (bw', h bw') := fun h1 => hbw (congrArg Prod.fst h1).symm
          simp [hbw, hne]
      · exact tsum_ite_eq bw _
    rw [htsum]
    split_ifs <;> simp
  have hmap2 : ∀ (bw : (sdDistinguishProtocol t).Coin x) (r : (sdDistinguishProtocol t).Resp x),
      ((sdSimulator t x) (bw, r)).toReal =
        if r = bw.1 then (μ bw).toReal else 0 := by
    intro bw r
    have htsum :
        (sdSimulator t x) (bw, r) =
          if r = bw.1 then μ bw else 0 := by
      change (μ.map fun bw' => (bw', bw'.1)) (bw, r) = _
      rw [PMF.map_apply]
      trans ∑' bw' : (sdDistinguishProtocol t).Coin x,
          if bw' = bw then (if r = bw.1 then μ bw else 0) else 0
      · refine tsum_congr fun bw' => ?_
        by_cases hbw : bw' = bw
        · subst hbw
          by_cases hr : r = bw'.1 <;> simp [hr]
        · have hne : (bw, r) ≠ (bw', bw'.1) := fun h1 => hbw (congrArg Prod.fst h1).symm
          simp [hbw, hne]
      · exact tsum_ite_eq bw _
    rw [htsum]
    split_ifs <;> simp
  have hbw_sum : ∀ bw : (sdDistinguishProtocol t).Coin x,
      ∑ r : (sdDistinguishProtocol t).Resp x,
        |((μ.map fun bw' => (bw', h bw')) (bw, r)).toReal -
          ((sdSimulator t x) (bw, r)).toReal| =
      if h bw = bw.1 then 0 else 2 * (μ bw).toReal := by
    intro bw
    simp_rw [hmap1, hmap2]
    by_cases hmatch : h bw = bw.1
    · simp [hmatch]
    · have hterm : ∀ r : (sdDistinguishProtocol t).Resp x,
          |(if r = h bw then (μ bw).toReal else 0) -
            (if r = bw.1 then (μ bw).toReal else 0)| =
          (if r = h bw then (μ bw).toReal else 0) +
            (if r = bw.1 then (μ bw).toReal else 0) := by
        intro r
        by_cases hr1 : r = h bw
        · subst hr1
          simp [hmatch, abs_of_nonneg ENNReal.toReal_nonneg]
        · by_cases hr2 : r = bw.1
          · subst hr2
            simp [hr1, abs_of_nonneg ENNReal.toReal_nonneg]
          · simp [hr1, hr2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [hmatch, two_mul]
  rw [hsum_pair]
  simp_rw [hbw_sum]
  have hacc :
      (∑ bw : (sdDistinguishProtocol t).Coin x, if h bw = bw.1 then (μ bw).toReal else 0) =
      ((1 + x.distance) / 2) ^ t := by
    rw [← sdDistinguishProtocol_honest_acceptProb t x]
    dsimp only [TwoMessageProtocol.acceptProb, sdDistinguishProtocol]
    have hbind_eq :
        ((uniformOfFintype ((Fin t → Bool) × (Fin t → Cslib.BitString x.inputs))).bind fun c =>
          PMF.map (fun r => decide (r = c.1)) (PMF.pure (h c))) =
        μ.bind fun bw => PMF.pure (decide (h bw = bw.1)) := by
      congr 1
      ext c
      exact congrFun (congrArg DFunLike.coe (PMF.pure_map (fun r => decide (r = c.1)) (h c))) _
    rw [hbind_eq, bind_apply_toReal]
    refine Finset.sum_congr rfl fun bw _ => ?_
    by_cases hmatch : h bw = bw.1 <;> simp [hmatch]
  have hsplit :
      (∑ bw : (sdDistinguishProtocol t).Coin x,
        if h bw = bw.1 then 0 else 2 * (μ bw).toReal) =
      2 * (1 - ∑ bw : (sdDistinguishProtocol t).Coin x,
        if h bw = bw.1 then (μ bw).toReal else 0) := by
    have hcomp :
        (∑ bw : (sdDistinguishProtocol t).Coin x,
          if h bw = bw.1 then 0 else 2 * (μ bw).toReal) +
        2 * (∑ bw : (sdDistinguishProtocol t).Coin x,
          if h bw = bw.1 then (μ bw).toReal else 0) = 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have htot :
          (∑ bw : (sdDistinguishProtocol t).Coin x,
            ((if h bw = bw.1 then (0 : ℝ) else 2 * (μ bw).toReal) +
              2 * (if h bw = bw.1 then (μ bw).toReal else 0))) =
          ∑ bw : (sdDistinguishProtocol t).Coin x, 2 * (μ bw).toReal := by
        refine Finset.sum_congr rfl fun bw _ => ?_
        split_ifs <;> ring
      rw [htot, ← Finset.mul_sum, sum_toReal, mul_one]
    linarith
  rw [hsplit, hacc]
  ring

/-- The `t`-parallel distinguishability protocol is `HVSZK` for `SD_{1 - 2^{-r}, 2^{-r}}`. -/
theorem sdDistinguishProtocol_isHVSZK (r t : ℕ) :
    (sdDistinguishProtocol t).IsHVSZK
      (StatisticalDifference (1 - (2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ))))
      (sdSimulator t)
      (1 - (t : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)))
      (((1 + (2 : ℝ) ^ (-(r : ℤ))) / 2) ^ t)
      ((t : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) where
  complete x hx := by
    rw [mem_yes_statisticalDifference] at hx
    rw [sdDistinguishProtocol_honest_acceptProb]
    have hpow : (2 : ℝ) ^ (-(r : ℤ)) = 2 * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num)]
      norm_num
      ring
    have hbase : 1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤ (1 + x.distance) / 2 := by
      linarith
    have hnonneg : 0 ≤ 1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
      have hle : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤ 1 := by
        rw [zpow_neg, inv_le_one_iff₀]
        right
        exact_mod_cast Nat.one_le_two_pow
      linarith
    have hbern : 1 - (t : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤
        (1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) ^ t := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (a := -((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)))) (by linarith) t
    exact hbern.trans (pow_le_pow_left₀ hnonneg hbase t)
  sound x hx prov := by
    have hle : x.distance ≤ (2 : ℝ) ^ (-(r : ℤ)) := hx.1
    refine (sdDistinguishProtocol_soundness_le t x prov).trans ?_
    exact pow_le_pow_left₀ (by linarith [SDInstance.distance_nonneg x]) (by linarith) t
  zeroKnowledge x hx := by
    rw [mem_yes_statisticalDifference] at hx
    rw [sdDistinguishProtocol_dist_honestView_simulator]
    have hpow : (2 : ℝ) ^ (-(r : ℤ)) = 2 * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num)]
      norm_num
      ring
    have hbase : 1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤ (1 + x.distance) / 2 := by
      linarith
    have hnonneg : 0 ≤ 1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
      have hle : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤ 1 := by
        rw [zpow_neg, inv_le_one_iff₀]
        right
        exact_mod_cast Nat.one_le_two_pow
      linarith
    have hbern : 1 - (t : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤
        (1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) ^ t := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (a := -((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)))) (by linarith) t
    have hacc : 1 - (t : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤ ((1 + x.distance) / 2) ^ t :=
      hbern.trans (pow_le_pow_left₀ hnonneg hbase t)
    linarith

/-- For `t = 2` and `r ≥ 3`, `sdDistinguishProtocol 2` achieves completeness `2 / 3`, soundness
`1 / 3`, and simulation error `2 ^ (-r)` on `SD_{1 - 2^{-r}, 2^{-r}}`. -/
theorem sdDistinguishProtocol_two_isHVSZK (r : ℕ) (hr : 3 ≤ r) :
    (sdDistinguishProtocol 2).IsHVSZK
      (StatisticalDifference (1 - (2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ))))
      (sdSimulator 2) (2 / 3) (1 / 3) ((2 : ℝ) ^ (-(r : ℤ))) := by
  have h2pow : ((2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(r : ℤ)) := by
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num)]
    norm_num
    ring
  have hr_le : (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 / 8 := by
    have h1 : (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (-(3 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at h1 ⊢
    exact h1
  refine (sdDistinguishProtocol_isHVSZK r 2).mono ?_ ?_ ?_
  · rw [h2pow]
    linarith
  · calc
      ((1 + (2 : ℝ) ^ (-(r : ℤ))) / 2) ^ 2 ≤ ((1 + 1 / 8) / 2) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ 1 / 3 := by norm_num
  · rw [h2pow]

/-- Composing `sdDistinguishProtocol 2` with the polynomial-time Sahai–Vadhan polarization map
yields a two-message `(2 / 3, 1 / 3, 2 ^ (-r))`-HVSZK protocol for `SD_{α, β}` whenever
`0 ≤ β < α ^ 2 ≤ 1` and `r ≥ 3`. -/
theorem exists_polarized_twoMessage_isHVSZK {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α ^ 2)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) {r : ℕ} (hr : 3 ≤ r) :
    ∃ f : SDInstance → SDInstance,
      ComputableInPolyTime f encSDInstance encSDInstance ∧
      ((sdDistinguishProtocol 2).pullback f).IsHVSZK (StatisticalDifference α β)
        (fun x => sdSimulator 2 (f x)) (2 / 3) (1 / 3) ((2 : ℝ) ^ (-(r : ℤ))) := by
  obtain ⟨f_poly, hf_poly, hmaps⟩ :=
    exists_polyTime_polarize_mapsTo_statisticalDifference hβ hβα hα hα1
  obtain ⟨hyes, hno⟩ := hmaps r (by omega)
  refine ⟨fun x => f_poly (x, r), ?_, ?_⟩
  · exact hf_poly.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const r))
  · exact (sdDistinguishProtocol_two_isHVSZK r hr).pullback (fun x => f_poly (x, r)) hyes hno

end DistinguishProtocol

/-! ### 3. Strict PPT Word-Level Verifier and Simulator -/

section WordLevelPPT

/-- Single-round challenge sampler: draw a uniform seed of length `x.inputs` and evaluate the
circuit code of `x.left` (when `b = false`) or `x.right` (when `b = true`). -/
@[expose]
noncomputable def sdSampleMessage (x : SDInstance) (b : Bool) :
    Cslib.ProbComp (List Bool) :=
  (fun u => evalCircuitOutputs (if b then x.right.code else x.left.code) u) <$>
    Cslib.BitString.sampleList x.inputs

/-- The challenge sampler `sdSampleMessage` is strict PPT on `(SDInstance × Bool)`. -/
@[fun_prop]
theorem isPPTOn_sdSampleMessage :
    IsPPTOn (encPair encSDInstance encBool) encBits
      (fun p : SDInstance × Bool => sdSampleMessage p.1 p.2) := by
  have hproj : ComputableInPolyTime
      (fun y : SDInstance => ((y.inputs, y.outputs), (y.left.code, y.right.code)))
      encSDInstance (encPair (encPair encUnary encUnary)
        (encPair Boolean.encCode Boolean.encCode)) :=
    .of_eq fun y => (encSDInstance_apply y).symm
  have hinst : ComputableInPolyTime (fun p : (SDInstance × Bool) × List Bool => p.1.1)
      (encPair (encPair encSDInstance encBool) encBits) encSDInstance :=
    ComputableInPolyTime.id'.fst'.fst'
  have hraw := hproj.comp' hinst
  have hc0 : ComputableInPolyTime
      (fun p : (SDInstance × Bool) × List Bool => p.1.1.left.code)
      (encPair (encPair encSDInstance encBool) encBits) Boolean.encCode :=
    hraw.snd'.fst'
  have hc1 : ComputableInPolyTime
      (fun p : (SDInstance × Bool) × List Bool => p.1.1.right.code)
      (encPair (encPair encSDInstance encBool) encBits) Boolean.encCode :=
    hraw.snd'.snd'
  have hb : ComputableInPolyTime (fun p : (SDInstance × Bool) × List Bool => p.1.2)
      (encPair (encPair encSDInstance encBool) encBits) encBool :=
    ComputableInPolyTime.id'.fst'.snd'
  have hcode : ComputableInPolyTime
      (fun p : (SDInstance × Bool) × List Bool =>
        if p.1.2 then p.1.1.right.code else p.1.1.left.code)
      (encPair (encPair encSDInstance encBool) encBits) Boolean.encCode :=
    ComputableInPolyTime.ite' hb hc1 hc0
  have hu : ComputableInPolyTime (fun p : (SDInstance × Bool) × List Bool => p.2)
      (encPair (encPair encSDInstance encBool) encBits) encBits :=
    ComputableInPolyTime.id'.snd'
  have hcount : ComputableInPolyTime (fun p : SDInstance × Bool => p.1.inputs)
      (encPair encSDInstance encBool) encUnary :=
    (hproj.comp' ComputableInPolyTime.id'.fst').fst'.fst'
  exact IsPPTOn.of_seeded hcount (computableInPolyTime_evalCircuitOutputs hcode hu)

/-- Single-round guessing verifier for `SDInstance`. -/
@[expose]
noncomputable def sdGuessingVerifier (x : SDInstance) : WordOracleComp Unit Bool :=
  guessingRound (sdSampleMessage x)

/-- The guessing verifier `sdGuessingVerifier` is strict oracle PPT on encoded `SDInstance`s. -/
@[fun_prop]
theorem isOraclePPTOn_sdGuessingVerifier :
    IsOraclePPTOn encSDInstance encBool sdGuessingVerifier :=
  isOraclePPTOn_guessingRound isPPTOn_sdSampleMessage

private lemma eval_sdSampleMessage (x : SDInstance) (b : Bool) :
    Cslib.ProbComp.eval (sdSampleMessage x b) =
      (sdBranchDist x b).map List.ofFn := by
  change Cslib.ProbComp.eval
      ((fun u => evalCircuitOutputs (if b then x.right.code else x.left.code) u) <$>
        Cslib.BitString.sampleList x.inputs) = _
  rw [Cslib.ProbComp.eval_map, Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList,
    PMF.map_comp]
  dsimp only [sdBranchDist]
  rw [Circuit.outputDist, PMF.map_comp]
  congr 1
  funext u
  cases b <;> exact evalCircuitOutputs_code _ u

private lemma tsum_map_list_ofFn {m : ℕ} (μ : PMF (Cslib.BitString m)) (f : List Bool → ENNReal) :
    ∑' w : List Bool, (μ.map List.ofFn) w * f w =
      ∑ y : Cslib.BitString m, μ y * f (List.ofFn y) := by
  have h1 : ∀ w : List Bool,
      (μ.map List.ofFn) w * f w =
        ∑' y : Cslib.BitString m, if w = List.ofFn y then μ y * f (List.ofFn y) else 0 := by
    intro w
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    split_ifs with hy
    · subst hy; rfl
    · simp
  simp_rw [h1]
  rw [tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tsum_ite_eq]

/-- Soundness bound for the word-level guessing verifier against every unbounded prover `P`. -/
theorem acceptProb_sdGuessingVerifier_le (x : SDInstance) (P : Prover Unit) :
    acceptProb (sdGuessingVerifier x) P ≤ ENNReal.ofReal ((1 + x.distance) / 2) := by
  have hclose : ∀ f : List Bool → ENNReal, (∀ w, f w ≤ 1) →
      ∑' w, Cslib.ProbComp.eval (sdSampleMessage x true) w * f w ≤
        ∑' w, Cslib.ProbComp.eval (sdSampleMessage x false) w * f w +
          ENNReal.ofReal x.distance := by
    intro f hf
    rw [eval_sdSampleMessage, eval_sdSampleMessage, tsum_map_list_ofFn, tsum_map_list_ofFn]
    set μ₁ := sdBranchDist x true
    set μ₀ := sdBranchDist x false
    have htop : ∀ b (y : Cslib.BitString x.outputs),
        (sdBranchDist x b y * f (List.ofFn y)) ≠ ⊤ := fun b y =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top (hf _))
    have hreal :
        ∑ y : Cslib.BitString x.outputs, (μ₁ y * f (List.ofFn y)).toReal ≤
          ∑ y : Cslib.BitString x.outputs, (μ₀ y * f (List.ofFn y)).toReal + x.distance := by
      have hdiff :
          (∑ y : Cslib.BitString x.outputs, (μ₁ y * f (List.ofFn y)).toReal) -
            (∑ y : Cslib.BitString x.outputs, (μ₀ y * f (List.ofFn y)).toReal) ≤
          x.distance := by
        simp_rw [ENNReal.toReal_mul, ← Finset.sum_sub_distrib]
        calc
          ∑ y : Cslib.BitString x.outputs,
              ((μ₁ y).toReal * (f (List.ofFn y)).toReal -
                (μ₀ y).toReal * (f (List.ofFn y)).toReal)
            = ∑ y : Cslib.BitString x.outputs,
                ((μ₁ y).toReal - (μ₀ y).toReal) * (f (List.ofFn y)).toReal := by
                refine Finset.sum_congr rfl fun y _ => by ring
          _ ≤ ∑ y ∈ Finset.univ.filter
                (fun y : Cslib.BitString x.outputs => (μ₀ y).toReal < (μ₁ y).toReal),
                ((μ₁ y).toReal - (μ₀ y).toReal) := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun y : Cslib.BitString x.outputs => (μ₀ y).toReal < (μ₁ y).toReal)]
                have hpos :
                    ∑ y ∈ Finset.univ.filter
                      (fun y : Cslib.BitString x.outputs => (μ₀ y).toReal < (μ₁ y).toReal),
                      ((μ₁ y).toReal - (μ₀ y).toReal) * (f (List.ofFn y)).toReal ≤
                    ∑ y ∈ Finset.univ.filter
                      (fun y : Cslib.BitString x.outputs => (μ₀ y).toReal < (μ₁ y).toReal),
                      ((μ₁ y).toReal - (μ₀ y).toReal) := by
                  refine Finset.sum_le_sum fun y hy => ?_
                  rw [Finset.mem_filter] at hy
                  have hf1 : (f (List.ofFn y)).toReal ≤ 1 :=
                    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hf (List.ofFn y))
                  exact mul_le_of_le_one_right (sub_nonneg.mpr hy.2.le) hf1
                have hnonpos :
                    ∑ y ∈ Finset.univ.filter
                      (fun y : Cslib.BitString x.outputs => ¬ (μ₀ y).toReal < (μ₁ y).toReal),
                      ((μ₁ y).toReal - (μ₀ y).toReal) * (f (List.ofFn y)).toReal ≤ 0 := by
                  refine Finset.sum_nonpos fun y hy => ?_
                  rw [Finset.mem_filter] at hy
                  have hle : (μ₁ y).toReal - (μ₀ y).toReal ≤ 0 :=
                    sub_nonpos.mpr (not_lt.mp hy.2)
                  exact mul_nonpos_of_nonpos_of_nonneg hle ENNReal.toReal_nonneg
                linarith
          _ = x.distance := by
                rw [← dist_eq_sum_filter_lt μ₁ μ₀, dist_comm]
                rfl
      linarith
    have lhs_eq :
        ∑ y : Cslib.BitString x.outputs, μ₁ y * f (List.ofFn y) =
          ENNReal.ofReal
            (∑ y : Cslib.BitString x.outputs, (μ₁ y * f (List.ofFn y)).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ENNReal.ofReal_toReal (htop true y)]
    have rhs_eq :
        ∑ y : Cslib.BitString x.outputs, μ₀ y * f (List.ofFn y) + ENNReal.ofReal x.distance =
          ENNReal.ofReal
            (∑ y : Cslib.BitString x.outputs, (μ₀ y * f (List.ofFn y)).toReal + x.distance) := by
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (SDInstance.distance_nonneg x)]
      congr 1
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ENNReal.ofReal_toReal (htop false y)]
    rw [lhs_eq, rhs_eq]
    exact ENNReal.ofReal_le_ofReal hreal
  have hle := acceptProb_guessingRound_le hclose P
  have hrhs : (1 + ENNReal.ofReal x.distance) / 2 = ENNReal.ofReal ((1 + x.distance) / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (SDInstance.distance_nonneg x),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]
  simpa [sdGuessingVerifier, hrhs] using hle

/-- Completeness for the word-level guessing verifier: the deterministic Bayes-optimal word prover
achieves exact acceptance probability `ENNReal.ofReal ((1 + x.distance) / 2)`. -/
theorem exists_prover_acceptProb_sdGuessingVerifier (x : SDInstance) :
    ∃ P : Prover Unit,
      acceptProb (sdGuessingVerifier x) P = ENNReal.ofReal ((1 + x.distance) / 2) := by
  classical
  let P : Prover Unit :=
    { State := Unit
      init := ()
      respond := fun q s =>
        PMF.pure
          ([decide (∃ y : Cslib.BitString x.outputs,
              List.ofFn y = q.2 ∧
                (sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal)], s) }
  refine ⟨P, ?_⟩
  rw [sdGuessingVerifier, acceptProb_guessingRound, eval_sdSampleMessage, eval_sdSampleMessage,
    tsum_map_list_ofFn, tsum_map_list_ofFn]
  have hguess_true : ∀ y : Cslib.BitString x.outputs,
      P.guessProb P.init (List.ofFn y) true =
        if (sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal then 1 else 0 := by
    intro y
    change ((PMF.pure ([decide (∃ y' : Cslib.BitString x.outputs,
        List.ofFn y' = List.ofFn y ∧
          (sdBranchDist x false y').toReal < (sdBranchDist x true y').toReal)], ())).map
      (fun p => decide (List.take 1 p.1 = [true]))) true = _
    rw [PMF.pure_map]
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
    have hdec : decide (∃ y' : Cslib.BitString x.outputs,
        List.ofFn y' = List.ofFn y ∧
          (sdBranchDist x false y').toReal < (sdBranchDist x true y').toReal) =
        decide ((sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal) := by
      refine decide_eq_decide.mpr ?_
      constructor
      · rintro ⟨y', hy', hlt⟩
        have heq := List.ofFn_injective hy'
        subst heq
        exact hlt
      · intro hlt
        exact ⟨y, rfl, hlt⟩
    rw [hdec]
    by_cases hlt : (sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal
    · simp [hlt]
    · simp [hlt]
  have hguess_false : ∀ y : Cslib.BitString x.outputs,
      P.guessProb P.init (List.ofFn y) false =
        if (sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal then 0 else 1 := by
    intro y
    change ((PMF.pure ([decide (∃ y' : Cslib.BitString x.outputs,
        List.ofFn y' = List.ofFn y ∧
          (sdBranchDist x false y').toReal < (sdBranchDist x true y').toReal)], ())).map
      (fun p => decide (List.take 1 p.1 = [false]))) true = _
    rw [PMF.pure_map]
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
    have hdec : decide (∃ y' : Cslib.BitString x.outputs,
        List.ofFn y' = List.ofFn y ∧
          (sdBranchDist x false y').toReal < (sdBranchDist x true y').toReal) =
        decide ((sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal) := by
      refine decide_eq_decide.mpr ?_
      constructor
      · rintro ⟨y', hy', hlt⟩
        have heq := List.ofFn_injective hy'
        subst heq
        exact hlt
      · intro hlt
        exact ⟨y, rfl, hlt⟩
    rw [hdec]
    by_cases hlt : (sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal
    · simp [hlt]
    · simp [hlt]
  simp_rw [hguess_true, hguess_false]
  have hsum_max_ennreal :
      (∑ y : Cslib.BitString x.outputs,
          sdBranchDist x false y *
            (if (sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal then 0 else 1) +
        ∑ y : Cslib.BitString x.outputs,
          sdBranchDist x true y *
            (if (sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal then 1 else 0)) =
      ENNReal.ofReal (1 + x.distance) := by
    rw [← Finset.sum_add_distrib]
    have hpoint : ∀ y : Cslib.BitString x.outputs,
        sdBranchDist x false y *
            (if (sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal then 0 else 1) +
          sdBranchDist x true y *
            (if (sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal then 1 else 0) =
        ENNReal.ofReal
          (max (sdBranchDist x false y).toReal (sdBranchDist x true y).toReal) := by
      intro y
      by_cases hlt : (sdBranchDist x false y).toReal < (sdBranchDist x true y).toReal
      · simp [hlt, max_eq_right hlt.le, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      · have hle : (sdBranchDist x true y).toReal ≤ (sdBranchDist x false y).toReal :=
          not_lt.mp hlt
        simp [hlt, max_eq_left hle, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    simp_rw [hpoint,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_of_le_left ENNReal.toReal_nonneg)]
    congr 1
    simpa [sdBranchDist, SDInstance.distance] using
      sum_max_toReal (x.left.outputDist Boolean.interpretation)
        (x.right.outputDist Boolean.interpretation)
  rw [hsum_max_ennreal, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]

/-- Word-level simulator for the single-round guessing protocol: sample a fair bit `b` and a
uniform `x.inputs`-bit word `w`, and return `((b, w), b)`. -/
@[expose]
noncomputable def sdWordSimulator (x : SDInstance) :
    Cslib.ProbComp ((Bool × List Bool) × Bool) := do
  let b ← Cslib.ProbComp.uniform Bool
  let w ← Cslib.BitString.sampleList x.inputs
  pure ((b, w), b)

/-- The word-level simulator `sdWordSimulator` is strict PPT on encoded `SDInstance`s. -/
@[fun_prop]
theorem isPPTOn_sdWordSimulator :
    IsPPTOn encSDInstance (encPair (encPair encBool encBits) encBool) sdWordSimulator := by
  have hproj : ComputableInPolyTime
      (fun y : SDInstance => ((y.inputs, y.outputs), (y.left.code, y.right.code)))
      encSDInstance (encPair (encPair encUnary encUnary)
        (encPair Boolean.encCode Boolean.encCode)) :=
    .of_eq fun y => (encSDInstance_apply y).symm
  have hfst : ComputableInPolyTime (fun p : SDInstance × Bool => p.1)
      (encPair encSDInstance encBool) encSDInstance :=
    ComputableInPolyTime.id'.fst'
  have hcount : ComputableInPolyTime (fun p : SDInstance × Bool => p.1.inputs)
      (encPair encSDInstance encBool) encUnary :=
    (hproj.comp' hfst).fst'.fst'
  have hq1 : ComputableInPolyTime (fun q : (SDInstance × Bool) × List Bool => q.1.2)
      (encPair (encPair encSDInstance encBool) encBits) encBool :=
    ComputableInPolyTime.id'.fst'.snd'
  have hq2 : ComputableInPolyTime (fun q : (SDInstance × Bool) × List Bool => q.2)
      (encPair (encPair encSDInstance encBool) encBits) encBits :=
    ComputableInPolyTime.id'.snd'
  have hcb : ComputableInPolyTime
      (fun q : (SDInstance × Bool) × List Bool => ((q.1.2, q.2), q.1.2))
      (encPair (encPair encSDInstance encBool) encBits)
      (encPair (encPair encBool encBits) encBool) :=
    (hq1.prod hq2).prod hq1
  let second : SDInstance → Bool → Cslib.ProbComp ((Bool × List Bool) × Bool) :=
    fun x b => (fun w => ((b, w), b)) <$> Cslib.BitString.sampleList x.inputs
  have hsecond : IsPPTOn (encPair encSDInstance encBool)
      (encPair (encPair encBool encBits) encBool)
      (fun pair => second pair.1 pair.2) :=
    IsPPTOn.of_seeded hcount hcb
  have hbind := (isPPTOn_uniform_bool encSDInstance).bind_with hsecond
  have heq : (fun a : SDInstance => do
      let b ← Cslib.ProbComp.uniform Bool
      second a b) = sdWordSimulator := by
    ext a
    simp only [sdWordSimulator, second, bind_pure_comp]
  rwa [← heq]

end WordLevelPPT

/-! ### 4. Entropy-Difference Reduction Bounds and Complement Duality -/

section EntropyDifference

/-- Equal-weight mixture `(X₀ + X₁) / 2` of the two circuit output distributions of `x`. -/
@[expose]
noncomputable def sdMixture (x : SDInstance) : PMF (Cslib.BitString x.outputs) :=
  (x.left.outputDist Boolean.interpretation).mix
    (show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num)
    (x.right.outputDist Boolean.interpretation)

/-- Mixture entropy gap `G(x) = H((X₀ + X₁)/2) - (H(X₀) + H(X₁))/2` (in nats). -/
@[expose]
noncomputable def sdEntropyGap (x : SDInstance) : ℝ :=
  InformationTheory.pmfShannonEntropyReal (sdMixture x) -
    (InformationTheory.pmfShannonEntropyReal (x.left.outputDist Boolean.interpretation) +
      InformationTheory.pmfShannonEntropyReal (x.right.outputDist Boolean.interpretation)) / 2

private noncomputable def pmfToStdSimplex {ι : Type*} [Fintype ι] (μ : PMF ι) :
    Convexity.StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm (fun i => (μ i).toReal)
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact sum_toReal μ

private lemma sdMixture_apply_toReal (x : SDInstance) (z : Cslib.BitString x.outputs) :
    (sdMixture x z).toReal =
      ((x.left.outputDist Boolean.interpretation z).toReal +
        (x.right.outputDist Boolean.interpretation z).toReal) / 2 := by
  rw [sdMixture, PMF.mix_apply]
  rw [ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hhalf : ((2⁻¹ : ℝ≥0) : ENNReal).toReal = 1 / 2 := by norm_num
  rw [hhalf]
  ring

private lemma sdEntropyGap_eq_finiteJSD (x : SDInstance) :
    sdEntropyGap x =
      InformationTheory.finiteJSD
        (pmfToStdSimplex (x.left.outputDist Boolean.interpretation))
        (pmfToStdSimplex (x.right.outputDist Boolean.interpretation)) := by
  let _ : MeasurableSpace (Cslib.BitString x.outputs) := ⊤
  have _ : MeasurableSingletonClass (Cslib.BitString x.outputs) := ⟨fun _ => trivial⟩
  set p := x.left.outputDist Boolean.interpretation
  set q := x.right.outputDist Boolean.interpretation
  have hmid :
      sdEntropyGap x =
        (InformationTheory.jensenShannonDiv p.toMeasure q.toMeasure).toReal := by
    have hgap := InformationTheory.pmfShannonEntropyReal_midpoint_sub_eq_jensenShannonDiv p q
    rw [← hgap, sdEntropyGap, sdMixture]
    ring
  have hjsd := InformationTheory.ofReal_finiteJSD_eq_jensenShannonDiv
    (p := pmfToStdSimplex p) (q := pmfToStdSimplex q) (μ := p.toMeasure) (ν := q.toMeasure)
    (fun i => by
      simp [MeasureTheory.measureReal_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), pmfToStdSimplex])
    (fun i => by
      simp [MeasureTheory.measureReal_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), pmfToStdSimplex])
  rw [hmid, ← hjsd, ENNReal.toReal_ofReal (InformationTheory.finiteJSD_nonneg _ _)]

private lemma sdSimplex_l1_eq_two_mul_distance (x : SDInstance) :
    ∑ z : Cslib.BitString x.outputs,
      |(pmfToStdSimplex (x.left.outputDist Boolean.interpretation)).weights z -
        (pmfToStdSimplex (x.right.outputDist Boolean.interpretation)).weights z| =
      2 * x.distance := by
  have hdist : x.distance =
      (∑ z : Cslib.BitString x.outputs,
        |(x.left.outputDist Boolean.interpretation z).toReal -
          (x.right.outputDist Boolean.interpretation z).toReal|) / 2 :=
    dist_eq (x.left.outputDist Boolean.interpretation) (x.right.outputDist Boolean.interpretation)
  simp only [pmfToStdSimplex, Finsupp.coe_equivFunOnFinite_symm]
  linarith

/-- Nonnegativity of the mixture entropy gap `sdEntropyGap x`. -/
theorem sdEntropyGap_nonneg (x : SDInstance) : 0 ≤ sdEntropyGap x := by
  rw [sdEntropyGap_eq_finiteJSD]
  exact InformationTheory.finiteJSD_nonneg _ _

/-- Linear upper bound `sdEntropyGap x ≤ Real.log 2 * x.distance` via Lin's inequality. -/
theorem sdEntropyGap_le_log_two_mul_distance (x : SDInstance) :
    sdEntropyGap x ≤ Real.log 2 * x.distance := by
  rw [sdEntropyGap_eq_finiteJSD]
  have hlin := InformationTheory.finiteJSD_le_log_two_div_two_mul_l1
    (pmfToStdSimplex (x.left.outputDist Boolean.interpretation))
    (pmfToStdSimplex (x.right.outputDist Boolean.interpretation))
  rw [sdSimplex_l1_eq_two_mul_distance] at hlin
  linarith

/-- Quadratic Pinsker-style lower bound `(1 / 2) * x.distance ^ 2 ≤ sdEntropyGap x`. -/
theorem half_distance_sq_le_sdEntropyGap (x : SDInstance) :
    (1 / 2 : ℝ) * x.distance ^ 2 ≤ sdEntropyGap x := by
  rw [sdEntropyGap_eq_finiteJSD]
  have hpinsker := InformationTheory.one_eighth_mul_l1_sq_le_finiteJSD
    (pmfToStdSimplex (x.left.outputDist Boolean.interpretation))
    (pmfToStdSimplex (x.right.outputDist Boolean.interpretation))
  rw [sdSimplex_l1_eq_two_mul_distance] at hpinsker
  linarith

private lemma finiteJSKernel_eq_binEntropy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) :
    InformationTheory.finiteJSKernel a b =
      ((a + b) / 2) * Real.log 2 - ((a + b) / 2) * Real.binEntropy (min a b / (a + b)) := by
  rw [InformationTheory.finiteJSKernel_of_add_pos hab,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  have hmul : ∀ u v : ℝ, 0 ≤ u → 0 < v →
      u * Real.log (2 * u / v) = u * Real.log 2 + u * Real.log (u / v) := by
    intro u v hu hv
    rcases eq_or_lt_of_le hu with rfl | hu0
    · simp
    · rw [mul_div_assoc 2 u v, Real.log_mul (by norm_num) (div_pos hu0 hv).ne', mul_add]
  rw [hmul a (a + b) ha hab, hmul b (a + b) hb hab]
  rcases le_total a b with h | h
  · have hsub : 1 - a / (a + b) = b / (a + b) := by
      field_simp [hab.ne']
      ring
    rw [min_eq_left h, hsub]
    field_simp [hab.ne']
    ring
  · have hsub : 1 - b / (a + b) = a / (a + b) := by
      field_simp [hab.ne']
      ring
    rw [min_eq_right h, hsub]
    field_simp [hab.ne']
    ring

/-- Binary-entropy lower bound
`Real.log 2 - Real.binEntropy ((1 - x.distance) / 2) ≤ sdEntropyGap x`. -/
theorem log_two_sub_binEntropy_le_sdEntropyGap (x : SDInstance) :
    Real.log 2 - Real.binEntropy ((1 - x.distance) / 2) ≤ sdEntropyGap x := by
  rw [sdEntropyGap_eq_finiteJSD, InformationTheory.finiteJSD_def]
  set p := x.left.outputDist Boolean.interpretation
  set q := x.right.outputDist Boolean.interpretation
  let θ : Cslib.BitString x.outputs → ℝ := fun z =>
    if (p z).toReal + (q z).toReal = 0 then 0
    else min (p z).toReal (q z).toReal / ((p z).toReal + (q z).toReal)
  have hθ_nonneg : ∀ z, 0 ≤ θ z := fun z => by
    dsimp [θ]
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hθ_le_half : ∀ z, θ z ≤ 1 / 2 := fun z => by
    dsimp [θ]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < (p z).toReal + (q z).toReal :=
        lt_of_le_of_ne (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm h0)
      rw [div_le_iff₀ hpos]
      linarith [min_le_left (p z).toReal (q z).toReal,
        min_le_right (p z).toReal (q z).toReal]
  have hterm : ∀ z : Cslib.BitString x.outputs,
      InformationTheory.finiteJSKernel
          ((pmfToStdSimplex p).weights z) ((pmfToStdSimplex q).weights z) =
        (sdMixture x z).toReal * Real.log 2 - (sdMixture x z).toReal * Real.binEntropy (θ z) := by
    intro z
    simp only [pmfToStdSimplex, Finsupp.coe_equivFunOnFinite_symm]
    rw [sdMixture_apply_toReal]
    by_cases h0 : (p z).toReal + (q z).toReal = 0
    · have hp0 : (p z).toReal = 0 := by
        linarith [ENNReal.toReal_nonneg (a := p z), ENNReal.toReal_nonneg (a := q z)]
      have hq0 : (q z).toReal = 0 := by
        linarith [ENNReal.toReal_nonneg (a := p z), ENNReal.toReal_nonneg (a := q z)]
      rw [InformationTheory.finiteJSKernel_def]
      dsimp only [p, q] at h0 hp0 hq0 ⊢
      simp [hp0, hq0]
    · have hpos : 0 < (p z).toReal + (q z).toReal :=
        lt_of_le_of_ne (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm h0)
      simpa [θ, h0] using
        finiteJSKernel_eq_binEntropy ENNReal.toReal_nonneg ENNReal.toReal_nonneg hpos
  have hsum_jsd :
      ∑ z : Cslib.BitString x.outputs,
          InformationTheory.finiteJSKernel
            ((pmfToStdSimplex p).weights z) ((pmfToStdSimplex q).weights z) =
        Real.log 2 -
          ∑ z : Cslib.BitString x.outputs, (sdMixture x z).toReal * Real.binEntropy (θ z) := by
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal (sdMixture x), one_mul]
  have hconc :
      ∑ z : Cslib.BitString x.outputs, (sdMixture x z).toReal * Real.binEntropy (θ z) ≤
        Real.binEntropy
          (∑ z : Cslib.BitString x.outputs, (sdMixture x z).toReal * θ z) := by
    simpa [smul_eq_mul] using
      Real.strictConcave_binEntropy.concaveOn.le_map_sum
        (t := (Finset.univ : Finset (Cslib.BitString x.outputs)))
        (w := fun z => (sdMixture x z).toReal) (p := θ)
        (fun _ _ => ENNReal.toReal_nonneg) (sum_toReal (sdMixture x))
        (fun z _ => ⟨hθ_nonneg z, (hθ_le_half z).trans (by norm_num)⟩)
  have havg :
      ∑ z : Cslib.BitString x.outputs, (sdMixture x z).toReal * θ z = (1 - x.distance) / 2 := by
    have hpt : ∀ z : Cslib.BitString x.outputs,
        (sdMixture x z).toReal * θ z = min (p z).toReal (q z).toReal / 2 := by
      intro z
      rw [sdMixture_apply_toReal]
      dsimp [θ]
      split_ifs with h0
      · have hp0 : (p z).toReal = 0 := by
          linarith [ENNReal.toReal_nonneg (a := p z), ENNReal.toReal_nonneg (a := q z)]
        have hq0 : (q z).toReal = 0 := by
          linarith [ENNReal.toReal_nonneg (a := p z), ENNReal.toReal_nonneg (a := q z)]
        rw [hp0, hq0]
        simp
      · dsimp only [p, q] at h0 ⊢
        field_simp [h0]
    simp_rw [hpt, ← Finset.sum_div]
    congr 1
    simpa [SDInstance.distance, p, q] using sum_min_toReal p q
  rw [hsum_jsd]
  rw [havg] at hconc
  linarith

/-- Polarized entropy-difference separation between yes-instances and no-instances (complement
yes-instances) of `SD_{1 - 2^{-r}, 2^{-r}}`. -/
theorem sdEntropyGap_polarization_separation (x y : SDInstance) (r : ℕ)
    (hx : x ∈ (StatisticalDifference (1 - (2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ)))).yes)
    (hy : y ∈ (StatisticalDifference (1 - (2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ)))).no) :
    Real.log 2 - Real.binEntropy ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) ≤ sdEntropyGap x ∧
      sdEntropyGap y ≤ Real.log 2 * (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [mem_yes_statisticalDifference] at hx
  have hy_le : y.distance ≤ (2 : ℝ) ^ (-(r : ℤ)) := hy.1
  have hpow : (2 : ℝ) ^ (-(r : ℤ)) = 2 * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num)]
    norm_num
    ring
  have hle_pt : (1 - x.distance) / 2 ≤ (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by linarith
  have hpt1 : (1 - x.distance) / 2 ∈ Set.Icc (0 : ℝ) 2⁻¹ :=
    ⟨by linarith [SDInstance.distance_le_one x],
      by linarith [SDInstance.distance_nonneg x]⟩
  have hpt2 : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
    refine ⟨by positivity, ?_⟩
    have h1 : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using h1
  have hmono :
      Real.binEntropy ((1 - x.distance) / 2) ≤
        Real.binEntropy ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) :=
    Real.binEntropy_strictMonoOn.monotoneOn hpt1 hpt2 hle_pt
  refine ⟨?_, ?_⟩
  · linarith [log_two_sub_binEntropy_le_sdEntropyGap x]
  · exact (sdEntropyGap_le_log_two_mul_distance y).trans
      (mul_le_mul_of_nonneg_left hy_le (Real.log_nonneg (by norm_num)))

end EntropyDifference

/-! ### 5. Private Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private example :
    let id1 : Circuit Boolean.signature 1 1 := Circuit.id Boolean.signature 1
    let constFalse1 : Circuit Boolean.signature 1 1 :=
      Circuit.oneGate (Boolean.Op.const false) Fin.elim0
    let x : SDInstance := ⟨1, 1, id1, constFalse1⟩
    (sdDistinguishProtocol 1).acceptProb x ((sdDistinguishProtocol 1).honestProver x) = 3 / 4 ∧
      dist ((sdDistinguishProtocol 1).honestView x) (sdSimulator 1 x) = 1 / 4 ∧
      (1 / 8 : ℝ) ≤ sdEntropyGap x ∧
      0 < sdEntropyGap x := by
  intro id1 constFalse1 x
  have hid_eval : id1.eval Boolean.interpretation = id := by
    ext u i; rfl
  have hid_pmf : id1.outputDist Boolean.interpretation = uniformOfFintype (Cslib.BitString 1) := by
    rw [Circuit.outputDist, hid_eval, PMF.map_id]
  let b0 : Cslib.BitString 1 := fun _ => false
  let b1 : Cslib.BitString 1 := fun _ => true
  have hcf_eval : constFalse1.eval Boolean.interpretation = Function.const _ b0 := by
    ext u i; rfl
  have hcf_pmf : constFalse1.outputDist Boolean.interpretation = PMF.pure b0 := by
    rw [Circuit.outputDist, hcf_eval, PMF.map_const]
  have hdist_x : x.distance = 1 / 2 := by
    change dist (id1.outputDist Boolean.interpretation)
        (constFalse1.outputDist Boolean.interpretation) = 1 / 2
    rw [dist_eq, hid_pmf, hcf_pmf]
    have hsum :
        ∑ a : Cslib.BitString 1,
            |(uniformOfFintype (Cslib.BitString 1) a).toReal - (PMF.pure b0 a).toReal| = 1 := by
      have huniv : (Finset.univ : Finset (Cslib.BitString 1)) = {b0, b1} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases h0 : f 0
        · left; ext i; fin_cases i; exact h0
        · right; ext i; fin_cases i; exact h0
      have hne : b0 ≠ b1 := by
        intro h
        have := congrFun h 0
        simp [b0, b1] at this
      rw [huniv, Finset.sum_pair hne]
      have hid : ∀ a : Cslib.BitString 1,
          (uniformOfFintype (Cslib.BitString 1) a).toReal = 1 / 2 := by
        intro a
        rw [uniformOfFintype_apply]
        simp [Fintype.card_bool]
      have hcf0 : (PMF.pure b0 b0).toReal = 1 := by simp
      have hcf1 : (PMF.pure b0 b1).toReal = 0 := by simp [PMF.pure_apply, hne.symm]
      rw [hid b0, hid b1, hcf0, hcf1]
      norm_num
    rw [hsum]
  have hacc :
      (sdDistinguishProtocol 1).acceptProb x ((sdDistinguishProtocol 1).honestProver x) =
        3 / 4 := by
    rw [sdDistinguishProtocol_honest_acceptProb, hdist_x]
    norm_num
  have hzk : dist ((sdDistinguishProtocol 1).honestView x) (sdSimulator 1 x) = 1 / 4 := by
    rw [sdDistinguishProtocol_dist_honestView_simulator, hdist_x]
    norm_num
  have hgap : (1 / 8 : ℝ) ≤ sdEntropyGap x := by
    have hsq := half_distance_sq_le_sdEntropyGap x
    rw [hdist_x] at hsq
    linarith
  exact ⟨hacc, hzk, hgap, by linarith⟩

private example (y : SDInstance) (hy : y.distance ≤ (2 : ℝ) ^ (-(3 : ℤ))) :
    ((1 + y.distance) / 2) ^ 2 ≤ 81 / 256 ∧
      (81 / 256 : ℝ) ≤ 1 / 3 ∧
      (1 / 3 : ℝ) < (1 + (2 : ℝ) ^ (-(3 : ℤ))) / 2 := by
  have hy' : y.distance ≤ 1 / 8 := by
    norm_num at hy
    exact hy
  refine ⟨?_, by norm_num, by norm_num⟩
  calc
    ((1 + y.distance) / 2) ^ 2 ≤ ((1 + 1 / 8) / 2) ^ 2 := by
      refine pow_le_pow_left₀ (by linarith [SDInstance.distance_nonneg y]) (by linarith) 2
    _ = 81 / 256 := by norm_num

end Witnesses

end PaperLib.Computability.Complexity
