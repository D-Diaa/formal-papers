/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.FIPR

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.UniformRelabel

/-!
# OPRF-Based Private Set Intersection

Formalizes semi-honest two-party Private Set Intersection (PSI) from a batched oblivious
pseudorandom function (OPRF), instantiated with the Freedman–Ishai–Pinkas–Reingold (TCC 2005)
Naor–Reingold OPRF and plain-model Naor–Pinkas (SODA 2001) DDH-OT:

1. **Ideal PSI functionality** (`PSIIn`, `PSIOut`, `psiAnswer`, `psiFunctionality`): sender `0`
   holds `X : Finset α`, receiver `1` holds `y : Fin mY → α`, and receiver learns
   `(X ∩ Finset.univ.image y, X.card)`.
2. **OPRF-PSI protocol** (`oprfPSIProtocolOf`, `oprfPSIProtocol`, `rfPSIProtocol`): one call to
   `batchOPRFSpec mY` followed by one sender-to-receiver message `(X.image (F k), X.card)`.
3. **Correctness and birthday bounds** (`oprfPSI_subset_output`,
   `oprfPSI_output_eq_of_no_cross_collision`, `rfPSI_crossCollision_prob_le`,
   `nrUnitPSI_error_prob_le`): unconditional zero false negatives, exact equality outside
   cross-collisions, RF collision bound `≤ (mY * X.card) / q`, and `NRUnitKey` error bound.
4. **Lazy-sampling receiver simulator and OPRF-hybrid privacy** (`psiReceiverSim`, `oprfPSISim`,
   `oprfPSI_senderView_eq_sim`, `rfPSI_receiverView_eq_sim`, `semiHonestAdvantage_rfPSI_le`,
   `semiHonestAdvantage_oprfPSI_le`): exact zero-error marginal view privacy for `{0}` and RF `{1}`
   (via `List.find?`, zero `Classical.choose`) and full `idealJoint` bounds for all 4 coalitions.
5. **Plain-model DDH-OT composition** (`oprfPSIDDHOTProtocol`, `oprfPSIDDHOTProbProtocol`,
   `semiHonestAdvantage_oprfPSIDDHOT_le`, `advantage_oprfPSIDDHOTProb_le`,
   `negligible_advantage_oprfPSIDDHOTProb`): concrete fixed-group and `PrimeOrderGroupFamily`
   bounds plus an asymptotic `Negligible` corollary for polynomially bounded schedules.

## Scope and modeling boundaries

* **Semi-honest two-party security.** Static semi-honest model of
  `CslibFrontier.Crypto.Protocols.MPC` across all 4 coalitions `I : Finset (Fin 2)`.
* **Cardinality leakage.** Sending `(X.image (F k), X.card)` matches `(X ∩ Y, X.card)` cleanly
  without internal-collision distortion in `|X.image (F k)|`.
* **Concrete vs. asymptotic bounds.** Concrete bounds hold for arbitrary distinguishers;
  `negligible_advantage_oprfPSIDDHOTProb` parameterizes `L, B, mY, maxX : ℕ → ℕ` (all
  `PolynomiallyBounded`, with `F.order d ≤ 2 ^ B nSec`), uses `F.DDH setup` for the statistical
  `E[1 / q]` term, and takes uniform `Negligible` DDH-advantage bounds on the PRF-hop and OT-round
  distinguishers directly (since outer protocol/simulator draws are exact uniform over `ZMod q` and
  `(ZMod q)ˣ` rather than strict dyadic fair-coin bitstrings).

## References

* M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious Pseudorandom
  Functions*, TCC 2005, LNCS 3378, Springer, 2005, pp. 303–324.
* V. Kolesnikov, R. Kumaresan, M. Rosulek, and N. Trieu, *Efficient Batched Oblivious PRF with
  Applications to Private Set Intersection*, ACM CCS '16, ACM, 2016, pp. 818–829.
* B. Pinkas, T. Schneider, and M. Zohner, *Scalable Private Set Intersection Based on OT
  Extension*, ACM Transactions on Privacy and Security 21(2), 2018, pp. 1–35.
* B. A. Huberman, M. Franklin, and T. Hogg, *Enhancing privacy and trust in electronic
  communities*, ACM EC '99, ACM, 1999, pp. 78–86.
* C. Meadows, *A More Efficient Cryptographic Matchmaking Protocol for Use in the Absence of a
  Continuously Available Third Party*, IEEE S&P 1986, IEEE, 1986, pp. 134–137.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability Cslib.ProbComp
open PaperLib.InformationTheory.Cryptography.ObliviousTransfer
open scoped ENNReal NNReal Cslib.Probability.PMF

private theorem fin2_eq_empty_of_ne {I : Finset (Fin 2)}
    (h1 : I ≠ {1}) (h0 : I ≠ {0}) (hu : I ≠ Finset.univ) : I = ∅ := by
  by_cases h0m : (0 : Fin 2) ∈ I <;> by_cases h1m : (1 : Fin 2) ∈ I
  · exact absurd (Finset.eq_univ_iff_forall.mpr fun i => by fin_cases i <;> assumption) hu
  · exact absurd (by ext i; fin_cases i <;> simp [h0m, h1m]) h0
  · exact absurd (by ext i; fin_cases i <;> simp [h0m, h1m]) h1
  · ext i; fin_cases i <;> simp [h0m, h1m]

private theorem pmf_bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]
  exact tsum_congr fun a => if ha : p a = 0 then by simp [ha]
    else by rw [h a ((PMF.mem_support_iff p a).mpr ha)]

private theorem advantage_map_le_of_eq_of_not_bad {α β : Type} (p : PMF α) (f g : α → β)
    (bad : α → Bool) (D : β → ProbComp Bool) (h : ∀ a, bad a = false → f a = g a) :
    Game.advantage ((p.map f).bind fun r => ProbComp.eval (D r))
        ((p.map g).bind fun r => ProbComp.eval (D r)) ≤
      Game.succProbability (p.bind fun a => PMF.pure (bad a)) := by
  let q : PMF Bool := p.bind fun a => PMF.pure (bad a)
  have hdir (f₁ f₂ : α → β) (h₁₂ : ∀ a, bad a = false → f₁ a = f₂ a) :
      (((p.map f₁).bind fun r => ProbComp.eval (D r)) true).toReal ≤
        (((p.map f₂).bind fun r => ProbComp.eval (D r)) true).toReal + (q true).toReal := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, q, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    cases hb : bad a
    · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, h₁₂ a hb,
        le_refl]
    · simp only [PMF.pure_apply, ↓reduceIte, mul_one]
      exact (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)).trans le_add_self
  have h1 := hdir f g h; have h2 := hdir g f fun a ha => (h a ha).symm
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  change |(((p.map f).bind fun r => ProbComp.eval (D r)) true).toReal -
      (((p.map g).bind fun r => ProbComp.eval (D r)) true).toReal| ≤ (q true).toReal
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Section 1: Ideal Private Set Intersection Functionality -/

/-- Two-party PSI inputs: sender (`0`) holds `X : Finset α`, receiver (`1`) holds `Fin mY → α`. -/
@[expose, reducible] def PSIIn (α : Type) (mY : ℕ) : Fin 2 → Type
  | ⟨0, _⟩ => Finset α | ⟨1, _⟩ => Fin mY → α
/-- Two-party PSI outputs: sender (`0`) gets `()`, receiver (`1`) gets `(X ∩ Y, X.card)`. -/
@[expose, reducible] def PSIOut (α : Type) : Fin 2 → Type
  | ⟨0, _⟩ => Unit | ⟨1, _⟩ => Finset α × ℕ
/-- Deterministic outputs of the ideal two-party PSI functionality. -/
@[expose] def psiAnswer {α : Type} [DecidableEq α] {mY : ℕ}
    (x : (i : Fin 2) → PSIIn α mY i) : (i : Fin 2) → PSIOut α i
  | ⟨0, _⟩ => () | ⟨1, _⟩ => (x 0 ∩ Finset.univ.image (x 1), (x 0).card)
/-- Ideal two-party Private Set Intersection functionality realizing `psiAnswer`. -/
@[expose] def psiFunctionality {α : Type} [DecidableEq α] {mY : ℕ} :
    Functionality 2 (PSIIn α mY) (PSIOut α) := Functionality.ofDeterministic psiAnswer

/-! ### Section 2: OPRF-PSI Protocol in the Batched-OPRF Hybrid Model -/
/-- Coins of OPRF-PSI: sender (`0`) samples `k : K`, receiver (`1`) is deterministic. -/
@[expose, reducible] def oprfPSICoins (K : Type) : Fin 2 → Type
  | ⟨0, _⟩ => K | ⟨1, _⟩ => Unit
/-- Pack a sender key `k : K` into a 2-party coin tuple `(i : Fin 2) → oprfPSICoins K i`. -/
@[expose] def oprfPSICoinsOf {K : Type} (k : K) : (i : Fin 2) → oprfPSICoins K i
  | ⟨0, _⟩ => k | ⟨1, _⟩ => ()
/-- Schedule of OPRF-PSI: one `mY`-batched OPRF oracle call plus one `(Finset G × ℕ)` message. -/
abbrev oprfPSISchedule (mY : ℕ) (K X G : Type) : Schedule 2 (batchOPRFSpec mY K X G) :=
  [.oracle () (Function.Embedding.refl (Fin 2)), .message 0 1 (Finset G × ℕ)]
/-- Static oracle-round count of `oprfPSISchedule mY K X G` is `1`. -/
@[simp] theorem oracleRounds_oprfPSISchedule (mY : ℕ) (K X G : Type) :
    (oprfPSISchedule mY K X G).oracleRounds = 1 := rfl
/-- `AllReflOracleRounds` holds for `oprfPSISchedule mY K X G`. -/
theorem allReflOracleRounds_oprfPSISchedule (mY : ℕ) (K X G : Type) :
    AllReflOracleRounds (oprfPSISchedule mY K X G) := fun r hr _ _ hEq _ => by
  simp only [oprfPSISchedule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> cases hEq; rfl
/-- Receiver's local output from OPRF evaluations `evals` and sender message `(T, mX)`. -/
@[expose] def oprfPSIReceiverOut {X G : Type} [DecidableEq X] [DecidableEq G] {mY : ℕ}
    (y : Fin mY → X) (evals : Fin mY → G) (msg : Finset G × ℕ) : Finset X × ℕ :=
  ((Finset.univ.filter fun j : Fin mY => evals j ∈ msg.1).image y, msg.2)
/-- Full 2-party output tuple of OPRF-PSI when the OPRF evaluates as `f : X → G`. -/
@[expose] def oprfPSIOutputs {X G : Type} [DecidableEq X] [DecidableEq G] {mY : ℕ}
    (f : X → G) (x : (i : Fin 2) → PSIIn X mY i) : (i : Fin 2) → PSIOut X i
  | ⟨0, _⟩ => ()
  | ⟨1, _⟩ => oprfPSIReceiverOut (x 1) (fun j => f (x 1 j)) ((x 0).image f, (x 0).card)
/-- Received transcript of party `i` along `oprfPSISchedule mY K X G`. -/
@[expose] def oprfPSIReceived {mY : ℕ} {K X G : Type} (evals : Fin mY → G) (msg : Finset G × ℕ)
    (i : Fin 2) : (oprfPSISchedule mY K X G).Received i :=
  (Round.deliverOracle (spec := batchOPRFSpec mY K X G) (op := ()) (Function.Embedding.refl _)
      (Fin.cases (motive := (batchOPRFSpec mY K X G).Answer ()) () (fun _ => evals)) i,
    (Round.deliverMessage (spec := batchOPRFSpec mY K X G) (sender := 0) (receiver := 1) msg i, ()))
private theorem oprfPSIReceived_zero_eq {mY : ℕ} {K X G : Type}
    (evals₁ evals₂ : Fin mY → G) (msg₁ msg₂ : Finset G × ℕ) :
    oprfPSIReceived (K := K) (X := X) evals₁ msg₁ 0 =
      oprfPSIReceived (K := K) (X := X) evals₂ msg₂ 0 :=
  Prod.ext (Round.received_oracle_ext fun s hs => by fin_cases s <;> first | rfl | simp at hs)
    (Prod.ext (funext fun h => by simp at h) rfl)
/-- Generic OPRF-PSI protocol in `batchOPRFSpec mY K X G` for `sampleKey` and `F : K → X → G`. -/
@[expose] def oprfPSIProtocolOf {K X G : Type} [DecidableEq X] [DecidableEq G]
    (mY : ℕ) (sampleKey : ProbComp K) (F : K → X → G) :
    Protocol 2 (batchOPRFSpec mY K X G) (oprfPSISchedule mY K X G)
      (PSIIn X mY) (oprfPSICoins K) (PSIOut X) where
  sampleCoins := fun i => match i with | ⟨0, _⟩ => sampleKey | ⟨1, _⟩ => pure ()
  steps :=
    Steps.oracle (spec := batchOPRFSpec mY K X G) (op := ())
      (parties := Function.Embedding.refl (Fin 2))
      (fun s => match s with | ⟨0, _⟩ => fun st => st.2 | ⟨1, _⟩ => fun st => st.1)
      (Steps.message (sender := (0 : Fin 2)) (receiver := (1 : Fin 2)) (Msg := Finset G × ℕ)
        (fun st => ((st.1.1).image (F st.1.2), (st.1.1).card))
        (Steps.done fun i => match i with
          | ⟨0, _⟩ => fun _ => ()
          | ⟨1, _⟩ => fun st => oprfPSIReceiverOut st.1.1.1 (st.1.2 1 rfl) (st.2 rfl)))
/-- Exact execution law of `oprfPSIProtocolOf` in `batchOPRFWorld F`. -/
theorem evalWith_oprfPSIProtocolOf {K X G : Type} [Finite K] [DecidableEq X] [DecidableEq G]
    (mY : ℕ) (sampleKey : ProbComp K) (F : K → X → G) (x : (i : Fin 2) → PSIIn X mY i) :
    (oprfPSIProtocolOf mY sampleKey F).evalWith (batchOPRFWorld F) x =
      (ProbComp.eval sampleKey).map fun k =>
        (fun i => ⟨x i, oprfPSICoinsOf k i,
            oprfPSIReceived (fun j => F k (x 1 j)) ((x 0).image (F k), (x 0).card) i⟩,
          oprfPSIOutputs (F k) x) := by
  have hfin : ∀ i : Fin 2, Finite (oprfPSICoins K i) := fun i => by fin_cases i <;> infer_instance
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (oprfPSIProtocolOf mY sampleKey F).sampleCoins) =
      (ProbComp.eval sampleKey).map oprfPSICoinsOf := by
    ext c
    have hc : c = oprfPSICoinsOf (c 0) := by funext i; fin_cases i <;> [rfl; (cases c 1; rfl)]
    rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
    change (ProbComp.eval sampleKey) (c 0) * (ProbComp.eval (pure () : ProbComp Unit)) (c 1) = _
    have hc1 : c 1 = () := by cases c 1; rfl
    rw [ProbComp.eval_pure, hc1, PMF.pure_apply, ite_eq_left rfl, mul_one, tsum_eq_single (c 0)]
    · rw [ite_eq_left hc]
    · intro k hk; exact ite_eq_right fun h => hk (congrFun h 0).symm
  rw [hpi, PMF.bind_map, PMF.map]; congr 1; funext k
  have hsteps : (oprfPSIProtocolOf mY sampleKey F).steps.evalWith (batchOPRFWorld F)
        (fun i => (x i, oprfPSICoinsOf k i)) =
      PMF.pure (oprfPSIReceived (fun j => F k (x 1 j)) ((x 0).image (F k), (x 0).card)) := by
    dsimp only [oprfPSIProtocolOf]; rw [Steps.evalWith_oracle]
    simp only [batchOPRFWorld, batchOPRFFunctionality, Functionality.ofDeterministic,
      ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i =>
      Prod.ext (Round.received_oracle_ext fun s _ => by fin_cases s <;> rfl) rfl)
  dsimp only [Function.comp_def]; rw [hsteps, PMF.pure_map]
  exact congrArg PMF.pure (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl))
/-- OPRF-PSI protocol instantiated with the unit-exponent Naor–Reingold PRF `nrUnitEval g`. -/
@[expose] noncomputable def oprfPSIProtocol {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (q L mY : ℕ) [NeZero q] [Module (ZMod q) G] :=
  oprfPSIProtocolOf mY (ProbComp.uniform (NRUnitKey q L)) (nrUnitEval g)
/-- Random-function (RF) ideal-OPRF version of OPRF-PSI with uniform `R : BitString L → ZMod q`. -/
@[expose] noncomputable def rfPSIProtocol {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (q L mY : ℕ) [NeZero q] [Module (ZMod q) G] :=
  oprfPSIProtocolOf mY (ProbComp.uniform (BitString L → ZMod q)) (fun R a => R a • g)

/-! ### Section 3: Exact Correctness and Birthday Cross-Collision Bounds -/

/-- Cross-collision event: some `y j ∉ Xset` collides under `f` with some `x ∈ Xset`. -/
@[expose] def HasPSICrossCollision {X G : Type} {mY : ℕ}
    (f : X → G) (Xset : Finset X) (y : Fin mY → X) : Prop :=
  ∃ j : Fin mY, y j ∉ Xset ∧ ∃ x ∈ Xset, f (y j) = f x

/-- Decidability of `HasPSICrossCollision`. -/
instance instDecidableHasPSICrossCollision {X G : Type} [DecidableEq X] [DecidableEq G]
    {mY : ℕ} (f : X → G) (Xset : Finset X) (y : Fin mY → X) :
    Decidable (HasPSICrossCollision f Xset y) := by
  unfold HasPSICrossCollision; infer_instance

/-- Randomized-test wrapper returning `decide (HasPSICrossCollision f Xset y)` as a `PMF Bool`. -/
@[expose] noncomputable def psiCrossCollisionTest {X G : Type} [DecidableEq X] [DecidableEq G]
    {mY : ℕ} (Xset : Finset X) (y : Fin mY → X) (f : X → G) : PMF Bool :=
  PMF.pure (decide (HasPSICrossCollision f Xset y))

/-- **Unconditional zero false negatives**: `Xset ∩ Finset.univ.image y` is always a subset of
the OPRF-PSI receiver's computed set. -/
theorem oprfPSI_subset_output {X G : Type} [DecidableEq X] [DecidableEq G] {mY : ℕ}
    (f : X → G) (Xset : Finset X) (y : Fin mY → X) :
    Xset ∩ Finset.univ.image y ⊆
      (oprfPSIReceiverOut y (fun j => f (y j)) (Xset.image f, Xset.card)).1 := by
  intro a ha
  rcases Finset.mem_inter.mp ha with ⟨haX, haY⟩; rcases Finset.mem_image.mp haY with ⟨j, _, rfl⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, Finset.mem_image_of_mem f haX⟩, rfl⟩

/-- **Exact correctness outside cross-collisions**: if `¬ HasPSICrossCollision f Xset y`, then
the receiver's computed output equals `(Xset ∩ Finset.univ.image y, Xset.card)` identically. -/
theorem oprfPSI_output_eq_of_no_cross_collision {X G : Type} [DecidableEq X] [DecidableEq G]
    {mY : ℕ} (f : X → G) (Xset : Finset X) (y : Fin mY → X)
    (hnc : ¬ HasPSICrossCollision f Xset y) :
    oprfPSIReceiverOut y (fun j => f (y j)) (Xset.image f, Xset.card) =
      (Xset ∩ Finset.univ.image y, Xset.card) := by
  refine Prod.ext (Finset.Subset.antisymm ?_ (oprfPSI_subset_output f Xset y)) rfl
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
  rcases Finset.mem_filter.mp hj with ⟨_, hmem⟩
  rcases Finset.mem_image.mp hmem with ⟨x, hxX, hfx⟩
  refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem y (Finset.mem_univ j)⟩
  by_contra hnot; exact hnc ⟨j, hnot, x, hxX, hfx.symm⟩

/-- Full 2-party output equality outside cross-collisions. -/
theorem oprfPSIOutputs_eq_psiAnswer_of_no_cross_collision {X G : Type} [DecidableEq X]
    [DecidableEq G] {mY : ℕ} (f : X → G) (x : (i : Fin 2) → PSIIn X mY i)
    (hnc : ¬ HasPSICrossCollision f (x 0) (x 1)) : oprfPSIOutputs f x = psiAnswer x := by
  funext i; fin_cases i
  · rfl
  · exact oprfPSI_output_eq_of_no_cross_collision f (x 0) (x 1) hnc

/-- For prime `q` and nonzero `g` in a `ZMod q`-module, `c ↦ c • g` is injective. -/
theorem smul_injective_of_prime {G : Type} [AddCommGroup G] {q : ℕ} [Fact q.Prime]
    [Module (ZMod q) G] {g : G} (hg : g ≠ 0) :
    Function.Injective (fun c : ZMod q => c • g) := fun a b h => by
  dsimp only at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hg)

private theorem uniform_fun_eq_at_distinct {X : Type} [Fintype X] [DecidableEq X]
    {q : ℕ} [NeZero q] {a b : X} (hab : a ≠ b) :
    ((PMF.uniformOfFintype (X → ZMod q)).bind fun R => PMF.pure (decide (R a = R b))) true =
      (q : ℝ≥0∞)⁻¹ := by
  let emb : Bool ↪ X := ⟨fun t => if t then b else a, fun t₁ t₂ h => by
    cases t₁ <;> cases t₂ <;> simp_all [hab.symm]⟩
  have hmap : ((PMF.uniformOfFintype (X → ZMod q)).bind fun R =>
        PMF.pure (decide (R a = R b))) =
      ((PMF.uniformOfFintype (X → ZMod q)).map (fun R t => R (emb t))).bind fun r =>
        PMF.pure (decide (r false = r true)) := by rw [PMF.bind_map]; rfl
  rw [hmap, PMF.uniformOfFintype_pi_map_comp_embedding emb]
  let e : (Bool → ZMod q) ≃ ZMod q × ZMod q :=
    ⟨fun r => (r false, r true), fun p t => if t then p.2 else p.1,
      fun r => by funext t; cases t <;> rfl, fun _ => rfl⟩
  have he : ((PMF.uniformOfFintype (Bool → ZMod q)).bind fun r =>
        PMF.pure (decide (r false = r true))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun u =>
        (PMF.uniformOfFintype (ZMod q)).bind fun v => PMF.pure (decide (u = v)) := by
    rw [← PMF.uniformOfFintype_bind_bind_equiv e.symm
      (fun r => PMF.pure (decide (r false = r true)))]; rfl
  rw [he]; simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card]
  have hinner (u : ZMod q) :
      (∑' v : ZMod q, (q : ℝ≥0∞)⁻¹ * (PMF.pure (decide (u = v)) true)) = (q : ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_single u (fun v hv => by simp [PMF.pure_apply, Ne.symm hv])]; simp [PMF.pure_apply]
  simp_rw [hinner]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne q)) (ENNReal.natCast_ne_top q), one_mul]
/-- **Random-function birthday cross-collision bound**: under a uniform random function
`R : X → ZMod q` composed with an injective scalar map `c ↦ c • g`, the cross-collision
probability is at most `(mY * Xset.card) / q`. -/
theorem rfPSI_crossCollision_prob_le {X G : Type} [Fintype X] [DecidableEq X] [DecidableEq G]
    {q mY : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G] {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g) (Xset : Finset X) (y : Fin mY → X) :
    Game.succProbability ((PMF.uniformOfFintype (X → ZMod q)).bind fun R =>
        psiCrossCollisionTest Xset y (fun a => R a • g)) ≤
      ((mY * Xset.card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmass : ((PMF.uniformOfFintype (X → ZMod q)).bind fun R =>
        psiCrossCollisionTest Xset y (fun a => R a • g)) true ≤
      ((((mY * Xset.card : ℕ) : ℝ≥0) / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    simp only [PMF.bind_apply, psiCrossCollisionTest]
    let pairTerm (R : X → ZMod q) (p : Fin mY × X) : ℝ≥0∞ :=
      if y p.1 ∉ Xset then
        (PMF.uniformOfFintype (X → ZMod q) R) * (PMF.pure (decide (R (y p.1) = R p.2)) true)
      else 0
    have hpt (R : X → ZMod q) :
        (PMF.uniformOfFintype (X → ZMod q) R) *
            (PMF.pure (decide (HasPSICrossCollision (fun a => R a • g) Xset y)) true) ≤
          ∑ p ∈ (Finset.univ : Finset (Fin mY)) ×ˢ Xset, pairTerm R p := by
      by_cases hcc : HasPSICrossCollision (fun a => R a • g) Xset y
      · rcases hcc with ⟨j, hjnot, x, hxX, heq⟩
        have hreq : R (y j) = R x := hinj heq
        have hcc' : HasPSICrossCollision (fun a => R a • g) Xset y := ⟨j, hjnot, x, hxX, heq⟩
        have heq1 : (PMF.uniformOfFintype (X → ZMod q) R) *
            (PMF.pure (decide (HasPSICrossCollision (fun a => R a • g) Xset y)) true) =
            pairTerm R (j, x) := by simp [pairTerm, PMF.pure_apply, hjnot, hreq, hcc']
        exact heq1.le.trans (Finset.single_le_sum (f := pairTerm R) (fun _ _ => zero_le)
          (Finset.mem_product.mpr ⟨Finset.mem_univ j, hxX⟩))
      · simp [PMF.pure_apply, hcc]
    refine (tsum_le_tsum hpt).trans ?_
    rw [tsum_fintype, Finset.sum_comm]
    have hterm (p : Fin mY × X) (hp : p ∈ (Finset.univ : Finset (Fin mY)) ×ˢ Xset) :
        (∑ R : X → ZMod q, pairTerm R p) ≤ (q : ℝ≥0∞)⁻¹ := by
      dsimp only [pairTerm]
      by_cases hjnot : y p.1 ∉ Xset
      · simp only [hjnot]
        have heq := uniform_fun_eq_at_distinct (q := q)
          (show y p.1 ≠ p.2 from fun h => hjnot (h ▸ (Finset.mem_product.mp hp).2))
        rw [PMF.bind_apply, tsum_fintype] at heq; exact le_of_eq heq
      · simp [hjnot]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.coe_div hq0, div_eq_mul_inv, ENNReal.coe_natCast, ENNReal.coe_natCast]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hmass).trans_eq (ENNReal.toNNReal_coe _)
/-- **OPRF-PSI correctness error bound under `NRUnitKey`**: receiver output error probability is at
most the `NRUnitKey`-vs-RF advantage on `psiCrossCollisionTest` plus `(mY * (x 0).card) / q`. -/
theorem nrUnitPSI_error_prob_le {G : Type} [AddCommGroup G] [DecidableEq G]
    {q L mY : ℕ} [NeZero q] [Module (ZMod q) G] {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    Game.succProbability (((oprfPSIProtocol g q L mY).evalWith
          (batchOPRFWorld (nrUnitEval g)) x).map fun r => decide (r.2 1 ≠ psiAnswer x 1)) ≤
      Game.advantage
        ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
          psiCrossCollisionTest (x 0) (x 1) (nrUnitEval g k))
        ((PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
          psiCrossCollisionTest (x 0) (x 1) (fun a => R a • g)) +
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hle_cc : Game.succProbability (((oprfPSIProtocol g q L mY).evalWith
        (batchOPRFWorld (nrUnitEval g)) x).map fun r => decide (r.2 1 ≠ psiAnswer x 1)) ≤
      Game.succProbability ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
        psiCrossCollisionTest (x 0) (x 1) (nrUnitEval g k)) := by
    refine Game.succProbability_mono ?_; unfold oprfPSIProtocol
    rw [evalWith_oprfPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp, PMF.map]
    simp only [PMF.bind_apply, Function.comp_def, psiCrossCollisionTest, PMF.pure_apply]
    refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hne : oprfPSIOutputs (nrUnitEval g k) x 1 ≠ psiAnswer x 1
    · have hcc : HasPSICrossCollision (nrUnitEval g k) (x 0) (x 1) := by
        by_contra hnc
        exact hne (congrFun (oprfPSIOutputs_eq_psiAnswer_of_no_cross_collision _ x hnc) 1)
      simp [hne, hcc]
    · simp [hne]
  refine hle_cc.trans ?_
  have htri := Game.succProbability_le_add_of_advantage_le (le_refl (Game.advantage
    ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
      psiCrossCollisionTest (x 0) (x 1) (nrUnitEval g k))
    ((PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
      psiCrossCollisionTest (x 0) (x 1) (fun a => R a • g))))
  rw [add_comm] at htri
  exact htri.trans (add_le_add le_rfl (rfPSI_crossCollision_prob_le hinj (x 0) (x 1)))
/-- `PrimeOrderGroupFamily` specialization of `nrUnitPSI_error_prob_le`. -/
theorem nrUnitPSI_error_prob_family_le (F : PrimeOrderGroupFamily) (d : F.Desc) (L mY : ℕ)
    (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    Game.succProbability (((oprfPSIProtocol (F.generator d) (F.order d) L mY).evalWith
          (batchOPRFWorld (nrUnitEval (F.generator d))) x).map fun r =>
          decide (r.2 1 ≠ psiAnswer x 1)) ≤
      Game.advantage (nrUnitFnRealGame F d L (psiCrossCollisionTest (x 0) (x 1)))
        (nrFnIdealGame F d L (psiCrossCollisionTest (x 0) (x 1))) +
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  exact nrUnitPSI_error_prob_le (smul_injective_of_prime (F.generator_ne_zero d)) x

/-! ### Section 4: Computable Lazy-Sampling Receiver Simulator and OPRF-Hybrid Privacy -/

/-- First index `j : Fin mY` where `y j = a`, via `List.find?` (zero `Classical.choose`). -/
@[expose] def psiFirstIdx {α : Type} [DecidableEq α] {mY : ℕ} (y : Fin mY → α) (a : α) :
    Option (Fin mY) :=
  (List.finRange mY).find? fun j => decide (y j = a)

/-- Canonical first index of `y j` in `y : Fin mY → α` (zero `Classical.choose`). -/
@[expose] def psiCanonIdx {α : Type} [DecidableEq α] {mY : ℕ} (y : Fin mY → α) (j : Fin mY) :
    Fin mY :=
  (psiFirstIdx y (y j)).getD j

/-- Look up the OPRF tag of `z` in `evals : Fin mY → G` at its first occurrence in `y`. -/
@[expose] def psiReceiverTag {α G : Type} [DecidableEq α] [Zero G] {mY : ℕ}
    (y : Fin mY → α) (evals : Fin mY → G) (z : α) : G :=
  match psiFirstIdx y z with | some j => evals j | none => 0

private theorem psiFirstIdx_isSome_of_mem_image {α : Type} [DecidableEq α] {mY : ℕ}
    (y : Fin mY → α) {a : α} (ha : a ∈ Finset.univ.image y) : (psiFirstIdx y a).isSome := by
  rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
  rw [Option.isSome_iff_ne_none]; intro hnone
  have h := (List.find?_eq_none.mp hnone) j (List.mem_finRange j); simp at h

private theorem apply_of_psiFirstIdx_eq_some {α : Type} [DecidableEq α] {mY : ℕ}
    (y : Fin mY → α) {a : α} {j : Fin mY} (h : psiFirstIdx y a = some j) : y j = a :=
  of_decide_eq_true (List.find?_some (p := fun k : Fin mY => decide (y k = a)) h)

private theorem psiReceiverTag_of_fun {α G : Type} [DecidableEq α] [Zero G] {mY : ℕ}
    (y : Fin mY → α) (f : α → G) {z : α} (hz : z ∈ Finset.univ.image y) :
    psiReceiverTag y (fun j => f (y j)) z = f z := by
  have hsome := psiFirstIdx_isSome_of_mem_image y hz; unfold psiReceiverTag
  cases h : psiFirstIdx y z with
  | none => simp [h] at hsome
  | some j => simp [apply_of_psiFirstIdx_eq_some y h]

section HybridPrivacy

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]

/-- **Lazy-sampling receiver simulator** for OPRF-PSI (zero `Classical.choose`): samples `mY`
scalars `v` (reusing `psiCanonIdx y j` for duplicate queries) and `out.2 - out.1.card` fresh
scalars `u` for `X \ Y`. -/
@[expose] noncomputable def psiReceiverSim {X : Type} [DecidableEq X] (mY : ℕ) (K : Type)
    (y : Fin mY → X) (out : Finset X × ℕ) :
    ProbComp (PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1) := do
  let v ← ProbComp.uniform (Fin mY → ZMod q)
  let u ← ProbComp.uniform (Fin (out.2 - out.1.card) → ZMod q)
  let evals : Fin mY → G := fun j => v (psiCanonIdx y j) • g
  let T : Finset G :=
    out.1.image (psiReceiverTag y evals) ∪ Finset.univ.image (fun i => u i • g)
  return ⟨y, (), oprfPSIReceived evals (T, out.2) 1⟩

/-- All-coalition simulator for `oprfPSIProtocolOf` covering `∅`, `{0}`, `{1}`, and `Finset.univ`.
-/
@[expose] noncomputable def oprfPSISimOf {K X : Type} [DecidableEq X] (mY : ℕ)
    (sampleKey : ProbComp K) (F : K → X → G) (I : Finset (Fin 2)) :
    CoalitionSimulator (oprfPSISchedule mY K X G) (PSIIn X mY) (oprfPSICoins K) (PSIOut X) I :=
  if h1 : I = {1} then
    h1 ▸ fun xI yI => do
      let v ← psiReceiverSim g q mY K (xI ⟨1, by simp⟩) (yI ⟨1, by simp⟩)
      return singletonView v
  else if h0 : I = {0} then
    h0 ▸ fun xI _ => do
      let k ← sampleKey
      return singletonView ⟨xI ⟨0, by simp⟩, k, oprfPSIReceived (fun _ => 0) (∅, 0) 0⟩
  else if hu : I = Finset.univ then
    hu ▸ fun xI _ => do
      let k ← sampleKey
      let Xset := xI ⟨0, Finset.mem_univ _⟩; let y := xI ⟨1, Finset.mem_univ _⟩
      return fun i => ⟨xI i, oprfPSICoinsOf k i.1,
        oprfPSIReceived (fun j => F k (y j)) (Xset.image (F k), Xset.card) i.1⟩
  else
    (fin2_eq_empty_of_ne h1 h0 hu) ▸ fun _ _ => pure fun i => nomatch i.2

/-- All-coalition simulator for `oprfPSIProtocol g q L mY`. -/
@[expose] noncomputable def oprfPSISim (L mY : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (oprfPSISchedule mY (NRUnitKey q L) (BitString L) G)
      (PSIIn (BitString L) mY) (oprfPSICoins (NRUnitKey q L)) (PSIOut (BitString L)) I :=
  oprfPSISimOf g q mY (ProbComp.uniform (NRUnitKey q L)) (nrUnitEval g) I

/-- All-coalition simulator for `rfPSIProtocol g q L mY`. -/
@[expose] noncomputable def rfPSISim (L mY : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (oprfPSISchedule mY (BitString L → ZMod q) (BitString L) G)
      (PSIIn (BitString L) mY) (oprfPSICoins (BitString L → ZMod q)) (PSIOut (BitString L)) I :=
  oprfPSISimOf g q mY (ProbComp.uniform (BitString L → ZMod q)) (fun R a => R a • g) I

/-- **Exact zero-error marginal sender view privacy** for any `oprfPSIProtocolOf`. -/
theorem oprfPSI_senderView_eq_sim {K X : Type} [Finite K] [DecidableEq X] (mY : ℕ)
    (sampleKey : ProbComp K) (F : K → X → G) (x : (i : Fin 2) → PSIIn X mY i) :
    ((oprfPSIProtocolOf mY sampleKey F).evalWith (batchOPRFWorld F) x).map
        (fun r => ({0} : Finset (Fin 2)).restrict r.1) =
      ProbComp.eval (oprfPSISimOf g q mY sampleKey F {0}
        (({0} : Finset (Fin 2)).restrict x) (({0} : Finset (Fin 2)).restrict (psiAnswer x))) := by
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [evalWith_oprfPSIProtocolOf, PMF.map_comp]
  simp only [oprfPSISimOf, h01, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.map]; congr 1; funext k; dsimp only [Function.comp_def]; rw [restrict_singleton]
  exact congrArg PMF.pure (congrArg singletonView
    (PartyView.ext rfl rfl (oprfPSIReceived_zero_eq _ _ _ _)))

/-- **Exact zero-error RF-world marginal receiver view privacy**: under a uniform random function
`R : X → ZMod q`, the receiver's view in OPRF-PSI has the exact same `PMF` as `psiReceiverSim`. -/
theorem rfPSI_receiverView_eq_sim {X : Type} [Fintype X] [DecidableEq X] (mY : ℕ) (K : Type)
    (x : (i : Fin 2) → PSIIn X mY i) :
    (PMF.uniformOfFintype (X → ZMod q)).map (fun R =>
        (⟨x 1, (), oprfPSIReceived (K := K) (fun j => R (x 1 j) • g)
          ((x 0).image (fun a => R a • g), (x 0).card) 1⟩ :
          PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1)) =
      ProbComp.eval (psiReceiverSim g q mY K (x 1) (psiAnswer x 1)) := by
  let Xset : Finset X := x 0; let y : Fin mY → X := x 1
  let Y : Finset X := Finset.univ.image y; let Z : Finset X := Xset ∩ Y
  let D : Finset X := Xset \ Y
  have hcardD : Fintype.card D = Xset.card - Z.card := by
    rw [Fintype.card_coe]; change (Xset \ Y).card = Xset.card - (Xset ∩ Y).card
    have := Finset.card_sdiff_add_card_inter Xset Y; omega
  let eY : Y ↪ Fin mY :=
    ⟨fun a => (psiFirstIdx y a.1).get (psiFirstIdx_isSome_of_mem_image y a.2),
      fun a b hab => Subtype.ext (by
        have ha := apply_of_psiFirstIdx_eq_some y
          (Option.some_get (psiFirstIdx_isSome_of_mem_image y a.2)).symm
        have hb := apply_of_psiFirstIdx_eq_some y
          (Option.some_get (psiFirstIdx_isSome_of_mem_image y b.2)).symm
        dsimp only at hab; rw [← ha, hab, hb])⟩
  have hcanon (j : Fin mY) :
      psiCanonIdx y j = eY ⟨y j, Finset.mem_image_of_mem y (Finset.mem_univ j)⟩ := by
    have hsome := psiFirstIdx_isSome_of_mem_image y (Finset.mem_image_of_mem y (Finset.mem_univ j))
    dsimp only [psiCanonIdx, eY, Function.Embedding.coeFn_mk]
    cases h : psiFirstIdx y (y j) with
    | none => simp [h] at hsome
    | some j₀ => exact Option.some.inj ((Option.some_get hsome).trans h).symm
  let eD : Fin (Xset.card - Z.card) ≃ D := (Fintype.equivFinOfCardEq hcardD).symm
  let eYD : Y ⊕ D ↪ X := ⟨Sum.elim Subtype.val Subtype.val, fun p₁ p₂ h => by
    rcases p₁ with a₁ | b₁ <;> rcases p₂ with a₂ | b₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd (h ▸ a₁.2) (Finset.mem_sdiff.mp b₂.2).2
    · exact absurd (h.symm ▸ a₂.2) (Finset.mem_sdiff.mp b₁.2).2
    · exact congrArg Sum.inr (Subtype.ext h)⟩
  let build (rY : Y → ZMod q) (rD : D → ZMod q) :
      PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1 :=
    let evals : Fin mY → G := fun j => rY ⟨y j, Finset.mem_image_of_mem y (Finset.mem_univ j)⟩ • g
    ⟨y, (), oprfPSIReceived evals
      (Z.image (psiReceiverTag y evals) ∪ Finset.univ.image (fun b : D => rD b • g), Xset.card) 1⟩
  have hLHS : (PMF.uniformOfFintype (X → ZMod q)).map (fun R =>
        (⟨y, (), oprfPSIReceived (K := K) (fun j => R (y j) • g)
          (Xset.image (fun a => R a • g), Xset.card) 1⟩ :
          PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1)) =
      (PMF.uniformOfFintype (Y → ZMod q)).bind fun rY =>
        (PMF.uniformOfFintype (D → ZMod q)).map fun rD => build rY rD := by
    have hfactor (R : X → ZMod q) :
        (⟨y, (), oprfPSIReceived (K := K) (fun j => R (y j) • g)
          (Xset.image (fun a => R a • g), Xset.card) 1⟩ :
          PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1) =
        build (fun a : Y => R (eYD (.inl a))) (fun b : D => R (eYD (.inr b))) := by
      dsimp only [build, eYD, Sum.elim_inl, Sum.elim_inr]
      have himg : Xset.image (fun a => R a • g) =
          Z.image (psiReceiverTag y fun j => R (y j) • g) ∪
            Finset.univ.image (fun b : D => R b.1 • g) := by
        conv_lhs => rw [(Finset.sdiff_union_inter Xset Y).symm.trans (Finset.union_comm _ _)]
        rw [Finset.image_union]; congr 1
        · exact Finset.image_congr fun z hz =>
            (psiReceiverTag_of_fun y (fun a => R a • g) (Finset.mem_inter.mp hz).2).symm
        · ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
          exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      exact PartyView.ext rfl rfl (congrArg (fun T => oprfPSIReceived _ (T, Xset.card) 1) himg)
    calc (PMF.uniformOfFintype (X → ZMod q)).map (fun R => _)
        = ((PMF.uniformOfFintype (X → ZMod q)).map (fun R s => R (eYD s))).map (fun f =>
            build (fun a => f (.inl a)) (fun b => f (.inr b))) := by
          rw [PMF.map_comp]; congr 1; funext R; exact hfactor R
      _ = (PMF.uniformOfFintype (Y ⊕ D → ZMod q)).map (fun f =>
            build (fun a => f (.inl a)) (fun b => f (.inr b))) := by
          rw [PMF.uniformOfFintype_pi_map_comp_embedding eYD]
      _ = (PMF.uniformOfFintype (Y → ZMod q)).bind fun rY =>
            (PMF.uniformOfFintype (D → ZMod q)).map fun rD => build rY rD := by
          rw [PMF.map, ← PMF.uniformOfFintype_bind_bind_equiv
            (Equiv.sumArrowEquivProdArrow Y D (ZMod q)).symm]; rfl
  have hRHS : ProbComp.eval (psiReceiverSim g q mY K y (psiAnswer x 1)) =
      (PMF.uniformOfFintype (Y → ZMod q)).bind fun rY =>
        (PMF.uniformOfFintype (D → ZMod q)).map fun rD => build rY rD := by
    have hans : psiAnswer x 1 = (Z, Xset.card) := rfl
    rw [hans]
    simp only [psiReceiverSim, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hsim (v : Fin mY → ZMod q) (u : Fin (Xset.card - Z.card) → ZMod q) :
        (⟨y, (), oprfPSIReceived (K := K) (fun j => v (psiCanonIdx y j) • g)
          (Z.image (psiReceiverTag y fun j => v (psiCanonIdx y j) • g) ∪
            Finset.univ.image (fun i => u i • g), Xset.card) 1⟩ :
          PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1) =
        build (fun a => v (eY a)) (fun b => u (eD.symm b)) := by
      dsimp only [build]
      have hevals : (fun j : Fin mY => v (psiCanonIdx y j) • g) =
          fun j => v (eY ⟨y j, Finset.mem_image_of_mem y (Finset.mem_univ j)⟩) • g :=
        funext fun j => by rw [hcanon j]
      rw [hevals]
      refine PartyView.ext rfl rfl (congrArg (fun msg => oprfPSIReceived _ msg 1)
        (Prod.ext (congrArg (fun s : Finset G => Z.image (psiReceiverTag y fun j =>
          v (eY ⟨y j, Finset.mem_image_of_mem y (Finset.mem_univ j)⟩) • g) ∪ s) ?_) rfl))
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨eD i, by rw [Equiv.symm_apply_apply]; exact hi⟩,
        fun ⟨b, hb⟩ => ⟨eD.symm b, hb⟩⟩
    have hu_eq (rY : Y → ZMod q) :
        ((PMF.uniformOfFintype (Fin (Xset.card - Z.card) → ZMod q)).bind fun u =>
            PMF.pure (build rY (fun b => u (eD.symm b)))) =
          (PMF.uniformOfFintype (D → ZMod q)).map (build rY) := by
      rw [← PMF.uniformOfFintype_pi_map_comp_embedding eD.symm.toEmbedding, PMF.map_comp, PMF.map]
      rfl
    refine (congrArg _ (funext fun v => congrArg _ (funext fun u =>
      congrArg PMF.pure (hsim v u)))).trans ?_
    simp_rw [hu_eq]; rw [← PMF.uniformOfFintype_pi_map_comp_embedding eY, PMF.bind_map]; rfl
  exact hLHS.trans hRHS.symm
private theorem idealJoint_oprfPSISimOf_ne_receiver {K X : Type} [DecidableEq X] (mY : ℕ)
    (sampleKey : ProbComp K) (F : K → X → G) {I : Finset (Fin 2)} (h1 : I ≠ {1})
    (x : (i : Fin 2) → PSIIn X mY i) :
    ProbComp.eval (idealJoint psiFunctionality I (oprfPSISimOf g q mY sampleKey F I) x) =
      (ProbComp.eval sampleKey).map fun k =>
        (I.restrict fun i => ⟨x i, oprfPSICoinsOf k i,
          oprfPSIReceived (fun j => F k (x 1 j)) ((x 0).image (F k), (x 0).card) i⟩,
         psiAnswer x) := by
  rw [eval_idealJoint]
  simp only [psiFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_bind]
  by_cases h0 : I = {0}
  · subst h0
    simp only [oprfPSISimOf, h1, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    congr 1; funext k; refine congrArg PMF.pure (Prod.ext ?_ rfl); rw [restrict_singleton]
    exact congrArg singletonView (PartyView.ext rfl rfl (oprfPSIReceived_zero_eq _ _ _ _).symm)
  · by_cases hu : I = Finset.univ
    · subst hu
      simp only [oprfPSISimOf, h1, h0, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]; rfl
    · have hemp : I = ∅ := fin2_eq_empty_of_ne h1 h0 hu; subst hemp
      simp only [oprfPSISimOf, h1, h0, hu, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_map]
      symm; rw [PMF.map]
      refine Eq.trans ?_ (PMF.bind_const (ProbComp.eval sampleKey) _)
      congr 1; funext k; exact congrArg PMF.pure (Prod.ext (funext fun i => nomatch i.2) rfl)
private theorem idealJoint_oprfPSISimOf_receiver {K X : Type} [Fintype X] [DecidableEq X] (mY : ℕ)
    (sampleKey : ProbComp K) (F : K → X → G) (x : (i : Fin 2) → PSIIn X mY i) :
    ProbComp.eval (idealJoint psiFunctionality {1} (oprfPSISimOf g q mY sampleKey F {1}) x) =
      (PMF.uniformOfFintype (X → ZMod q)).map fun R =>
        (singletonView (⟨x 1, (), oprfPSIReceived (K := K) (fun j => R (x 1 j) • g)
          ((x 0).image (fun a => R a • g), (x 0).card) 1⟩ :
          PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1),
         psiAnswer x) := by
  rw [eval_idealJoint]
  simp only [psiFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_bind,
    oprfPSISimOf, ↓reduceDIte, ProbComp.eval_bind]
  have h1 : (({1} : Finset (Fin 2)).restrict x ⟨1, by simp⟩) = x 1 := rfl
  have h2 : (({1} : Finset (Fin 2)).restrict (psiAnswer x) ⟨1, by simp⟩) = psiAnswer x 1 := rfl
  have hbind : (ProbComp.eval (psiReceiverSim g q mY K (x 1) (psiAnswer x 1))).bind
        (fun a => PMF.pure (singletonView a)) =
      (ProbComp.eval (psiReceiverSim g q mY K (x 1) (psiAnswer x 1))).map singletonView := rfl
  rw [h1, h2, hbind, ← rfPSI_receiverView_eq_sim g q mY K x, PMF.map_comp, PMF.map_comp]; rfl
private theorem advantage_oprfPSIProtocolOf_ne_receiver_le {K X : Type} [Finite K] [DecidableEq X]
    (mY : ℕ) (sampleKey : ProbComp K) (F : K → X → G) {I : Finset (Fin 2)} (h1 : I ≠ {1})
    (x : (i : Fin 2) → PSIIn X mY i)
    (D : ProtocolDistinguisher (oprfPSIProtocolOf mY sampleKey F) I) :
    semiHonestAdvantage (oprfPSIProtocolOf mY sampleKey F) (batchOPRFWorld F) psiFunctionality I
        (oprfPSISimOf g q mY sampleKey F I) x D ≤
      Game.succProbability ((ProbComp.eval sampleKey).bind fun k =>
        psiCrossCollisionTest (x 0) (x 1) (F k)) := by
  have hreal : (oprfPSIProtocolOf mY sampleKey F).realJoint (batchOPRFWorld F) I x =
      (ProbComp.eval sampleKey).map fun k =>
        (I.restrict fun i => ⟨x i, oprfPSICoinsOf k i,
          oprfPSIReceived (fun j => F k (x 1 j)) ((x 0).image (F k), (x 0).card) i⟩,
         oprfPSIOutputs (F k) x) := by
    unfold Protocol.realJoint; rw [evalWith_oprfPSIProtocolOf, PMF.map_comp]; rfl
  unfold semiHonestAdvantage
  rw [ProbComp.eval_bind, idealJoint_oprfPSISimOf_ne_receiver g q mY sampleKey F h1 x, hreal]
  exact advantage_map_le_of_eq_of_not_bad (ProbComp.eval sampleKey) _ _
    (fun k => decide (HasPSICrossCollision (F k) (x 0) (x 1))) D
    (fun k hk => Prod.ext rfl
      (oprfPSIOutputs_eq_psiAnswer_of_no_cross_collision _ x (by simpa using hk)).symm)
private theorem advantage_oprfPSISimOf_receiver_rf_le {K X : Type} [Fintype X] [DecidableEq X]
    (mY : ℕ) (hinj : Function.Injective fun c : ZMod q => c • g)
    (sampleKey : ProbComp K) (F : K → X → G) (x : (i : Fin 2) → PSIIn X mY i)
    (D : ProtocolDistinguisher (oprfPSIProtocolOf mY sampleKey F) {1}) :
    Game.advantage
      ((ProbComp.eval (idealJoint psiFunctionality {1}
        (oprfPSISimOf g q mY sampleKey F {1}) x)).bind fun r => ProbComp.eval (D r))
      ((PMF.uniformOfFintype (X → ZMod q)).bind fun R =>
        ProbComp.eval (D (singletonView (⟨x 1, (), oprfPSIReceived (K := K) (fun j => R (x 1 j) • g)
          ((x 0).image (fun a => R a • g), (x 0).card) 1⟩ :
          PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1),
          oprfPSIOutputs (fun a => R a • g) x))) ≤
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  let Rlaw := PMF.uniformOfFintype (X → ZMod q)
  let viewR (R : X → ZMod q) := singletonView (⟨x 1, (), oprfPSIReceived (K := K)
    (fun j => R (x 1 j) • g) ((x 0).image (fun a => R a • g), (x 0).card) 1⟩ :
    PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1)
  have hrf : (Rlaw.bind fun R => ProbComp.eval (D (viewR R, oprfPSIOutputs (fun a => R a • g) x))) =
      (Rlaw.map fun R => (viewR R, oprfPSIOutputs (fun a => R a • g) x)).bind
        fun r => ProbComp.eval (D r) := by rw [PMF.bind_map]; rfl
  rw [idealJoint_oprfPSISimOf_receiver g q mY sampleKey F x, hrf]
  refine le_trans ?_ (rfPSI_crossCollision_prob_le hinj (x 0) (x 1))
  exact advantage_map_le_of_eq_of_not_bad Rlaw (fun R => (viewR R, psiAnswer x))
    (fun R => (viewR R, oprfPSIOutputs (fun a => R a • g) x))
    (fun R => decide (HasPSICrossCollision (fun a => R a • g) (x 0) (x 1))) D
    (fun R hR => Prod.ext rfl
      (oprfPSIOutputs_eq_psiAnswer_of_no_cross_collision _ x (by simpa using hR)).symm)

/-- **RF-world full `idealJoint` semi-honest privacy (all 4 coalitions)**: advantage is at most
`(mY * (x 0).card) / q` for every `I : Finset (Fin 2)`. -/
theorem semiHonestAdvantage_rfPSI_le {L mY : ℕ}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (rfPSIProtocol g q L mY) I) :
    semiHonestAdvantage (rfPSIProtocol g q L mY) (batchOPRFWorld (fun R a => R a • g))
        psiFunctionality I (rfPSISim g q L mY I) x D ≤
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  by_cases h1 : I = {1}
  · subst h1
    have hreal : ((rfPSIProtocol g q L mY).realJoint (batchOPRFWorld (fun R a => R a • g)) {1}
        x).bind (fun r => ProbComp.eval (D r)) =
        (PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
          ProbComp.eval (D (singletonView (⟨x 1, (), oprfPSIReceived (K := BitString L → ZMod q)
            (fun j => R (x 1 j) • g) ((x 0).image (fun a => R a • g), (x 0).card) 1⟩ :
            PartyView (PSIIn (BitString L) mY) (oprfPSICoins (BitString L → ZMod q))
              (oprfPSISchedule mY (BitString L → ZMod q) (BitString L) G) 1),
            oprfPSIOutputs (fun a => R a • g) x)) := by
      unfold Protocol.realJoint rfPSIProtocol
      rw [evalWith_oprfPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp, PMF.bind_map]
      congr 1; funext R; simp only [Function.comp_def, Prod.map_apply, id_eq, restrict_singleton]
    unfold semiHonestAdvantage; rw [ProbComp.eval_bind, hreal]
    exact advantage_oprfPSISimOf_receiver_rf_le g q mY hinj
      (ProbComp.uniform (BitString L → ZMod q)) (fun R a => R a • g) x D
  · exact (advantage_oprfPSIProtocolOf_ne_receiver_le g q mY
      (ProbComp.uniform (BitString L → ZMod q)) (fun R a => R a • g) h1 x D).trans (by
      rw [ProbComp.eval_uniform]; exact rfPSI_crossCollision_prob_le hinj (x 0) (x 1))

/-- `ProbComp`-valued function test induced by `(I, D)` against `oprfPSIProtocol`. -/
@[expose] noncomputable def oprfPSIPRFTestProg {L mY : ℕ} (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIProtocol g q L mY) I)
    (f : BitString L → G) : ProbComp Bool :=
  if h1 : I = {1} then
    D (h1 ▸ singletonView ⟨x 1, (),
        oprfPSIReceived (fun j => f (x 1 j)) ((x 0).image f, (x 0).card) 1⟩,
      oprfPSIOutputs f x)
  else pure (decide (HasPSICrossCollision f (x 0) (x 1)))

/-- `PMF`-valued function test `ProbComp.eval ∘ oprfPSIPRFTestProg` matching `nrUnitFnRealGame`. -/
@[expose] noncomputable def oprfPSIPRFTest {L mY : ℕ} (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIProtocol g q L mY) I)
    (f : BitString L → G) : PMF Bool :=
  ProbComp.eval (oprfPSIPRFTestProg g q I x D f)

/-- **OPRF-hybrid semi-honest privacy of `oprfPSIProtocol` (all 4 coalitions)**: bounded by the
`NRUnitKey`-vs-RF advantage on `oprfPSIPRFTest` plus `(mY * (x 0).card) / q`. -/
theorem semiHonestAdvantage_oprfPSI_le {L mY : ℕ}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIProtocol g q L mY) I) :
    semiHonestAdvantage (oprfPSIProtocol g q L mY) (batchOPRFWorld (nrUnitEval g))
        psiFunctionality I (oprfPSISim g q L mY I) x D ≤
      Game.advantage
        ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
          oprfPSIPRFTest g q I x D (nrUnitEval g k))
        ((PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
          oprfPSIPRFTest g q I x D (fun a => R a • g)) +
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  let U := PMF.uniformOfFintype (NRUnitKey q L)
  let Rlaw := PMF.uniformOfFintype (BitString L → ZMod q)
  by_cases h1 : I = {1}
  · subst h1
    let gRF : Game := Rlaw.bind fun R => oprfPSIPRFTest g q {1} x D (fun a => R a • g)
    let gNR : Game := U.bind fun k => oprfPSIPRFTest g q {1} x D (nrUnitEval g k)
    have hNR_eq : ((oprfPSIProtocol g q L mY).realJoint (batchOPRFWorld (nrUnitEval g)) {1} x).bind
        (fun r => ProbComp.eval (D r)) = gNR := by
      unfold Protocol.realJoint oprfPSIProtocol
      rw [evalWith_oprfPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp, PMF.bind_map]
      congr 1; funext k
      simp only [Function.comp_def, Prod.map_apply, id_eq, restrict_singleton, oprfPSIPRFTest,
        oprfPSIPRFTestProg, ↓reduceDIte]
    have hmid : Game.advantage
        ((ProbComp.eval (idealJoint psiFunctionality {1} (oprfPSISim g q L mY {1}) x)).bind
          fun r => ProbComp.eval (D r)) gRF ≤ ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) :=
      advantage_oprfPSISimOf_receiver_rf_le g q mY hinj
        (ProbComp.uniform (NRUnitKey q L)) (nrUnitEval g) x D
    unfold semiHonestAdvantage; rw [ProbComp.eval_bind, hNR_eq]
    exact (Game.advantage_triangle _ gRF gNR).trans
      ((add_le_add hmid (le_of_eq (Game.advantage_comm gRF gNR))).trans_eq (add_comm _ _))
  · have htest_eq (f : BitString L → G) :
        oprfPSIPRFTest g q I x D f = psiCrossCollisionTest (x 0) (x 1) f := by
      simp [oprfPSIPRFTest, oprfPSIPRFTestProg, h1, psiCrossCollisionTest]
    refine (advantage_oprfPSIProtocolOf_ne_receiver_le g q mY (ProbComp.uniform (NRUnitKey q L))
      (nrUnitEval g) h1 x D).trans ?_
    rw [ProbComp.eval_uniform]; simp_rw [htest_eq]
    have htri := Game.succProbability_le_add_of_advantage_le (le_refl (Game.advantage
      (U.bind fun k => psiCrossCollisionTest (x 0) (x 1) (nrUnitEval g k))
      (Rlaw.bind fun R => psiCrossCollisionTest (x 0) (x 1) (fun a => R a • g))))
    rw [add_comm] at htri
    exact htri.trans (add_le_add le_rfl (rfPSI_crossCollision_prob_le hinj (x 0) (x 1)))

end HybridPrivacy

/-- `PrimeOrderGroupFamily` specialization of `semiHonestAdvantage_oprfPSI_le`. -/
theorem semiHonestAdvantage_oprfPSI_family_le (F : PrimeOrderGroupFamily) (d : F.Desc)
    (L mY : ℕ) (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) L mY) I) :
    semiHonestAdvantage (oprfPSIProtocol (F.generator d) (F.order d) L mY)
        (batchOPRFWorld (nrUnitEval (F.generator d))) psiFunctionality I
        (oprfPSISim (F.generator d) (F.order d) L mY I) x D ≤
      Game.advantage
        (nrUnitFnRealGame F d L (oprfPSIPRFTest (F.generator d) (F.order d) I x D))
        (nrFnIdealGame F d L (oprfPSIPRFTest (F.generator d) (F.order d) I x D)) +
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  exact semiHonestAdvantage_oprfPSI_le (F.generator d) (F.order d)
    (smul_injective_of_prime (F.generator_ne_zero d)) I x D

/-! ### Section 5: Generic Composition Helpers and Plain-Model DDH-OT PSI -/

/-- Fixed-group counterpart of `advantage_bind_compose_ddhOTProb_refl_le`: composes any 2-party
`otSpec G`-hybrid protocol `P` satisfying `AllReflOracleRounds` with fixed-group
`ddhOTProtocol g q`, preserving the outer `semiHonestAdvantage` term. -/
theorem semiHonestAdvantage_compose_ddhOT_refl_le {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) {sc₁ : Schedule 2 (otSpec G)}
    {In Coins₁ Out : Fin 2 → Type} (P : Protocol 2 (otSpec G) sc₁ In Coins₁ Out)
    (f : Functionality 2 In Out)
    (S₁ : (I : Finset (Fin 2)) → CoalitionSimulator sc₁ In Coins₁ Out I)
    (hrefl : AllReflOracleRounds sc₁) (I : Finset (Fin 2)) (x : (i : Fin 2) → In i)
    (D : ProtocolDistinguisher (P.compose fun _ => ddhOTProtocol g q) I) :
    semiHonestAdvantage (P.compose fun _ => ddhOTProtocol g q) noOracleWorld f I
        (composeSim P (S₁ I) (fun _ => ddhOTSimAll g q)) x D ≤
      semiHonestAdvantage P (otWorld G) f I (S₁ I) x
          (composeDistinguisher P (fun _ => ddhOTSimAll g q) I x D) +
        if I = {1} then
          ∑ j ∈ Finset.range sc₁.oracleRounds,
            ddhAdvantage q g
              (roundEnvToFixedDDHDistinguisher g q (fixedDDHOTRoundEnvProg g q P I x D j))
        else 0 := by
  let env (j : ℕ) := composeRoundEnv P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
    (fun _ => ddhOTSimAll g q) I x D j
  have hcomp := semiHonestAdvantage_compose_le_sum_roundGame P (otWorld G) noOracleWorld
    (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D f S₁
  refine hcomp.trans (add_le_add le_rfl ?_)
  by_cases hI : I = {1}
  · simp only [hI, ↓reduceIte]; refine Finset.sum_le_sum fun j hj => ?_
    have hsub : nthOracleSubCoalition I sc₁ j = some {1} := by
      rw [nthOracleSubCoalition_of_allReflOracleRounds hrefl I j,
        ite_eq_left (Finset.mem_range.mp hj), hI]
    have heval : ProbComp.eval (fixedDDHOTRoundEnvProg g q P I x D j) = env j :=
      eval_composeRoundEnvProg P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
        (fun _ J q' => (ddhOTProtocol g q).eval_realJointProg noOracleWorld J q')
        (fun _ => ddhOTSimAll g q) I x D j
    change Game.advantage ((env j).bind _) ((env j).bind _) ≤ _; rw [← heval]
    exact le_of_eq (advantage_roundGame_ddhOT_receiver_eq g q hgen _ fun c hc =>
      Option.some.inj ((mem_support_composeRoundEnv_coalition_eq P (otWorld G) noOracleWorld
        (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D j
        (by rw [heval] at hc; exact hc)).symm.trans hsub))
  · simp only [hI, ↓reduceIte]; refine (Finset.sum_eq_zero fun j hj => ?_).le
    have hsub : nthOracleSubCoalition I sc₁ j = some I := by
      rw [nthOracleSubCoalition_of_allReflOracleRounds hrefl I j,
        ite_eq_left (Finset.mem_range.mp hj)]
    have heq : (env j).bind (roundGame fun op J q' =>
          ProbComp.eval (idealJoint (otWorld G op) J (ddhOTSimAll g q J) q')) =
        (env j).bind
          (roundGame fun _ J q' => (ddhOTProtocol g q).realJoint noOracleWorld J q') := by
      refine pmf_bind_congr_support _ fun r hr => ?_
      cases r with
      | inl b => rfl
      | inr c =>
        have hcI : c.coalition = I := Option.some.inj
          ((mem_support_composeRoundEnv_coalition_eq P (otWorld G) noOracleWorld
            (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D j hr).symm.trans hsub)
        simp only [roundGame, Sum.elim_inr, otWorld]
        rw [idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver g q (hcI.symm ▸ hI) c.query]
    change Game.advantage ((env j).bind _) ((env j).bind _) = 0; rw [heq, Game.advantage_self]

/-- Depth-`k` prefix-hybrid `F.DDHDistinguisher` for any `ProbComp`-valued group-function test
family `test` along input-length schedule `L : ℕ → ℕ`. -/
@[expose] noncomputable def nrFnHopDDHFamilyDistinguisher (F : PrimeOrderGroupFamily)
    (L : ℕ → ℕ) (k : ℕ)
    (test : (n : ℕ) → (d : F.Desc) → (BitString (L n) → F.Carrier d) → ProbComp Bool) :
    F.DDHDistinguisher :=
  fun n d u v w =>
    if hk : k < L n then do
      let r ← ProbComp.uniform (BitString k → ZMod (F.order d) × ZMod (F.order d))
      let α ← ProbComp.uniform (Fin (L n) → ZMod (F.order d))
      test n d (F.naorReingoldTableEval d k hk
        (fun p => F.ddhFixedURerandomize d u v w (r p).1 (r p).2) α)
    else pure false

private theorem nrFnHybridGame_zero_psi (F : PrimeOrderGroupFamily) (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    nrFnHybridGame F d L 0 test = nrFnRealGame F d L test := by
  unfold nrFnHybridGame nrFnRealGame
  relabel_uniform (fun B : BitString 0 → ZMod (F.order d) => B Fin.elim0) with α₀
  · intro _ _ h; funext x; rw [Subsingleton.elim x Fin.elim0]; exact h
  · simp [Fintype.card_pi]
  · congr 1; funext α; congr 1; funext x
    simp [PrimeOrderGroupFamily.naorReingoldHybridEval, PrimeOrderGroupFamily.naorReingoldEval,
      Subsingleton.elim (BitString.zeroExtend (d' := 0) x) Fin.elim0]

private theorem nrFnHybridGame_self_psi (F : PrimeOrderGroupFamily) (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    nrFnHybridGame F d L L test = nrFnIdealGame F d L test := by
  unfold nrFnHybridGame nrFnIdealGame; congr 1; funext B
  simp [show ∀ α : Fin L → ZMod (F.order d), F.naorReingoldHybridEval d L B α =
    fun x => B x • F.generator d from fun _ => funext fun x => by
      simp [PrimeOrderGroupFamily.naorReingoldHybridEval, BitString.zeroExtend_self],
    PMF.bind_const]

private theorem multiDDHRealTupleLaw_nrFnLevelTest_psi (F : PrimeOrderGroupFamily) (d : F.Desc)
    {L : ℕ} (k : ℕ) (hk : k < L) (test : (BitString L → F.Carrier d) → PMF Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α_k =>
      (F.multiDDHRealTupleLaw d (BitString k) α_k).bind
        (nrFnLevelTest F d k hk test (α_k • F.generator d))) = nrFnHybridGame F d L k test := by
  unfold nrFnLevelTest
  simp only [PrimeOrderGroupFamily.multiDDHRealTupleLaw, nrFnHybridGame, PMF.bind_map,
    Function.comp_def]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))
    (PMF.uniformOfFintype (BitString k → ZMod (F.order d)))]
  congr 1 with B : 1
  have hfn (α_k : ZMod (F.order d)) (α : Fin L → ZMod (F.order d)) :
      F.naorReingoldTableEval d k hk (fun i => (B i • F.generator d, (α_k * B i) • F.generator d))
        α = F.naorReingoldHybridEval d k B (Function.update α ⟨k, hk⟩ α_k) := by
    funext x
    rw [PrimeOrderGroupFamily.naorReingoldTableEval, PrimeOrderGroupFamily.naorReingoldHybridEval,
      F.naorReingoldSuffixExp_eq_mul_succ d hk (Function.update α ⟨k, hk⟩ α_k) x,
      F.naorReingoldSuffixExp_succ_update d hk α α_k x]
    simp only [Function.update_self]; cases x ⟨k, hk⟩ <;> simp [smul_smul, mul_comm, mul_left_comm]
  simp_rw [hfn]; symm; exact PMF.bind_uniformOfFintype_update (⟨k, hk⟩ : Fin L) _

private theorem multiDDHRandomTupleLaw_nrFnLevelTest_psi (F : PrimeOrderGroupFamily) (d : F.Desc)
    {L : ℕ} (k : ℕ) (hk : k < L) (test : (BitString L → F.Carrier d) → PMF Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α_k =>
      (F.multiDDHRandomTupleLaw d (BitString k)).bind
        (nrFnLevelTest F d k hk test (α_k • F.generator d))) =
      nrFnHybridGame F d L (k + 1) test := by
  unfold nrFnLevelTest; rw [PMF.bind_const]
  simp only [PrimeOrderGroupFamily.multiDDHRandomTupleLaw, nrFnHybridGame]
  relabel_uniform (fun (T : BitString k → ZMod (F.order d) × ZMod (F.order d))
      (p : BitString (k + 1)) =>
    if p (Fin.last k) then (T (Fin.init p)).2 else (T (Fin.init p)).1) with B
  · intro _ _ h; funext s
    have hf := congrFun h (Fin.snoc s false); have ht := congrFun h (Fin.snoc s true)
    simp only [Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, Fin.init_snoc] at hf ht
    exact Prod.ext hf ht
  · simp only [Fintype.card_pi, Fintype.card_prod, Finset.prod_const, Finset.card_univ, ← sq,
      ← pow_mul]; congr 1; simp [pow_succ']
  · congr 1 with α : 1; congr 1 with x : 1
    rw [PrimeOrderGroupFamily.naorReingoldTableEval, PrimeOrderGroupFamily.naorReingoldHybridEval,
      BitString.init_zeroExtend_succ, BitString.last_zeroExtend_succ hk]
    rcases Bool.eq_false_or_eq_true (x ⟨k, hk⟩) with hxk | hxk <;> simp [hxk, smul_smul, mul_comm]

private theorem advantage_bind_le_of_pointwise {α : Type} (μ : PMF α) (f g : α → Game)
    (b : α → ℝ≥0∞) (hfin : ∑' a, μ a * b a ≠ ⊤)
    (hpt : ∀ a ∈ μ.support, f a true ≤ g a true + b a ∧ g a true ≤ f a true + b a) :
    Game.advantage (μ.bind f) (μ.bind g) ≤ (∑' a, μ a * b a).toNNReal := by
  have hdir (u v : α → Game) (huv : ∀ a ∈ μ.support, u a true ≤ v a true + b a) :
      ((μ.bind u) true).toReal ≤ ((μ.bind v) true).toReal + (∑' a, μ a * b a).toReal := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) hfin]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hfin⟩) ?_
    simp only [PMF.bind_apply, ← tsum_add]
    exact tsum_le_tsum fun a => if ha : μ a = 0 then by simp [ha]
      else (mul_le_mul_of_nonneg_left (huv a ((PMF.mem_support_iff μ a).mpr ha)) zero_le).trans_eq
        (by ring)
  have h1 := hdir f g fun a ha => (hpt a ha).1; have h2 := hdir g f fun a ha => (hpt a ha).2
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  change |((μ.bind f) true).toReal - ((μ.bind g) true).toReal| ≤ (∑' a, μ a * b a).toReal
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private theorem advantage_bind_le_mul_expected_inv_order (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (c : ℕ) (f g : F.Desc → Game)
    (h : ∀ d ∈ setup.support, Game.advantage (f d) (g d) ≤ (c : ℝ≥0) / (F.order d : ℝ≥0)) :
    Game.advantage (setup.bind f) (setup.bind g) ≤
      (c : ℝ≥0) * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hfin : ∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
      (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).one_le)) zero_le).trans_eq
      (by simp [PMF.tsum_coe]))
  have hsum : (∑' d, setup d * ((c : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)) =
      (c : ℝ≥0∞) * ∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun d => by ring
  refine (advantage_bind_le_of_pointwise setup f g (fun d => (c : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)
    (hsum ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) fun d hd => ?_).trans_eq ?_
  · have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    simpa only [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv hq0] using
      Game.apply_true_le_of_advantage_le (h d hd)
  · rw [hsum, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast]
private theorem advantage_bind_le_succProbability {α : Type} (μ : PMF α) (f g h : α → Game)
    (hpt : ∀ a, Game.advantage (f a) (g a) ≤ Game.succProbability (h a)) :
    Game.advantage (μ.bind f) (μ.bind g) ≤ Game.succProbability (μ.bind h) := by
  have hsum : (∑' a, μ a * h a true) = (μ.bind h) true := (PMF.bind_apply μ h true).symm
  refine (advantage_bind_le_of_pointwise μ f g (fun a => h a true) (hsum ▸ PMF.apply_ne_top _ _)
    fun a _ => ?_).trans_eq (by rw [hsum])
  simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using
    Game.apply_true_le_of_advantage_le (hpt a)
/-- **Setup-averaged prefix-hybrid DDH bound for `NRUnitKey`** against any `ProbComp`-valued
function test family `test`. -/
theorem advantage_bind_nrUnitFn_le_sum (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (n L : ℕ) (test : (n : ℕ) → (d : F.Desc) → (BitString L → F.Carrier d) → ProbComp Bool) :
    Game.advantage
        ((setup n).bind fun d => nrUnitFnRealGame F d L (fun fn => ProbComp.eval (test n d fn)))
        ((setup n).bind fun d => nrFnIdealGame F d L (fun fn => ProbComp.eval (test n d fn))) ≤
      (∑ k ∈ Finset.range L,
        ddhFamilyAdvantage F setup (nrFnHopDDHFamilyDistinguisher F (fun _ => L) k test) n) +
      ((2 * L : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let t (d : F.Desc) (fn : BitString L → F.Carrier d) : PMF Bool := ProbComp.eval (test n d fn)
  have hunit : Game.advantage ((setup n).bind fun d => nrUnitFnRealGame F d L (t d))
      ((setup n).bind fun d => nrFnRealGame F d L (t d)) ≤
      (L : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    advantage_bind_le_mul_expected_inv_order F (setup n) L _ _ fun d _ =>
      advantage_nrUnitFn_nrFn_le F d L (t d)
  have hhyb : Game.advantage ((setup n).bind fun d => nrFnRealGame F d L (t d))
      ((setup n).bind fun d => nrFnIdealGame F d L (t d)) ≤
      (∑ k ∈ Finset.range L,
        ddhFamilyAdvantage F setup (nrFnHopDDHFamilyDistinguisher F (fun _ => L) k test) n) +
      (L : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    have h0 : ((setup n).bind fun d => nrFnHybridGame F d L 0 (t d)) =
        (setup n).bind fun d => nrFnRealGame F d L (t d) :=
      congrArg _ (funext fun d => nrFnHybridGame_zero_psi F d L (t d))
    have hL : ((setup n).bind fun d => nrFnHybridGame F d L L (t d)) =
        (setup n).bind fun d => nrFnIdealGame F d L (t d) :=
      congrArg _ (funext fun d => nrFnHybridGame_self_psi F d L (t d))
    rw [← h0, ← hL]
    refine (Game.advantage_hybrid_le_sum (fun k => (setup n).bind fun d =>
      nrFnHybridGame F d L k (t d)) L).trans ?_
    refine (Finset.sum_le_sum (g := fun k =>
        ddhFamilyAdvantage F setup (nrFnHopDDHFamilyDistinguisher F (fun _ => L) k test) n +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) fun k hk => ?_).trans_eq ?_
    · have hlt : k < L := Finset.mem_range.mp hk
      have heval_hop (d : F.Desc) (u v w : F.Carrier d) :
          ProbComp.eval (nrFnHopDDHFamilyDistinguisher F (fun _ => L) k test n d u v w) =
            (F.multiDDHRerandomizeLaw d (BitString k) u v w).bind
              (nrFnLevelTest F d k hlt (t d) u) := by
        simp only [nrFnHopDDHFamilyDistinguisher, hlt, ↓reduceDIte,
          PrimeOrderGroupFamily.multiDDHRerandomizeLaw, nrFnLevelTest, ProbComp.eval_bind,
          ProbComp.eval_uniform, PMF.bind_map, Function.comp_def, t]
      have hreal_hop : ((setup n).bind fun d => nrFnHybridGame F d L k (t d)) =
          F.ddhRealGame setup (nrFnHopDDHFamilyDistinguisher F (fun _ => L) k test) n := by
        unfold PrimeOrderGroupFamily.ddhRealGame Game.withSetup; congr 1; funext d
        rw [← multiDDHRealTupleLaw_nrFnLevelTest_psi F d k hlt (t d),
          ← F.ddhRealTupleLaw_bind_multiDDHRerandomizeLaw d (BitString k)
            (nrFnLevelTest F d k hlt (t d))]
        simp only [ddhRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, heval_hop]
        simp only [PrimeOrderGroupFamily.ddhRealTupleLaw, Bind.bind, Pure.pure, PMF.bind_bind,
          PMF.pure_bind]
      have hrand_hop : Game.advantage
            (F.ddhRandomGame setup (nrFnHopDDHFamilyDistinguisher F (fun _ => L) k test) n)
            ((setup n).bind fun d => nrFnHybridGame F d L (k + 1) (t d)) ≤
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
        refine F.advantage_bind_le_expected_inv_order (setup n) _ _ fun d => ?_
        rw [← multiDDHRandomTupleLaw_nrFnLevelTest_psi F d k hlt (t d)]
        have hrand_eq : ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
              (nrFnHopDDHFamilyDistinguisher F (fun _ => L) k test n d)) =
            (F.ddhRandomTupleLaw d).bind fun p =>
              (F.multiDDHRerandomizeLaw d (BitString k) p.1 p.2.1 p.2.2).bind
                (nrFnLevelTest F d k hlt (t d) p.1) := by
          simp only [ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, heval_hop]
          simp only [PrimeOrderGroupFamily.ddhRandomTupleLaw, Bind.bind, Pure.pure, PMF.bind_bind,
            PMF.pure_bind]
        change Game.advantage (ProbComp.eval (ddhRandomExperiment ..)) _ ≤ _; rw [hrand_eq]
        exact F.advantage_ddhRandomTupleLaw_multiDDHRerandomizeLaw_le d (BitString k)
          (nrFnLevelTest F d k hlt (t d))
      rw [hreal_hop]
      exact (Game.advantage_triangle _
        (F.ddhRandomGame setup (nrFnHopDDHFamilyDistinguisher F (fun _ => L) k test) n) _).trans
        (add_le_add le_rfl hrand_hop)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (Game.advantage_triangle _ ((setup n).bind fun d => nrFnRealGame F d L (t d)) _).trans ?_
  refine (add_le_add hunit hhyb).trans_eq ?_; push_cast; ring

/-! #### Sequential OPRF, Group-OT, and Plain-Model Fixed-Group DDH-OT PSI -/
section ComposedPSI
variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q L B mY : ℕ)
  [NeZero q] [Module (ZMod q) G]

/-- `oprfSpec`-hybrid OPRF-PSI protocol composing `oprfPSIProtocol` with `seqBatchOPRF mY`. -/
@[expose] noncomputable def oprfPSISeqOPRFProtocol :=
  (oprfPSIProtocol g q L mY).compose (fun _ => seqBatchOPRF mY (NRUnitKey q L) (BitString L) G)
/-- Composed all-coalition simulator for `oprfPSISeqOPRFProtocol`. -/
@[expose] noncomputable def oprfPSISeqOPRFSim (I : Finset (Fin 2)) :=
  composeSim (oprfPSIProtocol g q L mY) (oprfPSISim g q L mY I)
    (fun _ => seqBatchOPRFSim mY (NRUnitKey q L) (BitString L) G)
/-- Schedule of `oprfPSIGroupOTProtocol`: `mY * (L * B)` calls to `otSpec G` plus messages. -/
abbrev oprfPSIGroupOTSchedule (G : Type) (q L B mY : ℕ) : Schedule 2 (otSpec G) :=
  Schedule.compose (fun _ => fiprOPRFGroupOTSchedule G q L B)
    (Schedule.compose (fun _ => seqOPRFSchedule mY (NRUnitKey q L) (BitString L) G)
      (oprfPSISchedule mY (NRUnitKey q L) (BitString L) G))
/-- Static oracle-round count of `oprfPSIGroupOTSchedule G q L B mY` is `mY * (L * B)`. -/
theorem oracleRounds_oprfPSIGroupOTSchedule (G : Type) (q L B mY : ℕ) :
    (oprfPSIGroupOTSchedule G q L B mY).oracleRounds = mY * (L * B) := by
  unfold oprfPSIGroupOTSchedule
  rw [oracleRounds_compose_const (c := L * B) _ _
        (fun _ => oracleRounds_fiprOPRFGroupOTSchedule G q L B),
      oracleRounds_compose_const (c := mY) _ _ (fun _ => oracleRounds_seqOPRFSchedule ..),
      oracleRounds_oprfPSISchedule, mul_one, mul_comm]
/-- `AllReflOracleRounds` holds for `oprfPSIGroupOTSchedule G q L B mY`. -/
theorem allReflOracleRounds_oprfPSIGroupOTSchedule (G : Type) (q L B mY : ℕ) :
    AllReflOracleRounds (oprfPSIGroupOTSchedule G q L B mY) :=
  allReflOracleRounds_compose
    (allReflOracleRounds_compose (allReflOracleRounds_oprfPSISchedule mY _ _ _)
      fun _ => allReflOracleRounds_replicate_refl
        (spec := oprfSpec (NRUnitKey q L) (BitString L) G) mY () (Function.Embedding.refl (Fin 2))
        fun _ => rfl)
    fun _ => allReflOracleRounds_fiprOPRFGroupOTSchedule G q L B
/-- `otSpec G`-hybrid OPRF-PSI protocol composing `oprfPSISeqOPRFProtocol` with FIPR OPRF. -/
@[expose] noncomputable def oprfPSIGroupOTProtocol :=
  (oprfPSISeqOPRFProtocol g q L mY).compose (fun _ => fiprOPRFGroupOTProtocol g q L B)
/-- Composed all-coalition simulator for `oprfPSIGroupOTProtocol`. -/
@[expose] noncomputable def oprfPSIGroupOTSim (I : Finset (Fin 2)) :=
  composeSim (oprfPSISeqOPRFProtocol g q L mY) (oprfPSISeqOPRFSim g q L mY I)
    (fun _ => fiprOPRFGroupOTSim g q L B)
/-- Lift a distinguisher against `oprfPSIGroupOTProtocol` back to `oprfPSIProtocol`. -/
@[expose] noncomputable def oprfPSIGroupOTToBatchDistinguisher (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIGroupOTProtocol g q L B mY) I) :
    ProtocolDistinguisher (oprfPSIProtocol g q L mY) I :=
  composeDistinguisher (oprfPSIProtocol g q L mY)
    (fun _ => seqBatchOPRFSim mY (NRUnitKey q L) (BitString L) G) I x
    (composeDistinguisher (oprfPSISeqOPRFProtocol g q L mY)
      (fun _ => fiprOPRFGroupOTSim g q L B) I x D)
/-- Exact preservation of semi-honest advantage from `oprfPSIGroupOTProtocol` to `oprfPSIProtocol`.
-/
theorem semiHonestAdvantage_oprfPSIGroupOT_eq (hg : g ≠ 0) (hq : q ≤ 2 ^ B)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIGroupOTProtocol g q L B mY) I) :
    semiHonestAdvantage (oprfPSIGroupOTProtocol g q L B mY) (otWorld G) psiFunctionality I
        (oprfPSIGroupOTSim g q L B mY I) x D =
      semiHonestAdvantage (oprfPSIProtocol g q L mY) (batchOPRFWorld (nrUnitEval g))
        psiFunctionality I (oprfPSISim g q L mY I) x
        (oprfPSIGroupOTToBatchDistinguisher g q L B mY I x D) :=
  (semiHonestAdvantage_compose (W₁ := oprfWorld (nrUnitEval g))
    (fun _ => perfectSemiHonestPrivate_fiprOPRFGroupOT hg hq) psiFunctionality I _ x D).trans
    (semiHonestAdvantage_compose (W₁ := batchOPRFWorld (nrUnitEval g))
      (fun _ => perfectSemiHonestPrivate_seqBatchOPRF mY (nrUnitEval g)) psiFunctionality I _ x _)
/-- Plain-model fixed-group OPRF-PSI protocol over Naor–Pinkas `ddhOTProtocol g q`. -/
@[expose] noncomputable def oprfPSIDDHOTProtocol :=
  (oprfPSIGroupOTProtocol g q L B mY).compose (fun _ => ddhOTProtocol g q)
/-- Composed all-coalition simulator for `oprfPSIDDHOTProtocol`. -/
@[expose] noncomputable def oprfPSIDDHOTSim (I : Finset (Fin 2)) :=
  composeSim (oprfPSIGroupOTProtocol g q L B mY) (oprfPSIGroupOTSim g q L B mY I)
    (fun _ => ddhOTSimAll g q)
/-- Lift a distinguisher against `oprfPSIDDHOTProtocol` back to `oprfPSIProtocol`. -/
@[expose] noncomputable def oprfPSIDDHOTToBatchDistinguisher (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIDDHOTProtocol g q L B mY) I) :
    ProtocolDistinguisher (oprfPSIProtocol g q L mY) I :=
  oprfPSIGroupOTToBatchDistinguisher g q L B mY I x
    (composeDistinguisher (oprfPSIGroupOTProtocol g q L B mY) (fun _ => ddhOTSimAll g q) I x D)
/-- **Plain-model fixed-group semi-honest security of `oprfPSIDDHOTProtocol` (all 4 coalitions)**.
-/
theorem semiHonestAdvantage_oprfPSIDDHOT_le
    (hg : g ≠ 0) (hq : q ≤ 2 ^ B) (hinj : Function.Injective fun c : ZMod q => c • g)
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIDDHOTProtocol g q L B mY) I) :
    semiHonestAdvantage (oprfPSIDDHOTProtocol g q L B mY) noOracleWorld psiFunctionality I
        (oprfPSIDDHOTSim g q L B mY I) x D ≤
      Game.advantage
        ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
          oprfPSIPRFTest g q I x (oprfPSIDDHOTToBatchDistinguisher g q L B mY I x D)
            (nrUnitEval g k))
        ((PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
          oprfPSIPRFTest g q I x (oprfPSIDDHOTToBatchDistinguisher g q L B mY I x D)
            (fun a => R a • g)) + ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) +
      if I = {1} then ∑ j ∈ Finset.range (mY * (L * B)), ddhAdvantage q g
        (roundEnvToFixedDDHDistinguisher g q
          (fixedDDHOTRoundEnvProg g q (oprfPSIGroupOTProtocol g q L B mY) I x D j))
      else 0 := by
  have h1 := semiHonestAdvantage_compose_ddhOT_refl_le g q hgen
    (oprfPSIGroupOTProtocol g q L B mY) psiFunctionality (oprfPSIGroupOTSim g q L B mY)
    (allReflOracleRounds_oprfPSIGroupOTSchedule G q L B mY) I x D
  rw [oracleRounds_oprfPSIGroupOTSchedule] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [semiHonestAdvantage_oprfPSIGroupOT_eq g q L B mY hg hq I x _]
  exact semiHonestAdvantage_oprfPSI_le g q hinj I x _
end ComposedPSI

/-! #### `PrimeOrderGroupFamily` Fair-Coin Plain-Model DDH-OT PSI and `F.DDH` Corollary -/
section ProbDDHPSI
variable (F : PrimeOrderGroupFamily)

/-- Plain-model fair-coin `PrimeOrderGroupFamily` OPRF-PSI over `F.ddhOTProbProtocol`. -/
@[expose] noncomputable def oprfPSIDDHOTProbProtocol (nSec : ℕ) (d : F.Desc) (L B mY : ℕ) :=
  (oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY).compose
    (fun _ => F.ddhOTProbProtocol nSec d)
/-- Composed all-coalition simulator for `oprfPSIDDHOTProbProtocol`. -/
@[expose] noncomputable def oprfPSIDDHOTProbSim (nSec : ℕ) (d : F.Desc) (L B mY : ℕ)
    (I : Finset (Fin 2)) :=
  composeSim (oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
    (oprfPSIGroupOTSim (F.generator d) (F.order d) L B mY I) (fun _ => ddhOTProbSimAll F nSec d)
/-- Lift a distinguisher family against `oprfPSIDDHOTProbProtocol` back to `oprfPSIProtocol`. -/
@[expose] noncomputable def oprfPSIDDHOTProbToBatchDistinguisher (nSec : ℕ) (d : F.Desc)
    (L B mY : ℕ) (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIDDHOTProbProtocol F nSec d L B mY) I) :
    ProtocolDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) L mY) I :=
  oprfPSIGroupOTToBatchDistinguisher (F.generator d) (F.order d) L B mY I x
    (composeDistinguisher (oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
      (fun _ => ddhOTProbSimAll F nSec d) I x D)
/-- Depth-`k` Naor–Reingold prefix-hybrid `F.DDHDistinguisher` for `oprfPSIDDHOTProbProtocol`
along parameter schedules `L B mY : ℕ → ℕ`. -/
@[expose] noncomputable def oprfPSIDDHOTProbPRFHopDistinguisher (L B mY : ℕ → ℕ)
    (I : Finset (Fin 2))
    (x : (nSec : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L nSec)) (mY nSec) i)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (oprfPSIDDHOTProbProtocol F nSec d (L nSec) (B nSec) (mY nSec)) I)
    (k : ℕ) : F.DDHDistinguisher :=
  nrFnHopDDHFamilyDistinguisher F L k fun nSec d =>
    oprfPSIPRFTestProg (F.generator d) (F.order d) I (x nSec d)
      (oprfPSIDDHOTProbToBatchDistinguisher F nSec d (L nSec) (B nSec) (mY nSec) I
        (x nSec d) (D nSec d))
/-- Programmatic `j`-th DDH-OT round environment for `oprfPSIDDHOTProbProtocol` along parameter
schedules `L B mY : ℕ → ℕ`. -/
@[expose] noncomputable def oprfPSIDDHOTProbOTRoundEnv (L B mY : ℕ → ℕ) (I : Finset (Fin 2))
    (x : (nSec : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L nSec)) (mY nSec) i)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (oprfPSIDDHOTProbProtocol F nSec d (L nSec) (B nSec) (mY nSec)) I)
    (j nSec : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))) :=
  composeRoundEnvProg
    (oprfPSIGroupOTProtocol (F.generator d) (F.order d) (L nSec) (B nSec) (mY nSec))
    (otWorld (F.Carrier d))
    (fun _ J q => (F.ddhOTProbProtocol nSec d).realJointProg noOracleWorld J q)
    (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d) j

/-- **Concrete setup-averaged plain-model security of `oprfPSIDDHOTProbProtocol`** across all four
coalitions `I : Finset (Fin 2)`. -/
theorem advantage_oprfPSIDDHOTProb_le (setup : ℕ → PMF F.Desc) (nSec L B mY maxX : ℕ)
    (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) mY i)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B)
    (hX : ∀ d ∈ (setup nSec).support, (x nSec d 0).card ≤ maxX)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (oprfPSIDDHOTProbProtocol F n d L B mY) I) :
    setupSemiHonestAdvantage (setup nSec) (fun d => oprfPSIDDHOTProbProtocol F nSec d L B mY)
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) I
        (fun d => oprfPSIDDHOTProbSim F nSec d L B mY I) (x nSec) (D nSec) ≤
      (∑ k ∈ Finset.range L, ddhFamilyAdvantage F setup
        (oprfPSIDDHOTProbPRFHopDistinguisher F (fun _ => L) (fun _ => B) (fun _ => mY) I x D k)
        nSec) +
      ((2 * L + mY * maxX : ℕ) : ℝ≥0) * (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      if I = {1} then
        (∑ j ∈ Finset.range (mY * (L * B)), ddhFamilyAdvantage F setup
          (F.roundEnvToDDHDistinguisher
            (oprfPSIDDHOTProbOTRoundEnv F (fun _ => L) (fun _ => B) (fun _ => mY) I x D j)) nSec) +
          ((mY * (L * B) : ℕ) : ℝ≥0) * (14 / 2 ^ nSec)
      else if I = {0} then ((mY * (L * B) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have hcomp := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (mY * (L * B))
    (fun d => oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
    (fun _ => psiFunctionality) (fun d => oprfPSIGroupOTSim (F.generator d) (F.order d) L B mY)
    (fun d => le_of_eq (oracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) L B mY))
    (fun d => allReflOracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) L B mY) I x D
  refine hcomp.trans (add_le_add ?_ le_rfl)
  let Dgot (d : F.Desc) :=
    composeDistinguisher (oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
      (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d)
  let Dseq (d : F.Desc) :=
    composeDistinguisher (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
      (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B) I (x nSec d) (Dgot d)
  let Dbatch (d : F.Desc) :=
    oprfPSIDDHOTProbToBatchDistinguisher F nSec d L B mY I (x nSec d) (D nSec d)
  let testProg (n : ℕ) (d : F.Desc) :=
    oprfPSIPRFTestProg (F.generator d) (F.order d) I (x n d)
      (oprfPSIDDHOTProbToBatchDistinguisher F n d L B mY I (x n d) (D n d))
  have houter_eq : setupSemiHonestAdvantageDep (setup nSec)
      (fun d => oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
      (fun d => otWorld (F.Carrier d)) (fun _ => psiFunctionality) I
      (fun d => oprfPSIGroupOTSim (F.generator d) (F.order d) L B mY I) (x nSec) Dgot =
      Game.advantage
        ((setup nSec).bind fun d => (ProbComp.eval (idealJoint psiFunctionality I
          (oprfPSISim (F.generator d) (F.order d) L mY I) (x nSec d))).bind
          fun r => ProbComp.eval (Dbatch d r))
        ((setup nSec).bind fun d => ((oprfPSIProtocol (F.generator d) (F.order d) L mY).realJoint
          (batchOPRFWorld (nrUnitEval (F.generator d))) I (x nSec d)).bind
          fun r => ProbComp.eval (Dbatch d r)) := by
    unfold setupSemiHonestAdvantageDep; congr 1
    · refine pmf_bind_congr_support _ fun d _ => ?_
      have h1 := eval_idealJoint_composeSim_bind
        (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY) psiFunctionality I
        (oprfPSISeqOPRFSim (F.generator d) (F.order d) L mY I)
        (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B) (x nSec d) (Dgot d)
      have h2 := eval_idealJoint_composeSim_bind (oprfPSIProtocol (F.generator d) (F.order d) L mY)
        psiFunctionality I (oprfPSISim (F.generator d) (F.order d) L mY I)
        (fun _ => seqBatchOPRFSim mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d))
        (x nSec d) (Dseq d)
      dsimp only [oprfPSIGroupOTSim, Dbatch, oprfPSIDDHOTProbToBatchDistinguisher,
        oprfPSIGroupOTToBatchDistinguisher, Dseq, Dgot]
      simpa only [ProbComp.eval_bind] using h1.trans h2
    · refine pmf_bind_congr_support _ fun d hd => (Protocol.bind_realJoint_compose
        (P := oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
        (W₁ := oprfWorld (nrUnitEval (F.generator d))) (W₂ := otWorld (F.Carrier d))
        (fun _ => perfectSemiHonestPrivate_fiprOPRFGroupOT (F.generator_ne_zero d) (hB d hd))
        I (x nSec d) (Dgot d)).trans (Protocol.bind_realJoint_compose
          (P := oprfPSIProtocol (F.generator d) (F.order d) L mY)
          (W₁ := batchOPRFWorld (nrUnitEval (F.generator d)))
          (W₂ := oprfWorld (nrUnitEval (F.generator d)))
          (fun _ => perfectSemiHonestPrivate_seqBatchOPRF mY (nrUnitEval (F.generator d)))
          I (x nSec d) (Dseq d))
  rw [houter_eq]
  have hprf : Game.advantage
        ((setup nSec).bind fun d =>
          nrUnitFnRealGame F d L (fun fn => ProbComp.eval (testProg nSec d fn)))
        ((setup nSec).bind fun d =>
          nrFnIdealGame F d L (fun fn => ProbComp.eval (testProg nSec d fn))) ≤
      (∑ k ∈ Finset.range L, ddhFamilyAdvantage F setup
        (oprfPSIDDHOTProbPRFHopDistinguisher F (fun _ => L) (fun _ => B) (fun _ => mY) I x D k)
        nSec) +
      ((2 * L : ℕ) : ℝ≥0) * (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    advantage_bind_nrUnitFn_le_sum F setup nSec L testProg
  by_cases h1 : I = {1}
  · subst h1
    let mid : Game := (setup nSec).bind fun d =>
      nrFnIdealGame F d L (fun fn => ProbComp.eval (testProg nSec d fn))
    have hreal_eq : ((setup nSec).bind fun d =>
          ((oprfPSIProtocol (F.generator d) (F.order d) L mY).realJoint
            (batchOPRFWorld (nrUnitEval (F.generator d))) {1} (x nSec d)).bind
            fun r => ProbComp.eval (Dbatch d r)) =
        (setup nSec).bind fun d =>
          nrUnitFnRealGame F d L (fun fn => ProbComp.eval (testProg nSec d fn)) := by
      congr 1; funext d; unfold Protocol.realJoint oprfPSIProtocol nrUnitFnRealGame
      rw [evalWith_oprfPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp, PMF.bind_map]
      congr 1; funext k
      simp only [Function.comp_def, Prod.map_apply, id_eq, restrict_singleton, testProg,
        oprfPSIPRFTestProg, ↓reduceDIte, Dbatch]
    have hmid_le : Game.advantage ((setup nSec).bind fun d => (ProbComp.eval
          (idealJoint psiFunctionality {1} (oprfPSISim (F.generator d) (F.order d) L mY {1})
            (x nSec d))).bind fun r => ProbComp.eval (Dbatch d r)) mid ≤
        ((mY * maxX : ℕ) : ℝ≥0) * (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
      refine advantage_bind_le_mul_expected_inv_order F (setup nSec) (mY * maxX) _ _ fun d hd => ?_
      have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
      have hmul : ((mY * (x nSec d 0).card : ℕ) : ℝ≥0) ≤ ((mY * maxX : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.mul_le_mul_left mY (hX d hd)
      exact (advantage_oprfPSISimOf_receiver_rf_le (F.generator d) (F.order d) mY
        (smul_injective_of_prime (F.generator_ne_zero d))
        (ProbComp.uniform (NRUnitKey (F.order d) L)) (nrUnitEval (F.generator d))
        (x nSec d) (Dbatch d)).trans (div_le_div_of_nonneg_right hmul zero_le)
    rw [hreal_eq]; refine (Game.advantage_triangle _ mid _).trans ?_
    rw [Game.advantage_comm mid]; refine (add_le_add hmid_le hprf).trans_eq ?_; push_cast; ring
  · let gCC_NR : Game := (setup nSec).bind fun d =>
      nrUnitFnRealGame F d L (fun fn => ProbComp.eval (testProg nSec d fn))
    let gCC_RF : Game := (setup nSec).bind fun d =>
      nrFnIdealGame F d L (fun fn => ProbComp.eval (testProg nSec d fn))
    have hle_cc : Game.advantage
        ((setup nSec).bind fun d => (ProbComp.eval (idealJoint psiFunctionality I
          (oprfPSISim (F.generator d) (F.order d) L mY I) (x nSec d))).bind
          fun r => ProbComp.eval (Dbatch d r))
        ((setup nSec).bind fun d => ((oprfPSIProtocol (F.generator d) (F.order d) L mY).realJoint
          (batchOPRFWorld (nrUnitEval (F.generator d))) I (x nSec d)).bind
          fun r => ProbComp.eval (Dbatch d r)) ≤ Game.succProbability gCC_NR :=
      advantage_bind_le_succProbability (setup nSec) _ _
        (fun d => nrUnitFnRealGame F d L (fun fn => ProbComp.eval (testProg nSec d fn))) fun d => by
        have hstep := advantage_oprfPSIProtocolOf_ne_receiver_le (F.generator d) (F.order d) mY
          (ProbComp.uniform (NRUnitKey (F.order d) L)) (nrUnitEval (F.generator d)) h1 (x nSec d)
          (Dbatch d)
        unfold semiHonestAdvantage at hstep; rw [ProbComp.eval_bind, ProbComp.eval_uniform] at hstep
        refine hstep.trans_eq (congrArg Game.succProbability ?_)
        unfold nrUnitFnRealGame; congr 1; funext k
        simp [testProg, oprfPSIPRFTestProg, h1, psiCrossCollisionTest]
    have hrf_le : Game.succProbability gCC_RF ≤
        ((mY * maxX : ℕ) : ℝ≥0) * (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
      have hbind := advantage_bind_le_mul_expected_inv_order F (setup nSec) (mY * maxX)
        (fun d => nrFnIdealGame F d L (fun fn => ProbComp.eval (testProg nSec d fn)))
        (fun _ => PMF.pure false) fun d hd => by
        rw [Game.advantage_pure_false]; have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
        have heq_cc : nrFnIdealGame F d L (fun fn => ProbComp.eval (testProg nSec d fn)) =
            (PMF.uniformOfFintype (BitString L → ZMod (F.order d))).bind fun R =>
              psiCrossCollisionTest (x nSec d 0) (x nSec d 1) (fun a => R a • F.generator d) := by
          unfold nrFnIdealGame; congr 1; funext R
          simp [testProg, oprfPSIPRFTestProg, h1, psiCrossCollisionTest]
        rw [heq_cc]
        exact (rfPSI_crossCollision_prob_le (smul_injective_of_prime (F.generator_ne_zero d))
          (x nSec d 0) (x nSec d 1)).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left mY (hX d hd)) zero_le)
      simpa only [PMF.bind_const, Game.advantage_pure_false] using hbind
    refine hle_cc.trans ((Game.succProbability_le_add_of_advantage_le hprf).trans ?_)
    refine (add_le_add hrf_le le_rfl).trans_eq ?_; push_cast; ring

/-- **Asymptotic plain-model security of `oprfPSIDDHOTProbProtocol`** across all four coalitions
`I : Finset (Fin 2)` for polynomially bounded parameter schedules `L B mY maxX : ℕ → ℕ` with
`F.order d ≤ 2 ^ B nSec` and `(x nSec d 0).card ≤ maxX nSec` on `(setup nSec).support`. -/
theorem negligible_advantage_oprfPSIDDHOTProb (setup : ℕ → PMF F.Desc) (L B mY maxX : ℕ → ℕ)
    (hL : PolynomiallyBounded L) (hB_poly : PolynomiallyBounded B)
    (hmY : PolynomiallyBounded mY) (hmaxX : PolynomiallyBounded maxX) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (hB : ∀ nSec, ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B nSec)
    (hX : ∀ nSec, ∀ d ∈ (setup nSec).support, (x nSec d 0).card ≤ maxX nSec)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (oprfPSIDDHOTProbProtocol F n d (L n) (B n) (mY n)) I)
    (hDDH : F.DDH setup)
    (hPRF : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ nSec, ∀ k < L nSec,
      ddhFamilyAdvantage F setup (oprfPSIDDHOTProbPRFHopDistinguisher F L B mY I x D k) nSec ≤
        ε nSec)
    (hOT : I = {1} → ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ nSec, ∀ j < mY nSec * (L nSec * B nSec),
      ddhFamilyAdvantage F setup
        (F.roundEnvToDDHDistinguisher (oprfPSIDDHOTProbOTRoundEnv F L B mY I x D j)) nSec ≤
        ε nSec) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => oprfPSIDDHOTProbProtocol F nSec d (L nSec) (B nSec) (mY nSec))
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) I
        (fun d => oprfPSIDDHOTProbSim F nSec d (L nSec) (B nSec) (mY nSec) I)
        (x nSec) (D nSec) := by
  have hrounds : PolynomiallyBounded fun n => mY n * (L n * B n) := hmY.mul (hL.mul hB_poly)
  have hdy (c : ℕ) :
      Negligible fun n => ((mY n * (L n * B n) : ℕ) : ℝ≥0) * ((c : ℝ≥0) / 2 ^ n) := by
    refine negligible_of_le (hrounds.mul (.const c)).negligible_div_two_pow fun n => le_of_eq ?_
    push_cast; ring
  have hprf_neg : Negligible fun nSec => ∑ k ∈ Finset.range (L nSec),
      ddhFamilyAdvantage F setup (oprfPSIDDHOTProbPRFHopDistinguisher F L B mY I x D k) nSec := by
    rcases hPRF with ⟨ε, hε, hε_le⟩; exact Negligible.sum_range_of_le hL hε hε_le
  have hinv_neg : Negligible fun nSec => ((2 * L nSec + mY nSec * maxX nSec : ℕ) : ℝ≥0) *
      (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    hDDH.negligible_expected_inv_order.polynomiallyBounded_mul
      (((PolynomiallyBounded.const 2).mul hL).add (hmY.mul hmaxX))
  have hot_neg : Negligible fun nSec =>
      if I = {1} then (∑ j ∈ Finset.range (mY nSec * (L nSec * B nSec)), ddhFamilyAdvantage F setup
        (F.roundEnvToDDHDistinguisher (oprfPSIDDHOTProbOTRoundEnv F L B mY I x D j)) nSec) +
        ((mY nSec * (L nSec * B nSec) : ℕ) : ℝ≥0) * (14 / 2 ^ nSec)
      else if I = {0} then ((mY nSec * (L nSec * B nSec) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
    by_cases h1 : I = {1}
    · simp only [h1, ↓reduceIte]; rcases hOT h1 with ⟨ε, hε, hε_le⟩
      exact (Negligible.sum_range_of_le hrounds hε hε_le).add (hdy 14)
    · by_cases h0 : I = {0}
      · simp only [h0, ↓reduceIte]; exact hdy 2
      · simp only [h1, h0, ↓reduceIte]; exact negligible_zero
  refine negligible_of_le ((hprf_neg.add hinv_neg).add hot_neg) fun nSec => ?_
  exact advantage_oprfPSIDDHOTProb_le F setup nSec (L nSec) (B nSec) (mY nSec) (maxX nSec) I
    (fun _ => x nSec) (hB nSec) (hX nSec) (fun _ => D nSec)

end ProbDDHPSI

/-! ### Section 6: Unconditional End-to-End Non-Vacuity Witnesses -/

/-- Unconditional fixed-group witness on `G = ZMod 5`, `q = 5`, `g = 1`, `L = 2`, `B = 3`,
`mY = 2`. -/
example (x : (i : Fin 2) → PSIIn (BitString 2) 2 i) :
    Game.succProbability ((PMF.uniformOfFintype (BitString 2 → ZMod 5)).bind fun R =>
        psiCrossCollisionTest (x 0) (x 1) (fun a => R a • (1 : ZMod 5))) ≤
      ((2 * (x 0).card : ℕ) : ℝ≥0) / (5 : ℝ≥0) ∧
    ((oprfPSIProtocol (1 : ZMod 5) 5 2 2).evalWith
        (batchOPRFWorld (nrUnitEval (1 : ZMod 5))) x).map
        (fun r => ({0} : Finset (Fin 2)).restrict r.1) =
      ProbComp.eval (oprfPSISim (1 : ZMod 5) 5 2 2 {0}
        (({0} : Finset (Fin 2)).restrict x) (({0} : Finset (Fin 2)).restrict (psiAnswer x))) ∧
    ∀ (I : Finset (Fin 2))
      (D : ProtocolDistinguisher (oprfPSIDDHOTProtocol (1 : ZMod 5) 5 2 3 2) I),
      semiHonestAdvantage (oprfPSIDDHOTProtocol (1 : ZMod 5) 5 2 3 2) noOracleWorld
          psiFunctionality I (oprfPSIDDHOTSim (1 : ZMod 5) 5 2 3 2 I) x D ≤
        Game.advantage
          ((PMF.uniformOfFintype (NRUnitKey 5 2)).bind fun k =>
            oprfPSIPRFTest (1 : ZMod 5) 5 I x
              (oprfPSIDDHOTToBatchDistinguisher (1 : ZMod 5) 5 2 3 2 I x D)
              (nrUnitEval (1 : ZMod 5) k))
          ((PMF.uniformOfFintype (BitString 2 → ZMod 5)).bind fun R =>
            oprfPSIPRFTest (1 : ZMod 5) 5 I x
              (oprfPSIDDHOTToBatchDistinguisher (1 : ZMod 5) 5 2 3 2 I x D)
              (fun a => R a • (1 : ZMod 5))) + ((2 * (x 0).card : ℕ) : ℝ≥0) / (5 : ℝ≥0) +
        if I = {1} then ∑ j ∈ Finset.range (2 * (2 * 3)), ddhAdvantage 5 (1 : ZMod 5)
          (roundEnvToFixedDDHDistinguisher (1 : ZMod 5) 5
            (fixedDDHOTRoundEnvProg (1 : ZMod 5) 5 (oprfPSIGroupOTProtocol (1 : ZMod 5) 5 2 3 2)
              I x D j))
        else 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hg : (1 : ZMod 5) ≠ 0 := one_ne_zero
  have hinj := smul_injective_of_prime (q := 5) hg
  exact ⟨rfPSI_crossCollision_prob_le hinj (x 0) (x 1),
    oprfPSI_senderView_eq_sim (1 : ZMod 5) 5 2 _ _ x,
    fun I D => semiHonestAdvantage_oprfPSIDDHOT_le (1 : ZMod 5) 5 2 3 2
      hg (by decide) hinj (fun y => ⟨y, by simp⟩) I x D⟩

/-- Unconditional `PrimeOrderGroupFamily` witness on `schnorrGroups` at `(23, 11, 2)`,
`L = 2`, `B = 4`, `mY = 2`, `maxX = 4`. -/
example (nSec : ℕ) :
    ∃ (F : PrimeOrderGroupFamily) (d₀ : F.Desc), F = schnorrGroups ∧ F.order d₀ = 11 ∧
      ∀ (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString 2) 2 i)
        (D : (n : ℕ) → (d : F.Desc) →
          ProtocolDistinguisher (oprfPSIDDHOTProbProtocol F n d 2 4 2) {0}),
        setupSemiHonestAdvantage (PMF.pure d₀) (fun d => oprfPSIDDHOTProbProtocol F nSec d 2 4 2)
            (fun _ => noOracleWorld) (fun _ => psiFunctionality) {0}
            (fun d => oprfPSIDDHOTProbSim F nSec d 2 4 2 {0}) (x nSec) (D nSec) ≤
          (∑ k ∈ Finset.range 2, ddhFamilyAdvantage F (fun _ => PMF.pure d₀)
            (oprfPSIDDHOTProbPRFHopDistinguisher F (fun _ => 2) (fun _ => 4) (fun _ => 2) {0}
              x D k) nSec) +
          ((2 * 2 + 2 * 4 : ℕ) : ℝ≥0) * (∑' d, (PMF.pure d₀) d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          ((2 * (2 * 4) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) := by
  let d₀ : schnorrGroups.Desc :=
    ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  refine ⟨schnorrGroups, d₀, rfl, rfl, fun x D => ?_⟩
  have h := advantage_oprfPSIDDHOTProb_le schnorrGroups (fun _ => PMF.pure d₀) nSec 2 4 2 4 {0} x
    (fun d hd => by rw [PMF.support_pure, Set.mem_singleton_iff] at hd
                    exact hd ▸ (by decide : schnorrGroups.order d₀ ≤ 2 ^ 4))
    (fun d _ => (Finset.card_le_univ _).trans_eq (by decide : Fintype.card (BitString 2) = 4)) D
  simpa [show ({0} : Finset (Fin 2)) ≠ {1} by decide] using h

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
