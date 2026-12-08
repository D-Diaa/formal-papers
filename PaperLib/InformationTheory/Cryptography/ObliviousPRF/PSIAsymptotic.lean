/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.NRUnitCollision

import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Tactic.Negligible

/-!
# Asymptotic Security of OPRF-Based PSI in the Batched-OPRF Hybrid Model from DDH

This module derives the asymptotic semi-honest security of the batched-OPRF-hybrid PSI protocol
`oprfPSIProtocol` (instantiated with the unit-exponent Naor–Reingold PRF `nrUnitEval`) from the
Decisional Diffie–Hellman assumption `F.DDH setup` **alone**, replacing the uniform `Negligible`
hypotheses on PRF-hop advantages used by `PSI.negligible_advantage_oprfPSIDDHOTProb`:

* **Non-receiver coalitions** (`I ≠ {1}`) are secure statistically: the per-instance advantage is
  at most `4 * mY * |X| / q` (`semiHonestAdvantage_oprfPSI_ne_receiver_le_stat`), using the exact
  `2 / q` pairwise collision probability of `NRUnitKey` (`nrUnitEval_collision_prob_eq`).
* **Corrupted receiver** (`I = {1}`): the setup-averaged advantage is at most a statistical term
  `mY * |X| * E[1 / q]` plus the advantage of **one** oracle adversary between the word-level
  `NRUnitKey` PRF game `nrUnitWordRealGame` and the ideal random-function game, as soon as the
  adversary's interaction with a word oracle for `fn` has the law of the PSI test on `fn`
  (`advantage_oprfPSI_setup_receiver_le`). The signed difference is kept outside the expectation
  over the setup, so the PRF advantage is the advantage of one game pair, to which
  `DDH.negligible_nrUnitWordGame` applies.
* `negligible_oprfPSI_hybrid_of_DDH_of_oracle`: for every coalition, under `F.DDH setup`, if the
  corrupted-receiver test is computed by some `IsOraclePPT encBool` word adversary, the
  setup-averaged advantage is negligible. `PSIOraclePPT.lean` constructs such an adversary for
  every word-level PPT distinguisher, so that no hypothesis beyond `F.DDH setup` remains.

## References

* M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious Pseudorandom
  Functions*, TCC 2005, LNCS 3378, Springer, 2005, pp. 303–324.
* M. Naor and O. Reingold, *Number-theoretic constructions of efficient pseudo-random functions*,
  Journal of the ACM 51(2), 2004, pp. 231–262.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.ObliviousTransfer
open scoped ENNReal NNReal

/-! ### Averaging and statistical helper bounds -/

section Helpers

private theorem advantage_bind_le_of_pointwise' {α : Type} (μ : PMF α) (f g : α → Game)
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

/-- A setup-averaged advantage whose per-description advantage is at most `c / q` is at most `c`
times the expected inverse group order. -/
theorem advantage_bind_le_mul_expected_inv_order' (F : PrimeOrderGroupFamily)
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
  refine (advantage_bind_le_of_pointwise' setup f g (fun d => (c : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)
    (hsum ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) fun d hd => ?_).trans_eq ?_
  · have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    simpa only [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv hq0] using
      Game.apply_true_le_of_advantage_le (h d hd)
  · rw [hsum, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast]

private theorem advantage_map_le_of_eq_of_not_bad' {α β : Type} (p : PMF α) (f g : α → β)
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

private theorem advantage_le_succProbability_add (g₁ g₂ : Game) :
    Game.advantage g₁ g₂ ≤ Game.succProbability g₁ + Game.succProbability g₂ := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage, NNReal.coe_add, Game.coe_succProbability,
    Game.coe_succProbability]
  have h₁ := ENNReal.toReal_nonneg (a := g₁ true)
  have h₂ := ENNReal.toReal_nonneg (a := g₂ true)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Helpers

/-! ### Fixed-group OPRF-hybrid PSI bounds -/

section HybridPSI

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q : ℕ) [Fact q.Prime]
  [Module (ZMod q) G]

/-- **Statistical non-receiver privacy of `oprfPSIProtocol`**: for every coalition `I ≠ {1}`, the
advantage is at most `4 * mY * |x 0| / q`, with no pseudorandomness assumption. -/
theorem semiHonestAdvantage_oprfPSI_ne_receiver_le_stat (hg : g ≠ 0) {L mY : ℕ}
    {I : Finset (Fin 2)} (h1 : I ≠ {1}) (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIProtocol g q L mY) I) :
    semiHonestAdvantage (oprfPSIProtocol g q L mY) (batchOPRFWorld (nrUnitEval g))
        psiFunctionality I (oprfPSISim g q L mY I) x D ≤
      ((4 * (mY * (x 0).card) : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hinj := smul_injective_of_prime (q := q) hg
  refine (semiHonestAdvantage_oprfPSI_le g q hinj I x D).trans ?_
  have htest (f : BitString L → G) :
      oprfPSIPRFTest g q I x D f = psiCrossCollisionTest (x 0) (x 1) f := by
    simp [oprfPSIPRFTest, oprfPSIPRFTestProg, h1, psiCrossCollisionTest]
  simp_rw [htest]
  refine (add_le_add (advantage_le_succProbability_add _ _) le_rfl).trans ?_
  calc _ ≤ ((2 * (mY * (x 0).card) : ℕ) : ℝ≥0) / (q : ℝ≥0) +
        ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) + ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) :=
        add_le_add (add_le_add (nrUnitPSI_crossCollision_prob_le hg (x 0) (x 1))
          (rfPSI_crossCollision_prob_le hinj (x 0) (x 1))) le_rfl
    _ = _ := by rw [← add_div, ← add_div]; congr 1; push_cast; ring

/-- The real receiver game of `oprfPSIProtocol` is the `NRUnitKey` function-test game of
`oprfPSIPRFTest`. -/
theorem realJoint_bind_oprfPSI_receiver_eq {L mY : ℕ} (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIProtocol g q L mY) {1}) :
    ((oprfPSIProtocol g q L mY).realJoint (batchOPRFWorld (nrUnitEval g)) {1} x).bind
        (fun r => ProbComp.eval (D r)) =
      (PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
        oprfPSIPRFTest g q {1} x D (nrUnitEval g k) := by
  unfold Protocol.realJoint oprfPSIProtocol
  rw [evalWith_oprfPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp, PMF.bind_map]
  congr 1; funext k
  simp only [Function.comp_def, Prod.map_apply, id_eq, restrict_singleton, oprfPSIPRFTest,
    oprfPSIPRFTestProg, ↓reduceDIte]

/-- The ideal receiver game of `oprfPSIProtocol` with `oprfPSISim` is within `mY * |x 0| / q` of
the random-function test game of `oprfPSIPRFTest`. -/
theorem advantage_oprfPSI_ideal_rf_le (hg : g ≠ 0) {L mY : ℕ}
    (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (oprfPSIProtocol g q L mY) {1}) :
    Game.advantage
      ((ProbComp.eval (idealJoint psiFunctionality {1} (oprfPSISim g q L mY {1}) x)).bind
        fun r => ProbComp.eval (D r))
      ((PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
        oprfPSIPRFTest g q {1} x D (fun a => R a • g)) ≤
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hinj := smul_injective_of_prime (q := q) hg
  let K := NRUnitKey q L
  let Rlaw := PMF.uniformOfFintype (BitString L → ZMod q)
  let viewR (R : BitString L → ZMod q) := singletonView (⟨x 1, (), oprfPSIReceived (K := K)
    (fun j => R (x 1 j) • g) ((x 0).image (fun a => R a • g), (x 0).card) 1⟩ :
    PartyView (PSIIn (BitString L) mY) (oprfPSICoins K) (oprfPSISchedule mY K (BitString L) G) 1)
  have hideal : ProbComp.eval (idealJoint psiFunctionality {1} (oprfPSISim g q L mY {1}) x) =
      Rlaw.map fun R => (viewR R, psiAnswer x) := by
    rw [eval_idealJoint]
    simp only [psiFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_bind,
      oprfPSISim, oprfPSISimOf, ↓reduceDIte, ProbComp.eval_bind]
    have h1 : (({1} : Finset (Fin 2)).restrict x ⟨1, by simp⟩) = x 1 := rfl
    have h2 : (({1} : Finset (Fin 2)).restrict (psiAnswer x) ⟨1, by simp⟩) = psiAnswer x 1 := rfl
    have hbind : (ProbComp.eval (psiReceiverSim g q mY K (x 1) (psiAnswer x 1))).bind
          (fun a => PMF.pure (singletonView a)) =
        (ProbComp.eval (psiReceiverSim g q mY K (x 1) (psiAnswer x 1))).map singletonView := rfl
    rw [h1, h2, hbind, ← rfPSI_receiverView_eq_sim g q mY K x, PMF.map_comp, PMF.map_comp]; rfl
  have hrf : (Rlaw.bind fun R => oprfPSIPRFTest g q {1} x D (fun a => R a • g)) =
      (Rlaw.map fun R => (viewR R, oprfPSIOutputs (fun a => R a • g) x)).bind
        fun r => ProbComp.eval (D r) := by
    rw [PMF.bind_map]; rfl
  rw [hideal, hrf]
  refine le_trans ?_ (rfPSI_crossCollision_prob_le hinj (x 0) (x 1))
  exact advantage_map_le_of_eq_of_not_bad' Rlaw (fun R => (viewR R, psiAnswer x))
    (fun R => (viewR R, oprfPSIOutputs (fun a => R a • g) x))
    (fun R => decide (HasPSICrossCollision (fun a => R a • g) (x 0) (x 1))) D
    (fun R hR => Prod.ext rfl
      (oprfPSIOutputs_eq_psiAnswer_of_no_cross_collision _ x (by simpa using hR)).symm)

end HybridPSI

/-! ### Setup-averaged bounds and asymptotic security from `F.DDH setup` -/

section Family

variable (F : PrimeOrderGroupFamily)

/-- The interaction of a word oracle adversary with the word oracle of `fn` matches the
corrupted-receiver PSI test on `fn`. -/
@[expose] def OraclePSITestMatch (L mY : ℕ → ℕ)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    {I : Finset (Fin 2)}
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n)) I)
    (A : OracleDistinguisher) : Prop :=
  ∀ (n : ℕ) (d : F.Desc) (fn : BitString (L n) → F.Carrier d),
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
        PMF.pure (F.naorReingoldWordOracle d fn request.2)) (A n (F.encDesc d)) =
      ProbComp.eval (oprfPSIPRFTestProg (F.generator d) (F.order d) I (x n d) (D n d) fn)

/-- **Setup-averaged non-receiver bound**: for every coalition `I ≠ {1}` the setup-averaged
advantage of `oprfPSIProtocol` is at most `4 * mY * maxX * E[1 / q]`. -/
theorem advantage_oprfPSI_setup_ne_receiver_le (setup : PMF F.Desc) (L mY maxX : ℕ)
    {I : Finset (Fin 2)} (h1 : I ≠ {1})
    (x : (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) mY i)
    (hx : ∀ d, (x d 0).card ≤ maxX)
    (D : (d : F.Desc) →
      ProtocolDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) L mY) I) :
    setupSemiHonestAdvantageDep setup (fun d => oprfPSIProtocol (F.generator d) (F.order d) L mY)
        (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) I
        (fun d => oprfPSISim (F.generator d) (F.order d) L mY I) x D ≤
      ((4 * (mY * maxX) : ℕ) : ℝ≥0) * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  refine advantage_bind_le_mul_expected_inv_order' F setup _ _ _ fun d _ => ?_
  have h := semiHonestAdvantage_oprfPSI_ne_receiver_le_stat (F.generator d) (F.order d)
    (F.generator_ne_zero d) h1 (x d) (D d)
  simp only [semiHonestAdvantage, ProbComp.eval_bind] at h
  refine h.trans ?_
  gcongr
  exact hx d

/-- **Setup-averaged corrupted-receiver bound**: the setup-averaged advantage of
`oprfPSIProtocol` at `I = {1}` is at most `mY * maxX * E[1 / q]` plus the advantage of any word
adversary `A` matching the PSI test (`OraclePSITestMatch`) between `nrUnitWordRealGame` and
`F.naorReingoldWordIdealGame`. The signed difference stays outside the expectation over the
setup, so the computational term is the advantage of one game pair. -/
theorem advantage_oprfPSI_setup_receiver_le (setup : ℕ → PMF F.Desc) (L mY : ℕ → ℕ) (maxX n : ℕ)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (hx : ∀ d, (x n d 0).card ≤ maxX)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n)) {1})
    (A : OracleDistinguisher) (hA : OraclePSITestMatch F L mY x D A) :
    setupSemiHonestAdvantageDep (setup n)
        (fun d => oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n))
        (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) {1}
        (fun d => oprfPSISim (F.generator d) (F.order d) (L n) (mY n) {1}) (x n) (D n) ≤
      ((mY n * maxX : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        Game.advantage (nrUnitWordRealGame F setup L A n)
          (F.naorReingoldWordIdealGame setup L A n) := by
  let RF : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (BitString (L n) → ZMod (F.order d))).bind fun R =>
      oprfPSIPRFTest (F.generator d) (F.order d) {1} (x n d) (D n d) (fun a => R a • F.generator d)
  have hreal : ((setup n).bind fun d =>
      ((oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n)).realJoint
        (batchOPRFWorld (nrUnitEval (F.generator d))) {1} (x n d)).bind
          fun r => ProbComp.eval (D n d r)) = nrUnitWordRealGame F setup L A n := by
    simp only [nrUnitWordRealGame, PMF.monad_bind_eq_bind, realJoint_bind_oprfPSI_receiver_eq]
    exact congrArg _ (funext fun d => congrArg _ (funext fun k => (hA n d _).symm))
  have hRF : RF = F.naorReingoldWordIdealGame setup L A n := by
    simp only [RF, PrimeOrderGroupFamily.naorReingoldWordIdealGame, PMF.monad_bind_eq_bind]
    exact congrArg _ (funext fun d => congrArg _ (funext fun B => (hA n d _).symm))
  have hideal : Game.advantage ((setup n).bind fun d =>
      (ProbComp.eval (idealJoint psiFunctionality {1}
        (oprfPSISim (F.generator d) (F.order d) (L n) (mY n) {1}) (x n d))).bind
          fun r => ProbComp.eval (D n d r)) RF ≤
      ((mY n * maxX : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    refine advantage_bind_le_mul_expected_inv_order' F (setup n) _ _ _ fun d _ => ?_
    refine (advantage_oprfPSI_ideal_rf_le (F.generator d) (F.order d) (F.generator_ne_zero d)
      (x n d) (D n d)).trans ?_
    gcongr
    exact hx d
  unfold setupSemiHonestAdvantageDep
  rw [hreal]
  refine (Game.advantage_triangle _ RF _).trans (add_le_add hideal ?_)
  rw [hRF, Game.advantage_comm]

/-- **Asymptotic OPRF-hybrid PSI security from `F.DDH setup` and an oracle PPT test.** For every
coalition `I`, polynomially bounded set sizes and a polynomial-time input length `L`, if at
`I = {1}` some `IsOraclePPT encBool` word adversary computes the receiver test
(`OraclePSITestMatch`), then the setup-averaged advantage of `oprfPSIProtocol` is negligible
under `F.DDH setup`. No PRF-advantage hypothesis is assumed: the PRF step is
`DDH.negligible_nrUnitWordGame`. -/
theorem negligible_oprfPSI_hybrid_of_DDH_of_oracle {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {L mY maxX : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    (hmY : PolynomiallyBounded mY) (hmaxX : PolynomiallyBounded maxX) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (hx : ∀ n d, (x n d 0).card ≤ maxX n)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n)) I)
    (hA : I = {1} → ∃ A : OracleDistinguisher, IsOraclePPT encBool A ∧
      OraclePSITestMatch F L mY x D A) :
    Negligible fun n => setupSemiHonestAdvantageDep (setup n)
      (fun d => oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n))
      (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) I
      (fun d => oprfPSISim (F.generator d) (F.order d) (L n) (mY n) I) (x n) (D n) := by
  have hE := hDDH.negligible_expected_inv_order
  by_cases h1 : I = {1}
  · subst h1
    obtain ⟨A, hA, hmatch⟩ := hA rfl
    refine negligible_of_le ((hE.polynomiallyBounded_mul (hmY.mul hmaxX)).add
      (DDH.negligible_nrUnitWordGame hDDH hL hA)) fun n => ?_
    exact (advantage_oprfPSI_setup_receiver_le F setup L mY (maxX n) n x (hx n) D A hmatch).trans
      (by push_cast; rfl)
  · refine negligible_of_le (hE.polynomiallyBounded_mul
      ((PolynomiallyBounded.const 4).mul (hmY.mul hmaxX))) fun n => ?_
    exact (advantage_oprfPSI_setup_ne_receiver_le F (setup n) (L n) (mY n) (maxX n) h1 (x n)
      (hx n) (D n)).trans (by push_cast; rfl)

end Family

/-! ### Non-vacuity witnesses -/

/-- Unconditional `schnorrGroups` witness at `(p, q, g) = (23, 11, 2)` with `L = 1`, `mY = 1`,
`|X| ≤ 1`: the sender-side setup-averaged OPRF-hybrid advantage is at most `4 / 11 < 1`, and
`NRUnitKey` collides on two distinct inputs with probability exactly `2 / 11`. -/
example :
    ∃ d₀ : schnorrGroups.Desc, schnorrGroups.order d₀ = 11 ∧
      (∀ (x : (d : schnorrGroups.Desc) → (i : Fin 2) → PSIIn (BitString 1) 1 i),
        (∀ d, (x d 0).card ≤ 1) →
        ∀ D : (d : schnorrGroups.Desc) → ProtocolDistinguisher
          (oprfPSIProtocol (schnorrGroups.generator d) (schnorrGroups.order d) 1 1) {0},
        setupSemiHonestAdvantageDep (PMF.pure d₀)
            (fun d => oprfPSIProtocol (schnorrGroups.generator d) (schnorrGroups.order d) 1 1)
            (fun d => batchOPRFWorld (nrUnitEval (schnorrGroups.generator d)))
            (fun _ => psiFunctionality) {0}
            (fun d => oprfPSISim (schnorrGroups.generator d) (schnorrGroups.order d) 1 1 {0})
            x D ≤ 4 / 11) ∧
      ((PMF.uniformOfFintype (NRUnitKey (schnorrGroups.order d₀) 1)).bind fun k =>
        PMF.pure (decide (nrUnitEval (schnorrGroups.generator d₀) k (fun _ => false) =
          nrUnitEval (schnorrGroups.generator d₀) k (fun _ => true)))) true = 2 / 11 ∧
      (4 / 11 : ℝ≥0) < 1 := by
  let d₀ : schnorrGroups.Desc :=
    ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  have hq : schnorrGroups.order d₀ = 11 := rfl
  refine ⟨d₀, hq, fun x hx D => ?_, ?_, by norm_num⟩
  · refine (advantage_oprfPSI_setup_ne_receiver_le schnorrGroups (PMF.pure d₀) 1 1 1
      (by decide) x hx D).trans (le_of_eq ?_)
    rw [tsum_eq_single d₀ fun d hd => by simp [PMF.pure_apply, hd], PMF.pure_apply_self,
      one_mul, hq]
    norm_num [ENNReal.toNNReal_inv]
    rfl
  · rw [nrUnitEval_collision_prob_eq (schnorrGroups.generator_ne_zero d₀)
      (fun h => by simpa using congrFun h 0), hq]
    norm_num

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
