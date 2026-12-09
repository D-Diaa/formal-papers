module

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
public import CslibFrontier.Crypto.Computational.Encryption.CCA.NonAdaptive
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible

/-!
# Naor–Yung '90 Double-Encryption IND-CCA1 PKE and Dual-Key ElGamal/Chaum–Pedersen

Formalizes the Naor–Yung (STOC 1990) double-encryption paradigm for IND-CCA1 public-key encryption,
its asymptotic word-level lift to `Cslib.Crypto.Encryption.INDCCA1On`, the dual-key ElGamal
Chaum–Pedersen Sigma protocol and Fiat–Shamir NIZK instantiation, and the malleability separation
showing that plain sound ZK NIZK yields `INDCCA1On` while failing `INDCCA2On` in 1 Phase-2 query.

## Main results
* `naorYung_correct`, `naorYung_cca1_advantage_le` (tight 6-hop bound without `Q` factor),
  `naorYung_word_indcca1On` (asymptotic lift to `Encryption.INDCCA1On`).
* `dualKeyEqualPlaintextsRel_iff`, `dualKeyEqualPlaintexts_{complete,specialSoundness,specialHVZK}`,
  `dualKeyEqualPlaintexts_fiatShamirNIZK_{complete,zk_le,pok_le}`, and
  `elGamal_dualKeyEqualPlaintextsRel`.
* `naorYung_malleable_not_cca2` (`INDCCA1On ∧ ¬ INDCCA2On`) and `witness_ny90_zmod5`.

## References
* M. Naor & M. Yung, *Public-key cryptosystems provably secure against chosen ciphertext attacks*,
  STOC 1990, pp. 427–437, doi:10.1145/100216.100273.
* A. Sahai, *Non-malleable non-interactive zero knowledge and adaptive chosen-ciphertext security*,
  FOCS 1999, pp. 543–553, doi:10.1109/SFFCS.1999.814628.
* D. Chaum & T. P. Pedersen, *Wallet databases with observers*, CRYPTO 1992, LNCS 740, pp. 89–105,
  doi:10.1007/3-540-48071-4_7.
-/

public section
namespace PaperLib.InformationTheory.Cryptography.PublicKeyEncryption
open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal
private theorem pmf_bind_comm2 {α β γ δ : Type*} (a : PMF α) (b : PMF β) (c : PMF γ)
    (f : α → β → γ → PMF δ) :
    (a.bind fun x => b.bind fun y => c.bind fun z => f x y z) =
      c.bind fun z => a.bind fun x => b.bind fun y => f x y z :=
  (show (a.bind fun x => b.bind fun y => c.bind fun z => f x y z) =
      a.bind fun x => c.bind fun z => b.bind fun y => f x y z by
    congr 1; funext x; exact PMF.bind_comm b c (f x)).trans (PMF.bind_comm a c _)

private theorem advantage_triangle6 (g0 g1 g2 g3 g4 g5 g6 : Game) :
    Game.advantage g0 g6 ≤ Game.advantage g0 g1 + Game.advantage g1 g2 + Game.advantage g2 g3 +
      Game.advantage g3 g4 + Game.advantage g4 g5 + Game.advantage g5 g6 := by
  simpa only [add_assoc] using (Game.advantage_triangle g0 g1 g6).trans (add_le_add le_rfl
    ((Game.advantage_triangle g1 g2 g6).trans (add_le_add le_rfl
      ((Game.advantage_triangle g2 g3 g6).trans (add_le_add le_rfl
        ((Game.advantage_triangle g3 g4 g6).trans
          (add_le_add le_rfl (Game.advantage_triangle g4 g5 g6))))))))

/-! ## Section 1: Explicit-Coin PKE, NIZK Interface, and Concrete Naor–Yung '90 Scheme -/

/-- A public-key encryption scheme with explicit deterministic encryption coins `r : R`. -/
structure ExplicitCoinPKE (PK SK M R C : Type) where
  /-- Key generation sampling `(pk, sk)`. -/ keyGen : PMF (PK × SK)
  /-- Coin distribution for randomized encryption. -/ sampleCoins : PMF R
  /-- Deterministic encryption `Enc(pk, m; r)`. -/ encrypt : PK → M → R → C
  /-- Deterministic decryption `Dec(sk, c) ∈ Option M`. -/ decrypt : SK → C → Option M
/-- Two-stage IND-CPA adversary against an `ExplicitCoinPKE`. -/
structure CPAAdv (PK M C St : Type) where
  /-- Stage 1: given `pk`, output `((m₀, m₁), st)`. -/ choose : PK → PMF ((M × M) × St)
  /-- Stage 2: given `st` and challenge `c`, output a bit. -/ guess : St → C → PMF Bool
/-- A CRS-model NIZK proof system with simulator `(simSetup, simProve)`. -/
structure NIZKScheme (CRS Trap X W Pi : Type) where
  /-- Honest CRS generation. -/ setup : PMF CRS
  /-- Prover taking `(crs, x, w)`. -/ prove : CRS → X → W → PMF Pi
  /-- Deterministic verifier taking `(crs, x, π)`. -/ verify : CRS → X → Pi → Bool
  /-- Simulated CRS generation with trapdoor. -/ simSetup : PMF (CRS × Trap)
  /-- Witness-free proof simulator taking `(crs, trap, x)`. -/ simProve : CRS → Trap → X → PMF Pi
/-- Two-stage adaptive single-theorem zero-knowledge distinguisher for a NIZK scheme. -/
structure NIZKZKAdv (CRS X W Pi St : Type) where
  /-- Stage 1: given `crs`, output `((x, w), st)`. -/ choose : CRS → PMF ((X × W) × St)
  /-- Stage 2: given `st` and proof `π`, output a bit. -/ guess : St → Pi → PMF Bool
/-- Randomized public-key encryption scheme at the `PMF` level. -/
structure PMFPKE (PK SK M C : Type) where
  /-- Key generation sampling `(pk, sk)`. -/ keyGen : PMF (PK × SK)
  /-- Randomized encryption `Enc(pk, m)`. -/ encrypt : PK → M → PMF C
  /-- Deterministic decryption `Dec(sk, c) ∈ Option M`. -/ decrypt : SK → C → Option M

section ConcretePrimitives
variable {PK SK M R C CRS Trap X W Pi St : Type}

/-- Perfect correctness of an explicit-coin PKE over all supported key pairs and all coins. -/
@[expose] def ExplicitCoinPKE.IsCorrect (E : ExplicitCoinPKE PK SK M R C) : Prop :=
  ∀ p ∈ E.keyGen.support, ∀ m r, E.decrypt p.2 (E.encrypt p.1 m r) = some m
/-- Single-challenge IND-CPA experiment with admissibility predicate `valid`. -/
@[expose] noncomputable def ExplicitCoinPKE.cpaGameOn (valid : PK → M → M → Bool)
    (E : ExplicitCoinPKE PK SK M R C) (A : CPAAdv PK M C St) (b : Bool) : Game :=
  E.keyGen.bind fun keys => (A.choose keys.1).bind fun ch =>
    if valid keys.1 ch.1.1 ch.1.2 then
      E.sampleCoins.bind fun r => A.guess ch.2 (E.encrypt keys.1 (if b then ch.1.2 else ch.1.1) r)
    else PMF.pure false
/-- IND-CPA distinguishing advantage with admissibility predicate `valid`. -/
@[expose] noncomputable def ExplicitCoinPKE.cpaAdvOn (valid : PK → M → M → Bool)
    (E : ExplicitCoinPKE PK SK M R C) (A : CPAAdv PK M C St) : ℝ≥0 :=
  Game.advantage (E.cpaGameOn valid A false) (E.cpaGameOn valid A true)
/-- Unrestricted IND-CPA distinguishing advantage for `ExplicitCoinPKE`. -/
@[expose] noncomputable def ExplicitCoinPKE.cpaAdv (E : ExplicitCoinPKE PK SK M R C)
    (A : CPAAdv PK M C St) : ℝ≥0 := E.cpaAdvOn (fun _ _ _ => true) A
/-- Equal-plaintext NP relation: `(m, r₀, r₁)` witnesses that `(c₀, c₁)` encrypts `m`. -/
@[expose] def nyEqualRel (E : ExplicitCoinPKE PK SK M R C) :
    (M × R × R) → (PK × PK × C × C) → Prop
  | (m, r₀, r₁), (pk₀, pk₁, c₀, c₁) => c₀ = E.encrypt pk₀ m r₀ ∧ c₁ = E.encrypt pk₁ m r₁

/-- Under `E.IsCorrect`, any statement in `nyEqualRel E` decrypts identically under both keys. -/
theorem nyEqualRel_decrypt_eq {E : ExplicitCoinPKE PK SK M R C} (hE : E.IsCorrect)
    {pk₀ pk₁ : PK} {sk₀ sk₁ : SK} (h0 : (pk₀, sk₀) ∈ E.keyGen.support)
    (h1 : (pk₁, sk₁) ∈ E.keyGen.support) {c₀ c₁ : C}
    (hw : ∃ w, nyEqualRel E w (pk₀, pk₁, c₀, c₁)) : E.decrypt sk₀ c₀ = E.decrypt sk₁ c₁ := by
  obtain ⟨⟨m, r₀, r₁⟩, rfl, rfl⟩ := hw; rw [hE (pk₀, sk₀) h0 m r₀, hE (pk₁, sk₁) h1 m r₁]

/-- Differing decryptions under supported keys certify non-membership in `nyEqualRel E`. -/
theorem not_exists_nyEqualRel_of_decrypt_ne {E : ExplicitCoinPKE PK SK M R C} (hE : E.IsCorrect)
    {pk₀ pk₁ : PK} {sk₀ sk₁ : SK} (h0 : (pk₀, sk₀) ∈ E.keyGen.support)
    (h1 : (pk₁, sk₁) ∈ E.keyGen.support) {c₀ c₁ : C}
    (hne : E.decrypt sk₀ c₀ ≠ E.decrypt sk₁ c₁) : ¬ ∃ w, nyEqualRel E w (pk₀, pk₁, c₀, c₁) :=
  fun hw => hne (nyEqualRel_decrypt_eq hE h0 h1 hw)

/-- Perfect completeness of a NIZK proof system for relation `Rel : W → X → Prop`. -/
@[expose] def NIZKScheme.IsComplete (N : NIZKScheme CRS Trap X W Pi) (Rel : W → X → Prop) : Prop :=
  ∀ crs ∈ N.setup.support, ∀ x w, Rel w x → ∀ π ∈ (N.prove crs x w).support, N.verify crs x π = true
/-- Witness-validity condition for a single-theorem adaptive ZK distinguisher. -/
@[expose] def NIZKZKAdv.IsValid (Rel : W → X → Prop) (D : NIZKZKAdv CRS X W Pi St) : Prop :=
  ∀ crs p, p ∈ (D.choose crs).support → Rel p.1.2 p.1.1
/-- Real single-theorem adaptive ZK game: honest CRS and honest proof. -/
@[expose] noncomputable def NIZKScheme.zkRealGame (N : NIZKScheme CRS Trap X W Pi)
    (D : NIZKZKAdv CRS X W Pi St) : Game :=
  N.setup.bind fun crs => (D.choose crs).bind fun ch =>
    (N.prove crs ch.1.1 ch.1.2).bind fun π => D.guess ch.2 π
/-- Simulated single-theorem adaptive ZK game: simulated CRS and simulated proof. -/
@[expose] noncomputable def NIZKScheme.zkSimGame (N : NIZKScheme CRS Trap X W Pi)
    (D : NIZKZKAdv CRS X W Pi St) : Game :=
  N.simSetup.bind fun ct => (D.choose ct.1).bind fun ch =>
    (N.simProve ct.1 ct.2 ch.1.1).bind fun π => D.guess ch.2 π
/-- Single-theorem adaptive zero-knowledge advantage. -/
@[expose] noncomputable def NIZKScheme.zkAdv (N : NIZKScheme CRS Trap X W Pi)
    (D : NIZKZKAdv CRS X W Pi St) : ℝ≥0 := Game.advantage (N.zkRealGame D) (N.zkSimGame D)
/-- CRS indistinguishability advantage between `N.setup` and the CRS marginal of `N.simSetup`. -/
@[expose] noncomputable def NIZKScheme.crsIndistAdv (N : NIZKScheme CRS Trap X W Pi)
    (D : CRS → PMF Bool) : ℝ≥0 := Game.advantage (N.setup.bind D) (N.simSetup.bind fun ct => D ct.1)
/-- Adaptive soundness game: output `some (x, π)` with `verify = true` and `¬ ∃ w, Rel w x`. -/
@[expose] noncomputable def NIZKScheme.soundnessGame (N : NIZKScheme CRS Trap X W Pi)
    (Rel : W → X → Prop) (B : CRS → PMF (Option (X × Pi))) : Game :=
  open Classical in
  N.setup.bind fun crs => (B crs).bind fun
    | none => PMF.pure false
    | some (x, π) => PMF.pure (N.verify crs x π && decide (¬ ∃ w, Rel w x))
/-- Adaptive soundness advantage: success probability in `N.soundnessGame Rel B`. -/
@[expose] noncomputable def NIZKScheme.soundnessAdv (N : NIZKScheme CRS Trap X W Pi)
    (Rel : W → X → Prop) (B : CRS → PMF (Option (X × Pi))) : ℝ≥0 :=
  Game.succProbability (N.soundnessGame Rel B)
/-- Perfect correctness of a `PMFPKE`. -/
@[expose] def PMFPKE.IsCorrect (P : PMFPKE PK SK M C) : Prop :=
  ∀ keys ∈ P.keyGen.support, ∀ m, ∀ ct ∈ (P.encrypt keys.1 m).support, P.decrypt keys.2 ct = some m

/-- The Naor–Yung '90 double-encryption PKE scheme `naorYungPKE E N`. -/
@[expose] noncomputable def naorYungPKE (E : ExplicitCoinPKE PK SK M R C)
    (N : NIZKScheme CRS Trap (PK × PK × C × C) (M × R × R) Pi) :
    PMFPKE (PK × PK × CRS) (SK × PK × PK × CRS) M (C × C × Pi) where
  keyGen := E.keyGen.bind fun k0 => E.keyGen.bind fun k1 => N.setup.bind fun crs =>
    PMF.pure ((k0.1, k1.1, crs), (k0.2, k0.1, k1.1, crs))
  encrypt pk m := E.sampleCoins.bind fun r0 => E.sampleCoins.bind fun r1 =>
    let c0 := E.encrypt pk.1 m r0; let c1 := E.encrypt pk.2.1 m r1
    (N.prove pk.2.2 (pk.1, pk.2.1, c0, c1) (m, r0, r1)).bind fun π => PMF.pure (c0, c1, π)
  decrypt sk ct :=
    if N.verify sk.2.2.2 (sk.2.1, sk.2.2.1, ct.1, ct.2.1) ct.2.2 then E.decrypt sk.1 ct.1 else none

/-- **Correctness of Naor–Yung '90** (`naorYung_correct`). -/
theorem naorYung_correct (E : ExplicitCoinPKE PK SK M R C)
    (N : NIZKScheme CRS Trap (PK × PK × C × C) (M × R × R) Pi)
    (hE : E.IsCorrect) (hN : N.IsComplete (nyEqualRel E)) : (naorYungPKE E N).IsCorrect := by
  intro keys hkeys m ct hct
  simp only [naorYungPKE, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hct
  obtain ⟨k0, hk0, k1, _, crs, hcrs, rfl⟩ := hkeys; obtain ⟨r0, _, r1, _, π, hπ, rfl⟩ := hct
  simp only [naorYungPKE, hN crs hcrs _ _ ⟨rfl, rfl⟩ π hπ, ↓reduceIte]; exact hE k0 hk0 m r0

end ConcretePrimitives
/-! ## Section 2: Concrete Naor–Yung '90 Theorem 3.1 (Tight 6-Hop IND-CCA1 Bound) -/
section DetOracleUntilBad
variable {Q Ans α : Type}
/-- Run a `ProbOracleComp` with deterministic oracle `o : Q → Ans` and continuation `next`. -/
@[expose] noncomputable def runDetOracle (o : Q → Ans) (prog : ProbOracleComp (fun _ : Q => Ans) α)
    (next : α → Game) : Game :=
  (ProbOracleComp.runWith (fun q (s : Unit) => PMF.pure (o q, s)) prog ()).bind
    fun out => next out.1
/-- Stateful finder oracle answering with `o` and recording the first query with `isBad q`. -/
@[expose] noncomputable def runFirstBad (o : Q → Ans) (isBad : Q → Bool)
    (prog : ProbOracleComp (fun _ : Q => Ans) α) (init : Option Q) : PMF (Option Q) :=
  (ProbOracleComp.runWith
    (fun q (s : Option Q) => PMF.pure (o q, s.or (if isBad q then some q else none)))
    prog init).map Prod.snd
/-- Boolean event that `runFirstBad` recorded a bad query. -/
@[expose] noncomputable def badQueryGame (o : Q → Ans) (isBad : Q → Bool)
    (prog : ProbOracleComp (fun _ : Q => Ans) α) : Game :=
  (runFirstBad o isBad prog none).map Option.isSome
private theorem runWith_det_inl {σ : Type} (o : Q → Ans) (upd : Q → σ → σ) (m : ℕ)
    (k : probOracleSpec (fun _ : Q => Ans) (Sum.inl m) → ProbOracleComp (fun _ : Q => Ans) α)
    (s : σ) :
    ProbOracleComp.runWith (fun q t => PMF.pure (o q, upd q t))
      (OracleComp.query (Sum.inl m) >>= k) s =
      (PMF.uniformOfFintype (Fin (m + 1))).bind fun x =>
        ProbOracleComp.runWith (fun q t => PMF.pure (o q, upd q t)) (k x) s := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]; rfl
private theorem runWith_det_inr {σ : Type} (o : Q → Ans) (upd : Q → σ → σ) (q : Q)
    (k : probOracleSpec (fun _ : Q => Ans) (Sum.inr q) → ProbOracleComp (fun _ : Q => Ans) α)
    (s : σ) :
    ProbOracleComp.runWith (fun q t => PMF.pure (o q, upd q t))
      (OracleComp.query (Sum.inr q) >>= k) s =
      ProbOracleComp.runWith (fun q t => PMF.pure (o q, upd q t)) (k (o q)) (upd q s) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler_inr,
    StateT.run_bind]; simp only [StateT.run, PMF.monad_bind_eq_bind, PMF.pure_bind]
private theorem runFirstBad_some_isSome (o : Q → Ans) (isBad : Q → Bool)
    (prog : ProbOracleComp (fun _ : Q => Ans) α) (q₀ : Q) :
    ((runFirstBad o isBad prog (some q₀)).map Option.isSome) true = 1 := by
  induction prog using OracleComp.induction with
  | pure a => simp [runFirstBad, ProbOracleComp.runWith_pure]
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]; rcases q with m | q
    · rw [runFirstBad, runWith_det_inl, PMF.map_bind, PMF.map_bind, PMF.bind_apply]
      change ∑' x, _ * ((runFirstBad o isBad (k x) (some q₀)).map Option.isSome) true = 1
      simp_rw [ih, mul_one, PMF.tsum_coe]
    · rw [runFirstBad, runWith_det_inr]; exact ih (o q)
private theorem runFirstBad_support_isBad (o : Q → Ans) (isBad : Q → Bool)
    (prog : ProbOracleComp (fun _ : Q => Ans) α) :
    ∀ init : Option Q, (∀ q₀, init = some q₀ → isBad q₀ = true) →
      ∀ r ∈ (runFirstBad o isBad prog init).support, ∀ q₀, r = some q₀ → isBad q₀ = true := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro init hinit r hr q₀ hq₀
    simp only [runFirstBad, ProbOracleComp.runWith_pure, PMF.support_map, Set.mem_image,
      PMF.mem_support_pure_iff] at hr
    obtain ⟨_, rfl, rfl⟩ := hr; exact hinit q₀ hq₀
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]; rcases q with m | q
    · intro init hinit r hr q₀ hq₀
      rw [runFirstBad, runWith_det_inl, PMF.map_bind, PMF.mem_support_bind_iff] at hr
      obtain ⟨x, _, hx⟩ := hr; exact ih x init hinit r hx q₀ hq₀
    · intro init hinit r hr q₀ hq₀
      rw [runFirstBad, runWith_det_inr] at hr
      refine ih (o q) _ (fun q₁ hq₁ => ?_) r hr q₀ hq₀
      cases init with
      | some q₂ => cases hq₁; exact hinit q₁ rfl
      | none =>
        by_cases hb : isBad q = true
        · simp only [Option.none_or, hb, ↓reduceIte, Option.some.injEq] at hq₁; exact hq₁ ▸ hb
        · simp [hb] at hq₁

/-- Tight query-count-free identical-until-bad bound for deterministic oracles. -/
theorem runDetOracle_le_add_badQueryGame (o₁ o₂ : Q → Ans) (isBad : Q → Bool)
    (hagree : ∀ q, isBad q = false → o₁ q = o₂ q)
    (prog : ProbOracleComp (fun _ : Q => Ans) α) (next : α → Game) (b : Bool) :
    (runDetOracle o₁ prog next b ≤
      runDetOracle o₂ prog next b + badQueryGame o₁ isBad prog true) ∧
    (runDetOracle o₂ prog next b ≤
      runDetOracle o₁ prog next b + badQueryGame o₁ isBad prog true) := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp only [runDetOracle, ProbOracleComp.runWith_pure, PMF.pure_bind]
    exact ⟨le_self_add, le_self_add⟩
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]; rcases q with m | q
    · rw [runDetOracle, runDetOracle, badQueryGame, runFirstBad, runWith_det_inl, runWith_det_inl,
        runWith_det_inl, PMF.bind_bind, PMF.bind_bind, PMF.map_bind, PMF.map_bind]
      simp only [PMF.bind_apply]
      have step : ∀ f g : Fin (m + 1) → ℝ≥0∞,
          (∀ x, f x ≤ g x + badQueryGame o₁ isBad (k x) true) →
          ∑' x, (PMF.uniformOfFintype (Fin (m + 1))) x * f x ≤
            ∑' x, (PMF.uniformOfFintype (Fin (m + 1))) x * g x +
            ∑' x, (PMF.uniformOfFintype (Fin (m + 1))) x * badQueryGame o₁ isBad (k x) true :=
        fun f g h => (tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) zero_le).trans_eq
          (by simp only [mul_add, tsum_add])
      exact ⟨step _ _ fun x => (ih x).1, step _ _ fun x => (ih x).2⟩
    · rw [runDetOracle, runDetOracle, badQueryGame, runFirstBad, runWith_det_inr, runWith_det_inr,
        runWith_det_inr]; dsimp only [Option.none_or]
      by_cases hb : isBad q = true
      · simp only [hb, ↓reduceIte]
        rw [show ((ProbOracleComp.runWith (fun q' (s : Option Q) =>
              PMF.pure (o₁ q', s.or (if isBad q' then some q' else none))) (k (o₁ q))
              (some q)).map Prod.snd).map Option.isSome true = 1 from
            runFirstBad_some_isSome o₁ isBad (k (o₁ q)) q]
        exact ⟨le_add_of_le_right (PMF.coe_le_one _ _), le_add_of_le_right (PMF.coe_le_one _ _)⟩
      · simp only [Bool.not_eq_true] at hb
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hagree q hb]; exact ih (o₂ q)

end DetOracleUntilBad

/-- A concrete non-adaptive CCA1 adversary against `naorYungPKE E N`. -/
structure NYCCA1Adv (PK C CRS Pi M St : Type) where
  /-- Phase 1: given `(pk₀, pk₁, crs)` and a decryption oracle, output `((m₀, m₁), st)`. -/
  choose : PK × PK × CRS → ProbOracleComp (fun _ : C × C × Pi => Option M) ((M × M) × St)
  /-- Phase 2: given saved state `st` and challenge ciphertext `(c₀, c₁, π)`, output a bit. -/
  guess : St → C × C × Pi → PMF Bool

section NYReductions
variable {PK SK M R C CRS Trap Pi St : Type}
  (valid : PK → M → M → Bool) (E : ExplicitCoinPKE PK SK M R C)
  (N : NIZKScheme CRS Trap (PK × PK × C × C) (M × R × R) Pi) (A : NYCCA1Adv PK C CRS Pi M St)

/-- Phase-1 decryption oracle using key `sk₀` (index 0) and NIZK verification. -/
@[expose] def nyOracle0 (pk₀ pk₁ : PK) (crs : CRS) (sk₀ : SK) : C × C × Pi → Option M :=
  fun ct => if N.verify crs (pk₀, pk₁, ct.1, ct.2.1) ct.2.2 then E.decrypt sk₀ ct.1 else none
/-- Alternate Phase-1 decryption oracle using key `sk₁` (index 1) and NIZK verification. -/
@[expose] def nyOracle1 (pk₀ pk₁ : PK) (crs : CRS) (sk₁ : SK) : C × C × Pi → Option M :=
  fun ct => if N.verify crs (pk₀, pk₁, ct.1, ct.2.1) ct.2.2 then E.decrypt sk₁ ct.2.1 else none
/-- Concrete non-adaptive IND-CCA1 experiment with per-key admissibility predicate `valid`. -/
@[expose] noncomputable def nyCCA1GameOn (b : Bool) : Game :=
  E.keyGen.bind fun k0 => E.keyGen.bind fun k1 => N.setup.bind fun crs =>
    runDetOracle (nyOracle0 E N k0.1 k1.1 crs k0.2) (A.choose (k0.1, k1.1, crs)) fun ch =>
      if valid k0.1 ch.1.1 ch.1.2 && valid k1.1 ch.1.1 ch.1.2 then
        let m := if b then ch.1.2 else ch.1.1
        E.sampleCoins.bind fun r0 => E.sampleCoins.bind fun r1 =>
          let c0 := E.encrypt k0.1 m r0; let c1 := E.encrypt k1.1 m r1
          (N.prove crs (k0.1, k1.1, c0, c1) (m, r0, r1)).bind fun π => A.guess ch.2 (c0, c1, π)
      else PMF.pure false
/-- Unrestricted concrete non-adaptive IND-CCA1 experiment for `naorYungPKE E N`. -/
@[expose] noncomputable def nyCCA1Game (b : Bool) : Game :=
  nyCCA1GameOn (fun _ _ _ => true) E N A b
/-- Non-adaptive IND-CCA1 distinguishing advantage with admissibility predicate `valid`. -/
@[expose] noncomputable def nyCCA1AdvantageOn : ℝ≥0 :=
  Game.advantage (nyCCA1GameOn valid E N A false) (nyCCA1GameOn valid E N A true)
/-- Unrestricted non-adaptive IND-CCA1 distinguishing advantage against `naorYungPKE E N`. -/
@[expose] noncomputable def nyCCA1Advantage : ℝ≥0 :=
  nyCCA1AdvantageOn (fun _ _ _ => true) E N A

/-- Adaptive single-theorem ZK distinguisher for challenge branch `b` (Hop 0↔1 / Hop 5↔6). -/
@[expose] noncomputable def nyZKAdvOn (b : Bool) :
    NIZKZKAdv CRS (PK × PK × C × C) (M × R × R) Pi (Bool × St × C × C) where
  choose crs := E.keyGen.bind fun k0 => E.keyGen.bind fun k1 =>
    (ProbOracleComp.runWith (fun q (s : Unit) => PMF.pure (nyOracle0 E N k0.1 k1.1 crs k0.2 q, s))
      (A.choose (k0.1, k1.1, crs)) ()).bind fun out =>
        let ch := out.1; let m := if b then ch.1.2 else ch.1.1
        let v := valid k0.1 ch.1.1 ch.1.2 && valid k1.1 ch.1.1 ch.1.2
        E.sampleCoins.bind fun r0 => E.sampleCoins.bind fun r1 =>
          let c0 := E.encrypt k0.1 m r0; let c1 := E.encrypt k1.1 m r1
          PMF.pure (((k0.1, k1.1, c0, c1), (m, r0, r1)), (v, ch.2, c0, c1))
  guess st π := if st.1 then A.guess st.2.1 (st.2.2.1, st.2.2.2, π) else PMF.pure false
/-- `nyZKAdvOn` always outputs a valid witness in `nyEqualRel E`. -/
theorem nyZKAdvOn_isValid (b : Bool) : (nyZKAdvOn valid E N A b).IsValid (nyEqualRel E) := by
  intro crs p hp
  simp only [nyZKAdvOn, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
  obtain ⟨k0, _, k1, _, out, _, r0, _, r1, _, rfl⟩ := hp; exact ⟨rfl, rfl⟩
/-- Unified IND-CPA adversary: `useFirst = false` challenges `pk₁` (Hop 1↔2) and `useFirst = true`
challenges `pk₀` (Hop 3↔4). -/
@[expose] noncomputable def nyCPAAdvOn (useFirst : Bool) :
    CPAAdv PK M C (Bool × St × PK × PK × CRS × Trap × C) where
  choose pkc := E.keyGen.bind fun ko => N.simSetup.bind fun ct =>
    let pk0 := if useFirst then pkc else ko.1; let pk1 := if useFirst then ko.1 else pkc
    let o := if useFirst then nyOracle1 E N pk0 pk1 ct.1 ko.2 else nyOracle0 E N pk0 pk1 ct.1 ko.2
    (ProbOracleComp.runWith (fun q (s : Unit) => PMF.pure (o q, s))
      (A.choose (pk0, pk1, ct.1)) ()).bind fun out =>
        let ch := out.1; E.sampleCoins.bind fun ro =>
          let co := E.encrypt ko.1 (if useFirst then ch.1.2 else ch.1.1) ro
          PMF.pure (ch.1, (valid ko.1 ch.1.1 ch.1.2, ch.2, pk0, pk1, ct.1, ct.2, co))
  guess st cc :=
    let (vo, ast, pk0, pk1, crs, trap, co) := st
    let c0 := if useFirst then cc else co; let c1 := if useFirst then co else cc
    if vo then (N.simProve crs trap (pk0, pk1, c0, c1)).bind fun π => A.guess ast (c0, c1, π)
    else PMF.pure false
/-- Bad-query predicate: verification passes yet decryptions under `sk₀` and `sk₁` disagree. -/
@[expose] def nyBadQuery [DecidableEq M] (pk₀ pk₁ : PK) (sk₀ sk₁ : SK) (crs : CRS)
    (ct : C × C × Pi) : Bool :=
  N.verify crs (pk₀, pk₁, ct.1, ct.2.1) ct.2.2 && decide (E.decrypt sk₀ ct.1 ≠ E.decrypt sk₁ ct.2.1)
/-- Soundness adversary `B_snd` (no query-count factor). -/
@[expose] noncomputable def nySoundnessAdv [DecidableEq M] :
    CRS → PMF (Option ((PK × PK × C × C) × Pi)) := fun crs =>
  E.keyGen.bind fun k0 => E.keyGen.bind fun k1 =>
    (runFirstBad (nyOracle0 E N k0.1 k1.1 crs k0.2) (nyBadQuery E N k0.1 k1.1 k0.2 k1.2 crs)
      (A.choose (k0.1, k1.1, crs)) none).map fun
        | none => none
        | some ct => some ((k0.1, k1.1, ct.1, ct.2.1), ct.2.2)
/-- CRS distinguisher `B_crs` testing whether Phase 1 triggers a bad query under `crs`. -/
@[expose] noncomputable def nyCRSAdv [DecidableEq M] : CRS → PMF Bool := fun crs =>
  (nySoundnessAdv E N A crs).map Option.isSome

private noncomputable def nyHybrid (useOracle1 b0 b1 : Bool) : Game :=
  E.keyGen.bind fun k0 => E.keyGen.bind fun k1 => N.simSetup.bind fun ct =>
    let oracle := if useOracle1 then nyOracle1 E N k0.1 k1.1 ct.1 k1.2
      else nyOracle0 E N k0.1 k1.1 ct.1 k0.2
    runDetOracle oracle (A.choose (k0.1, k1.1, ct.1)) fun ch =>
      if valid k0.1 ch.1.1 ch.1.2 && valid k1.1 ch.1.1 ch.1.2 then
        let m0 := if b0 then ch.1.2 else ch.1.1; let m1 := if b1 then ch.1.2 else ch.1.1
        E.sampleCoins.bind fun r0 => E.sampleCoins.bind fun r1 =>
          let c0 := E.encrypt k0.1 m0 r0; let c1 := E.encrypt k1.1 m1 r1
          (N.simProve ct.1 ct.2 (k0.1, k1.1, c0, c1)).bind fun π => A.guess ch.2 (c0, c1, π)
      else PMF.pure false
private theorem nyCCA1GameOn_eq_zkReal (b : Bool) :
    nyCCA1GameOn valid E N A b = N.zkRealGame (nyZKAdvOn valid E N A b) := by
  simp only [nyCCA1GameOn, NIZKScheme.zkRealGame, nyZKAdvOn, runDetOracle, PMF.bind_bind,
    PMF.pure_bind]; rw [pmf_bind_comm2]
  congr 1; funext crs; congr 1; funext k0; congr 1; funext k1; congr 1; funext out
  cases valid k0.1 out.1.1.1 out.1.1.2 && valid k1.1 out.1.1.1 out.1.1.2 <;> simp [PMF.bind_const]
private theorem nyHybrid_eq_zkSim (b : Bool) :
    nyHybrid valid E N A false b b = N.zkSimGame (nyZKAdvOn valid E N A b) := by
  simp only [nyHybrid, NIZKScheme.zkSimGame, nyZKAdvOn, runDetOracle, Bool.false_eq_true,
    ↓reduceIte, PMF.bind_bind, PMF.pure_bind]; rw [pmf_bind_comm2]
  congr 1; funext ct; congr 1; funext k0; congr 1; funext k1; congr 1; funext out
  cases valid k0.1 out.1.1.1 out.1.1.2 && valid k1.1 out.1.1.1 out.1.1.2 <;> simp [PMF.bind_const]
private theorem nyHybrid_eq_cpa1 (b : Bool) :
    nyHybrid valid E N A false false b = E.cpaGameOn valid (nyCPAAdvOn valid E N A false) b := by
  simp only [nyHybrid, ExplicitCoinPKE.cpaGameOn, nyCPAAdvOn, runDetOracle, Bool.false_eq_true,
    ↓reduceIte, PMF.bind_bind, PMF.pure_bind]; rw [PMF.bind_comm E.keyGen E.keyGen]
  congr 1; funext k1; congr 1; funext k0; congr 1; funext ct; congr 1; funext out
  cases valid k0.1 out.1.1.1 out.1.1.2 <;> cases valid k1.1 out.1.1.1 out.1.1.2 <;>
    simp [PMF.bind_const]
private theorem nyHybrid_eq_cpa0 (b : Bool) :
    nyHybrid valid E N A true b true = E.cpaGameOn valid (nyCPAAdvOn valid E N A true) b := by
  simp only [nyHybrid, ExplicitCoinPKE.cpaGameOn, nyCPAAdvOn, runDetOracle, ↓reduceIte,
    PMF.bind_bind, PMF.pure_bind]
  congr 1; funext k0; congr 1; funext k1; congr 1; funext ct; congr 1; funext out
  cases valid k0.1 out.1.1.1 out.1.1.2 <;> cases valid k1.1 out.1.1.1 out.1.1.2 <;>
    first | (simp [PMF.bind_const]; done) | exact PMF.bind_comm E.sampleCoins E.sampleCoins _
private theorem nySoundnessGame_eq_crsSetup [DecidableEq M] (hE : E.IsCorrect) :
    N.soundnessGame (nyEqualRel E) (nySoundnessAdv E N A) = N.setup.bind (nyCRSAdv E N A) := by
  classical
  unfold NIZKScheme.soundnessGame nyCRSAdv nySoundnessAdv; congr 1; funext crs
  simp only [PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.map_comp, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support E.keyGen _ _ fun k0 hk0 => ?_
  refine Probability.PMF.bind_congr_on_support E.keyGen _ _ fun k1 hk1 => ?_
  rw [PMF.map]; refine Probability.PMF.bind_congr_on_support _ _ _ fun res hres => ?_
  cases res with
  | none => rfl
  | some ct =>
    have hbad : nyBadQuery E N k0.1 k1.1 k0.2 k1.2 crs ct = true :=
      runFirstBad_support_isBad _ _ _ none (fun _ h => by cases h) (some ct) hres ct rfl
    simp only [nyBadQuery, Bool.and_eq_true, decide_eq_true_eq] at hbad
    simp [hbad.1, not_exists_nyEqualRel_of_decrypt_ne hE hk0 hk1 hbad.2]
private theorem advantage_nyHybrid_oracle_switch [DecidableEq M] (hE : E.IsCorrect)
    (b0 b1 : Bool) :
    Game.advantage (nyHybrid valid E N A false b0 b1) (nyHybrid valid E N A true b0 b1) ≤
      N.crsIndistAdv (nyCRSAdv E N A) + N.soundnessAdv (nyEqualRel E) (nySoundnessAdv E N A) := by
  let μ : PMF ((PK × SK) × (PK × SK) × (CRS × Trap)) :=
    E.keyGen.bind fun k0 => E.keyGen.bind fun k1 => N.simSetup.bind fun ct => PMF.pure (k0, k1, ct)
  let nextOf : (PK × SK) × (PK × SK) × (CRS × Trap) → ((M × M) × St) → Game :=
    fun ⟨k0, k1, ct⟩ ch =>
      if valid k0.1 ch.1.1 ch.1.2 && valid k1.1 ch.1.1 ch.1.2 then
        let m0 := if b0 then ch.1.2 else ch.1.1; let m1 := if b1 then ch.1.2 else ch.1.1
        E.sampleCoins.bind fun r0 => E.sampleCoins.bind fun r1 =>
          let c0 := E.encrypt k0.1 m0 r0; let c1 := E.encrypt k1.1 m1 r1
          (N.simProve ct.1 ct.2 (k0.1, k1.1, c0, c1)).bind fun π => A.guess ch.2 (c0, c1, π)
      else PMF.pure false
  have hG0 : nyHybrid valid E N A false b0 b1 = μ.bind fun x => runDetOracle
      (nyOracle0 E N x.1.1 x.2.1.1 x.2.2.1 x.1.2) (A.choose (x.1.1, x.2.1.1, x.2.2.1)) (nextOf x) :=
    by simp [nyHybrid, μ, nextOf, PMF.bind_bind]
  have hG1 : nyHybrid valid E N A true b0 b1 = μ.bind fun x => runDetOracle
      (nyOracle1 E N x.1.1 x.2.1.1 x.2.2.1 x.2.1.2) (A.choose (x.1.1, x.2.1.1, x.2.2.1))
        (nextOf x) := by simp [nyHybrid, μ, nextOf, PMF.bind_bind]
  have hErr : (μ.bind fun x => badQueryGame (nyOracle0 E N x.1.1 x.2.1.1 x.2.2.1 x.1.2)
      (nyBadQuery E N x.1.1 x.2.1.1 x.1.2 x.2.1.2 x.2.2.1) (A.choose (x.1.1, x.2.1.1, x.2.2.1))) =
      N.simSetup.bind (fun ct => nyCRSAdv E N A ct.1) := by
    simp only [μ, badQueryGame, nyCRSAdv, nySoundnessAdv, PMF.bind_bind, PMF.pure_bind,
      PMF.map_bind, PMF.map_comp]; rw [pmf_bind_comm2]
    congr 1; funext ct; congr 1; funext k0; congr 1; funext k1; congr 1; funext res
    cases res <;> rfl
  have hbound := Game.advantage_bind_le_succProbability_bind μ _ _ _ fun x =>
    runDetOracle_le_add_badQueryGame
      (nyOracle0 E N x.1.1 x.2.1.1 x.2.2.1 x.1.2) (nyOracle1 E N x.1.1 x.2.1.1 x.2.2.1 x.2.1.2)
      (nyBadQuery E N x.1.1 x.2.1.1 x.1.2 x.2.1.2 x.2.2.1)
      (fun q h => by
        simp only [nyBadQuery, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at h
        simp only [nyOracle0, nyOracle1]; rcases h with h | h <;> simp [h])
      (A.choose (x.1.1, x.2.1.1, x.2.2.1)) (nextOf x) true
  rw [hG0, hG1]; refine hbound.trans ?_; rw [hErr]
  have htri := Game.advantage_triangle
    (N.simSetup.bind fun ct => nyCRSAdv E N A ct.1) (N.setup.bind (nyCRSAdv E N A)) (PMF.pure false)
  rw [Game.advantage_pure_false, Game.advantage_pure_false,
    Game.advantage_comm (N.simSetup.bind fun ct => nyCRSAdv E N A ct.1)] at htri
  rw [NIZKScheme.soundnessAdv, nySoundnessGame_eq_crsSetup E N A hE]; exact htri

/-- **Naor–Yung '90 Theorem 3.1** (admissibility-guarded tight 6-hop IND-CCA1 bound). -/
theorem naorYung_cca1On_advantage_le [DecidableEq M] (hE : E.IsCorrect) :
    nyCCA1AdvantageOn valid E N A ≤
      N.zkAdv (nyZKAdvOn valid E N A false) + E.cpaAdvOn valid (nyCPAAdvOn valid E N A false) +
      2 * (N.crsIndistAdv (nyCRSAdv E N A) + N.soundnessAdv (nyEqualRel E) (nySoundnessAdv E N A)) +
      E.cpaAdvOn valid (nyCPAAdvOn valid E N A true) + N.zkAdv (nyZKAdvOn valid E N A true) := by
  have h23 := advantage_nyHybrid_oracle_switch valid E N A hE false true
  have h45 := (Game.advantage_comm _ _).trans_le
    (advantage_nyHybrid_oracle_switch valid E N A hE true true)
  refine (advantage_triangle6 (nyCCA1GameOn valid E N A false)
    (nyHybrid valid E N A false false false) (nyHybrid valid E N A false false true)
    (nyHybrid valid E N A true false true) (nyHybrid valid E N A true true true)
    (nyHybrid valid E N A false true true) (nyCCA1GameOn valid E N A true)).trans ?_
  have h01 : Game.advantage (nyCCA1GameOn valid E N A false)
      (nyHybrid valid E N A false false false) = N.zkAdv (nyZKAdvOn valid E N A false) := by
    rw [nyCCA1GameOn_eq_zkReal, nyHybrid_eq_zkSim]; rfl
  have h12 : Game.advantage (nyHybrid valid E N A false false false)
      (nyHybrid valid E N A false false true) = E.cpaAdvOn valid (nyCPAAdvOn valid E N A false) :=
    by rw [nyHybrid_eq_cpa1, nyHybrid_eq_cpa1]; rfl
  have h34 : Game.advantage (nyHybrid valid E N A true false true)
      (nyHybrid valid E N A true true true) = E.cpaAdvOn valid (nyCPAAdvOn valid E N A true) :=
    by rw [nyHybrid_eq_cpa0, nyHybrid_eq_cpa0]; rfl
  have h56 : Game.advantage (nyHybrid valid E N A false true true) (nyCCA1GameOn valid E N A true) =
      N.zkAdv (nyZKAdvOn valid E N A true) := by
    rw [Game.advantage_comm, nyCCA1GameOn_eq_zkReal, nyHybrid_eq_zkSim]; rfl
  rw [h01, h12, h34, h56]
  calc _ ≤ _ + _ + (N.crsIndistAdv (nyCRSAdv E N A) +
              N.soundnessAdv (nyEqualRel E) (nySoundnessAdv E N A)) + _ +
            (N.crsIndistAdv (nyCRSAdv E N A) +
              N.soundnessAdv (nyEqualRel E) (nySoundnessAdv E N A)) + _ := by gcongr
    _ = _ := by ring

/-- **Naor–Yung '90 Theorem 3.1** (unrestricted tight 6-hop IND-CCA1 bound without `Q` factor). -/
theorem naorYung_cca1_advantage_le [DecidableEq M] (hE : E.IsCorrect) :
    nyCCA1Advantage E N A ≤
      N.zkAdv (nyZKAdvOn (fun _ _ _ => true) E N A false) +
      E.cpaAdv (nyCPAAdvOn (fun _ _ _ => true) E N A false) +
      2 * (N.crsIndistAdv (nyCRSAdv E N A) + N.soundnessAdv (nyEqualRel E) (nySoundnessAdv E N A)) +
      E.cpaAdv (nyCPAAdvOn (fun _ _ _ => true) E N A true) +
      N.zkAdv (nyZKAdvOn (fun _ _ _ => true) E N A true) :=
  naorYung_cca1On_advantage_le (fun _ _ _ => true) E N A hE
end NYReductions
/-! ## Section 3: Asymptotic Word-Level Lift to `Cslib.Crypto.Encryption.INDCCA1On` -/
open Turing.MultiTapeTM
/-- Canonical framed encoding of a 3-tuple of bit strings. -/
@[expose] def nyPack3 (a b c : List Bool) : List Bool :=
  encPair encBits (encPair encBits encBits) (a, b, c)
/-- Canonical framed encoding of a 4-tuple of bit strings. -/
@[expose] def nyPack4 (a b c d : List Bool) : List Bool :=
  encPair encBits (encPair encBits (encPair encBits encBits)) (a, b, c, d)
/-- Total linear-time unpacking of a 3-tuple of bit strings. -/
@[expose] def nyUnpack3 (w : List Bool) : List Bool × List Bool × List Bool :=
  let r1 := dropFrame w; (unframe w, unframe r1, dropFrame r1)
/-- Total linear-time unpacking of a 4-tuple of bit strings. -/
@[expose] def nyUnpack4 (w : List Bool) : List Bool × List Bool × List Bool × List Bool :=
  let r1 := dropFrame w; let r2 := dropFrame r1; (unframe w, unframe r1, unframe r2, dropFrame r2)
@[simp] theorem nyUnpack3_nyPack3 (a b c : List Bool) : nyUnpack3 (nyPack3 a b c) = (a, b, c) := by
  simp only [nyPack3, nyUnpack3, encPair_apply, encBits_apply, unframe_frame_append,
    dropFrame_frame_append]
@[simp] theorem nyUnpack4_nyPack4 (a b c d : List Bool) :
    nyUnpack4 (nyPack4 a b c d) = (a, b, c, d) := by
  simp only [nyPack4, nyUnpack4, encPair_apply, encBits_apply, unframe_frame_append,
    dropFrame_frame_append]
@[local fun_prop] private theorem cpt_nyUnpack3 :
    ComputableInPolyTime nyUnpack3 encBits (encPair encBits (encPair encBits encBits)) :=
  ComputableInPolyTime.unframe.prod ((ComputableInPolyTime.unframe.comp' .dropFrame).prod
    (ComputableInPolyTime.dropFrame.comp' .dropFrame))
@[local fun_prop] private theorem cpt_nyUnpack4 :
    ComputableInPolyTime nyUnpack4 encBits
      (encPair encBits (encPair encBits (encPair encBits encBits))) :=
  let hr2 := ComputableInPolyTime.dropFrame.comp' .dropFrame
  ComputableInPolyTime.unframe.prod ((ComputableInPolyTime.unframe.comp' .dropFrame).prod
    ((ComputableInPolyTime.unframe.comp' hr2).prod (ComputableInPolyTime.dropFrame.comp' hr2)))
@[local fun_prop] private theorem cpt_nyPack3 :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => nyPack3 p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits :=
  (ComputableInPolyTime.of_eq fun _ => rfl).encoding_comp
@[local fun_prop] private theorem cpt_nyPack4 :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool => nyPack4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encBits (encPair encBits (encPair encBits encBits))) encBits :=
  (ComputableInPolyTime.of_eq fun _ => rfl).encoding_comp

/-- Word-level explicit-coin PKE family over `List Bool`. -/
structure WordExplicitCoinPKE where
  /-- Key generation sampling `(pk, sk)`. -/ keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Coin sampler `r ← sampleCoins n`. -/ sampleCoins : ℕ → ProbComp (List Bool)
  /-- Deterministic encryption `encryptDet n pk m r`. -/
  encryptDet : ℕ → List Bool → List Bool → List Bool → List Bool
  /-- Deterministic decryption `decrypt n sk c`. -/
  decrypt : ℕ → List Bool → List Bool → Option (List Bool)
/-- Randomized encryption of a `WordExplicitCoinPKE`. -/
@[expose] def WordExplicitCoinPKE.encrypt (E : WordExplicitCoinPKE) (n : ℕ)
    (pk m : List Bool) : ProbComp (List Bool) := do
  let r ← E.sampleCoins n; return E.encryptDet n pk m r
/-- Uniform strict PPT certificate for a `WordExplicitCoinPKE`. -/
structure WordExplicitCoinPKE.IsPPT (E : WordExplicitCoinPKE) : Prop where
  /-- Key generation is strict PPT. -/ keyGen : IsPPTOn encUnary (encPair encBits encBits) E.keyGen
  /-- Coin sampling is strict PPT. -/ sampleCoins : IsPPTOn encUnary encBits E.sampleCoins
  /-- Deterministic encryption is poly-time. -/ encryptDet : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool × List Bool => E.encryptDet p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair encBits (encPair encBits encBits))) encBits
  /-- Decryption is poly-time. -/ decrypt : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool => E.decrypt p.1 p.2.1 p.2.2)
    (encKeyedInput encBits) (encOption encBits)
/-- Perfect decryption correctness of a `WordExplicitCoinPKE` at every parameter `n`. -/
@[expose] def WordExplicitCoinPKE.IsCorrect (E : WordExplicitCoinPKE) : Prop :=
  ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
    ∀ m r, E.decrypt n keys.2 (E.encryptDet n keys.1 m r) = some m
/-- Concrete `ExplicitCoinPKE` obtained by fixing security parameter `n`. -/
@[expose] noncomputable def WordExplicitCoinPKE.atLevel (E : WordExplicitCoinPKE) (n : ℕ) :
    ExplicitCoinPKE (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := ProbComp.eval (E.keyGen n); sampleCoins := ProbComp.eval (E.sampleCoins n)
  encrypt := E.encryptDet n; decrypt := E.decrypt n
/-- Word-level equal-plaintext relation for Naor–Yung at parameter `n`. -/
@[expose] def wordNYEqualRel (E : WordExplicitCoinPKE) (n : ℕ) (w x : List Bool) : Prop :=
  let (m, r0, r1) := nyUnpack3 w; let (pk0, pk1, c0, c1) := nyUnpack4 x
  c0 = E.encryptDet n pk0 m r0 ∧ c1 = E.encryptDet n pk1 m r1

/-- Word-level CRS NIZK family indexed by security parameter `n : ℕ`. -/
structure WordNIZK where
  /-- Honest CRS setup. -/ setup : ℕ → ProbComp (List Bool)
  /-- Honest prover. -/ prove : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministic verifier. -/ verify : ℕ → List Bool → List Bool → List Bool → Bool
  /-- Simulated CRS setup `(crs, trap)`. -/ simSetup : ℕ → ProbComp (List Bool × List Bool)
  /-- Witness-free proof simulator. -/
  simProve : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)
/-- Uniform strict PPT certificate for a `WordNIZK`. -/
structure WordNIZK.IsPPT (N : WordNIZK) : Prop where
  /-- Honest setup is strict PPT. -/ setup : IsPPTOn encUnary encBits N.setup
  /-- Honest prover is strict PPT. -/ prove : IsPPTOn
    (encPair encUnary (encPair encBits (encPair encBits encBits))) encBits
    (fun p => N.prove p.1 p.2.1 p.2.2.1 p.2.2.2)
  /-- Verifier is poly-time. -/ verify : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool × List Bool => N.verify p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair encBits (encPair encBits encBits))) encBool
  /-- Simulated setup is strict PPT. -/
  simSetup : IsPPTOn encUnary (encPair encBits encBits) N.simSetup
  /-- Simulator prover is strict PPT. -/ simProve : IsPPTOn
    (encPair encUnary (encPair encBits (encPair encBits encBits))) encBits
    (fun p => N.simProve p.1 p.2.1 p.2.2.1 p.2.2.2)
/-- Perfect completeness of a `WordNIZK` for a relation family `Rel`. -/
@[expose] def WordNIZK.IsComplete (N : WordNIZK) (Rel : ℕ → List Bool → List Bool → Prop) : Prop :=
  ∀ n, ∀ crs ∈ (ProbComp.eval (N.setup n)).support, ∀ x w, Rel n w x →
    ∀ π ∈ (ProbComp.eval (N.prove n crs x w)).support, N.verify n crs x π = true
/-- Concrete `NIZKScheme` at parameter `n` for the Naor–Yung tuple relation. -/
@[expose] noncomputable def WordNIZK.atLevel (N : WordNIZK) (n : ℕ) :
    NIZKScheme (List Bool) (List Bool) (List Bool × List Bool × List Bool × List Bool)
      (List Bool × List Bool × List Bool) (List Bool) where
  setup := ProbComp.eval (N.setup n)
  prove crs x w := ProbComp.eval (N.prove n crs (nyPack4 x.1 x.2.1 x.2.2.1 x.2.2.2)
    (nyPack3 w.1 w.2.1 w.2.2))
  verify crs x π := N.verify n crs (nyPack4 x.1 x.2.1 x.2.2.1 x.2.2.2) π
  simSetup := ProbComp.eval (N.simSetup n)
  simProve crs trap x := ProbComp.eval (N.simProve n crs trap (nyPack4 x.1 x.2.1 x.2.2.1 x.2.2.2))

/-- Two-stage adaptive single-theorem ZK distinguisher for a `WordNIZK`. -/
structure WordZKAdv where
  /-- Stage 1: given `(n, crs)`, choose `((x, w), st)`. -/
  choose : ℕ → List Bool → ProbComp ((List Bool × List Bool) × List Bool)
  /-- Stage 2: given `(n, st, π)`, output a bit. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool
/-- Uniform strict PPT admissibility for a `WordZKAdv`. -/
structure WordZKAdv.IsPPT (D : WordZKAdv) : Prop where
  /-- Stage 1 is strict PPT. -/ choose : IsPPTOn (encPair encUnary encBits)
    (encPair (encPair encBits encBits) encBits) (fun p => D.choose p.1 p.2)
  /-- Stage 2 is strict PPT. -/ guess : IsPPTOn (encPair encUnary (encPair encBits encBits)) encBool
    (fun p => D.guess p.1 p.2.1 p.2.2)
/-- Witness validity of a `WordZKAdv` with respect to `Rel`. -/
@[expose] def WordZKAdv.IsValid (Rel : ℕ → List Bool → List Bool → Prop) (D : WordZKAdv) : Prop :=
  ∀ n crs p, p ∈ (ProbComp.eval (D.choose n crs)).support → Rel n p.1.2 p.1.1
/-- Real adaptive single-theorem ZK game for `WordNIZK`. -/
@[expose] def WordNIZK.zkRealGame (N : WordNIZK) (D : WordZKAdv) (n : ℕ) : ProbComp Bool := do
  let crs ← N.setup n; let ch ← D.choose n crs; let π ← N.prove n crs ch.1.1 ch.1.2
  D.guess n ch.2 π
/-- Simulated adaptive single-theorem ZK game for `WordNIZK`. -/
@[expose] def WordNIZK.zkSimGame (N : WordNIZK) (D : WordZKAdv) (n : ℕ) : ProbComp Bool := do
  let ct ← N.simSetup n; let ch ← D.choose n ct.1; let π ← N.simProve n ct.1 ct.2 ch.1.1
  D.guess n ch.2 π
/-- Adaptive single-theorem zero-knowledge security for `WordNIZK`. -/
@[expose] def WordNIZK.IsAdaptiveZK (N : WordNIZK)
    (Rel : ℕ → List Bool → List Bool → Prop) : Prop :=
  ∀ D : WordZKAdv, D.IsPPT → D.IsValid Rel →
    Negligible fun n => Game.advantage
      (ProbComp.eval (N.zkRealGame D n)) (ProbComp.eval (N.zkSimGame D n))
/-- CRS indistinguishability for `WordNIZK`. -/
@[expose] def WordNIZK.IsCRSIndist (N : WordNIZK) : Prop :=
  ∀ D : ℕ → List Bool → ProbComp Bool,
    IsPPTOn (encPair encUnary encBits) encBool (fun p => D p.1 p.2) →
    Negligible fun n => Game.advantage
      (ProbComp.eval (N.setup n >>= D n))
      (ProbComp.eval (N.simSetup n >>= fun ct => D n ct.1))
/-- Adaptive soundness game for `WordNIZK` at parameter `n`. -/
@[expose] noncomputable def WordNIZK.soundnessGame (N : WordNIZK)
    (Rel : ℕ → List Bool → List Bool → Prop)
    (B : ℕ → List Bool → ProbComp (Option (List Bool × List Bool))) (n : ℕ) : Game :=
  open Classical in
  (ProbComp.eval (N.setup n)).bind fun crs => (ProbComp.eval (B n crs)).bind fun
    | none => PMF.pure false
    | some (x, π) => PMF.pure (N.verify n crs x π && decide (¬ ∃ w, Rel n w x))
/-- Adaptive soundness against all uniform strict PPT provers for `WordNIZK`. -/
@[expose] def WordNIZK.IsSound (N : WordNIZK) (Rel : ℕ → List Bool → List Bool → Prop) : Prop :=
  ∀ B : ℕ → List Bool → ProbComp (Option (List Bool × List Bool)),
    IsPPTOn (encPair encUnary encBits) (encOption (encPair encBits encBits)) (fun p => B p.1 p.2) →
    Negligible fun n => Game.succProbability (N.soundnessGame Rel B n)

/-- Word-level Naor–Yung key generation. -/
@[expose] def wordNYKeyGen (E : WordExplicitCoinPKE) (N : WordNIZK) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let k0 ← E.keyGen n; let k1 ← E.keyGen n; let crs ← N.setup n
  return (nyPack3 k0.1 k1.1 crs, nyPack4 k0.2 k0.1 k1.1 crs)
/-- Word-level Naor–Yung encryption. -/
@[expose] def wordNYEncrypt (E : WordExplicitCoinPKE) (N : WordNIZK) (n : ℕ)
    (pk m : List Bool) : ProbComp (List Bool) :=
  let p := nyUnpack3 pk; do
    let r0 ← E.sampleCoins n; let r1 ← E.sampleCoins n
    let c0 := E.encryptDet n p.1 m r0; let c1 := E.encryptDet n p.2.1 m r1
    let π ← N.prove n p.2.2 (nyPack4 p.1 p.2.1 c0 c1) (nyPack3 m r0 r1)
    return nyPack3 c0 c1 π
/-- Word-level Naor–Yung decryption using `sk₀` (`false`) or `sk₁` (`true`). -/
@[expose] def wordNYDecryptWith (E : WordExplicitCoinPKE) (N : WordNIZK) (useSecond : Bool)
    (n : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  let s := nyUnpack4 sk; let c := nyUnpack3 ct
  if N.verify n s.2.2.2 (nyPack4 s.2.1 s.2.2.1 c.1 c.2.1) c.2.2 then
    E.decrypt n s.1 (if useSecond then c.2.1 else c.1)
  else none
/-- Word-level Naor–Yung decryption using `sk₀`. -/
abbrev wordNYDecrypt (E : WordExplicitCoinPKE) (N : WordNIZK) :
    ℕ → List Bool → List Bool → Option (List Bool) := wordNYDecryptWith E N false
/-- Lifted challenge-pair admissibility predicate for word-level Naor–Yung. -/
@[expose] def wordNYValid (valid : ℕ → List Bool → List Bool → List Bool → Bool) (n : ℕ)
    (pk m0 m1 : List Bool) : Bool :=
  let p := nyUnpack3 pk; valid n p.1 m0 m1 && valid n p.2.1 m0 m1

/-- Word-level correctness of Naor–Yung at every security parameter `n`. -/
theorem wordNY_correct (E : WordExplicitCoinPKE) (N : WordNIZK)
    (hE : E.IsCorrect) (hN : N.IsComplete (wordNYEqualRel E)) (n : ℕ) :
    (PKE.mk (wordNYKeyGen E N n) (wordNYEncrypt E N n) (wordNYDecrypt E N n)).Correct := by
  intro keys hkeys m ct hct
  simp only [wordNYKeyGen, wordNYEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hct
  obtain ⟨k0, hk0, k1, _, crs, hcrs, rfl⟩ := hkeys
  simp only [nyUnpack3_nyPack3] at hct; obtain ⟨r0, _, r1, _, π, hπ, rfl⟩ := hct
  simp only [wordNYDecrypt, wordNYDecryptWith, nyUnpack4_nyPack4, nyUnpack3_nyPack3,
    hN n crs hcrs _ _ (by simp [wordNYEqualRel]) π hπ, ↓reduceIte, Bool.false_eq_true]
  exact hE n k0 hk0 m r0

private theorem interpret_eq_of_isQueryBounded_zero {α : Type}
    {O₁ O₂ : Unit × List Bool → StateT Unit ProbComp (List Bool)}
    {prog : WordOracleComp Unit α} (h0 : prog.IsQueryBounded 0) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) O₁) prog).run () =
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) O₂) prog).run () := by
  generalize hk : (0 : ℕ) = k at h0
  induction h0 with
  | pure a _ => rfl
  | liftBind q f n _ ih =>
    rcases q with m | req
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        StateT.run_lift]
      congr 1; funext x; exact ih x.1 (by simp only [Sum.elim_inl, Nat.add_zero] at hk; omega)
    · simp only [Sum.elim_inr] at hk; omega
private def wordPhase2Guess (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (state ct : List Bool) : ProbComp Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (Encryption.cca2Phase2Oracle encBits (fun _ _ _ => none) n [] ct))
    (A.guess n state ct)).run ()
private theorem isPPTOn_wordPhase2Guess {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) :
    IsPPTOn Encryption.encGuessInput encBool (fun p => wordPhase2Guess A p.1 p.2.1 p.2.2) :=
  ((Encryption.isPPTOn_run_cca2Phase2Oracle (encOut := encBits)
    (decrypt := fun _ _ _ => (none : Option (List Bool))) (.const none) hA).preprocess
      (prepare := fun p : ℕ × List Bool × List Bool => (p.1, ([] : List Bool), p.2.1, p.2.2))
      (by fun_prop)).map (ComputableInPolyTime.fst encBool (encFinEnum Unit))
private theorem cpt_wordNYDecryptWith {E : WordExplicitCoinPKE} {N : WordNIZK}
    (hE : E.IsPPT) (hN : N.IsPPT) (useSecond : Bool) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => wordNYDecryptWith E N useSecond p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encOption encBits) := by
  have hN1 := ComputableInPolyTime.fst encUnary (encPair encBits encBits)
  have hS := cpt_nyUnpack4.comp (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).fst'
  have hC := cpt_nyUnpack3.comp (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).snd'
  have hV := hN.verify.comp (hN1.prod (hS.snd'.snd'.snd'.prod
    ((cpt_nyPack4.comp (hS.snd'.fst'.prod (hS.snd'.snd'.fst'.prod
      (hC.fst'.prod hC.snd'.fst')))).prod hC.snd'.snd')))
  have hD : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      E.decrypt p.1 (nyUnpack4 p.2.1).1
        (if useSecond then (nyUnpack3 p.2.2).2.1 else (nyUnpack3 p.2.2).1))
      (encKeyedInput encBits) (encOption encBits) := by
    cases useSecond <;>
      [exact hE.decrypt.comp (hN1.prod (hS.fst'.prod hC.fst'));
       exact hE.decrypt.comp (hN1.prod (hS.fst'.prod hC.snd'.fst'))]
  exact ComputableInPolyTime.ite hV hD (.const none)
private def wordNYPhase1 (E : WordExplicitCoinPKE) (N : WordNIZK) (useSecond : Bool)
    (A : Encryption.WordCCA2Adversary) (n : ℕ) (pk sk : List Bool) :
    ProbComp (Encryption.ChoiceOut (List Bool) × Unit) :=
  (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
    (Encryption.cca2Phase1Oracle encBits (wordNYDecryptWith E N useSecond) n sk))
    (A.choose n pk)).run ()
private theorem isPPTOn_wordNYPhase1 {E : WordExplicitCoinPKE} {N : WordNIZK}
    {A : Encryption.WordCCA2Adversary} (hE : E.IsPPT) (hN : N.IsPPT) (hA : A.IsPPT)
    (useSecond : Bool) :
    IsPPTOn encKeyPairInput (encPair (Encryption.encChoiceOut encBits) (encFinEnum Unit))
      (fun p => wordNYPhase1 E N useSecond A p.1 p.2.1 p.2.2) :=
  Encryption.isPPTOn_run_cca2Phase1Oracle (cpt_wordNYDecryptWith hE hN useSecond) hA
private def wordToNYSub {α : Type} (prog : WordOracleComp Unit α) :
    ProbOracleComp (fun _ : List Bool × List Bool × List Bool => Option (List Bool)) α :=
  OracleComp.substitute (fun q => match q with
    | Sum.inl m => OracleComp.query (Sum.inl m)
    | Sum.inr (_, ct) => encOption encBits <$> OracleComp.query (Sum.inr (nyUnpack3 ct))) prog
private noncomputable def wordToNYAdv (A : Encryption.WordCCA2Adversary) (n : ℕ) :
    NYCCA1Adv (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  choose pk := wordToNYSub (A.choose n (nyPack3 pk.1 pk.2.1 pk.2.2))
  guess st ct := ProbComp.eval (wordPhase2Guess A n st (nyPack3 ct.1 ct.2.1 ct.2.2))
private theorem runWith_wordToNYSub_gen {α σ σ' : Type} (proj : σ' → σ)
    (o : List Bool × List Bool × List Bool → Option (List Bool))
    (upd : List Bool × List Bool × List Bool → σ → σ) (upd' : List Bool → σ' → σ')
    (hproj : ∀ ct s, proj (upd' ct s) = upd (nyUnpack3 ct) (proj s))
    (prog : WordOracleComp Unit α) : ∀ s : σ',
      ProbOracleComp.runWith (fun q t => PMF.pure (o q, upd q t)) (wordToNYSub prog) (proj s) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req t => pure (encOption encBits (o (nyUnpack3 req.2)), upd' req.2 t)))
        prog).run s)).map fun p => (p.1, proj p.2) := by
  induction prog using OracleComp.induction with
  | pure a => intro s; simp [wordToNYSub, ProbOracleComp.runWith_pure]
  | query_bind q k ih =>
    intro s; rw [PFunctor.FreeM.bind_eq_bind]; rcases q with m | ⟨⟨⟩, ct⟩
    · rw [show wordToNYSub (OracleComp.query (Sum.inl m) >>= k) =
          OracleComp.query (Sum.inl m) >>= fun x => wordToNYSub (k x) from
        OracleComp.substitute_bind _ _ _]
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, StateT.run_bind, StateT.run_lift, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
      change (PMF.uniformOfFintype (Fin (m + 1))).bind _ =
        (PMF.uniformOfFintype (Fin (m + 1))).bind _
      congr 1; funext x; simpa [ProbOracleComp.runWith_eq_run_interpret] using ih x s
    · rw [show wordToNYSub (OracleComp.query (Sum.inr ((), ct)) >>= k) =
          (encOption encBits <$> OracleComp.query (Sum.inr (nyUnpack3 ct))) >>=
            fun x => wordToNYSub (k x) from OracleComp.substitute_bind _ _ _,
        ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.sumHandler_inr,
        StateT.run_bind, StateT.run_map]
      simp only [StateT.run, OracleComp.interpret_bind, OracleComp.interpret_query,
        PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.map, Function.comp_def, PMF.pure_bind]
      rw [← hproj ct s]; exact (ProbOracleComp.runWith_eq_run_interpret _ _ _).symm.trans
        (ih (encOption encBits (o (nyUnpack3 ct))) (upd' ct s))
private def wordFirstBadOracle (o : List Bool → List Bool) (isBad : List Bool → Bool)
    (req : Unit × List Bool) : StateT (Option (List Bool)) ProbComp (List Bool) :=
  fun s => pure (o req.2, s.or (if isBad req.2 then some req.2 else none))
private def wordNYZKAdv (E : WordExplicitCoinPKE) (N : WordNIZK)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (b : Bool) : WordZKAdv where
  choose n crs := do
    let k0 ← E.keyGen n; let k1 ← E.keyGen n
    let chOut ← wordNYPhase1 E N false A n (nyPack3 k0.1 k1.1 crs) (nyPack4 k0.2 k0.1 k1.1 crs)
    let r0 ← E.sampleCoins n; let r1 ← E.sampleCoins n
    let ch := chOut.1; let m := if b then ch.1.2 else ch.1.1
    let c0 := E.encryptDet n k0.1 m r0; let c1 := E.encryptDet n k1.1 m r1
    let vb := if valid n k0.1 ch.1.1 ch.1.2 && valid n k1.1 ch.1.1 ch.1.2 then [true] else []
    return ((nyPack4 k0.1 k1.1 c0 c1, nyPack3 m r0 r1), nyPack4 vb ch.2 c0 c1)
  guess n st π :=
    let s := nyUnpack4 st
    if s.1 == [true] then wordPhase2Guess A n s.2.1 (nyPack3 s.2.2.1 s.2.2.2 π) else return false
private theorem wordNYZKAdv_isValid (E : WordExplicitCoinPKE) (N : WordNIZK)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (b : Bool) :
    (wordNYZKAdv E N valid A b).IsValid (wordNYEqualRel E) := by
  intro n crs p hp
  simp only [wordNYZKAdv, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hp
  obtain ⟨k0, _, k1, _, chOut, _, r0, _, r1, _, rfl⟩ := hp; simp [wordNYEqualRel]
private def wordNYCPAAdv (E : WordExplicitCoinPKE) (N : WordNIZK)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (useFirst : Bool) : Encryption.WordAdversary where
  choose n pkc := do
    let ko ← E.keyGen n; let ct ← N.simSetup n
    let pk0 := if useFirst then pkc else ko.1; let pk1 := if useFirst then ko.1 else pkc
    let chOut ← wordNYPhase1 E N useFirst A n (nyPack3 pk0 pk1 ct.1) (nyPack4 ko.2 pk0 pk1 ct.1)
    let ro ← E.sampleCoins n
    let ch := chOut.1; let co := E.encryptDet n ko.1 (if useFirst then ch.1.2 else ch.1.1) ro
    let vb := if valid n ko.1 ch.1.1 ch.1.2 then [true] else []
    return (ch.1, nyPack3 (nyPack3 vb ch.2 co) (nyPack3 pk0 pk1 ct.1) ct.2)
  guess n st cc :=
    let g := nyUnpack3 st; let s1 := nyUnpack3 g.1; let s2 := nyUnpack3 g.2.1
    let c0 := if useFirst then cc else s1.2.2; let c1 := if useFirst then s1.2.2 else cc
    if s1.1 == [true] then do
      let π ← N.simProve n s2.2.2 g.2.2 (nyPack4 s2.1 s2.2.1 c0 c1)
      wordPhase2Guess A n s1.2.1 (nyPack3 c0 c1 π)
    else return false
private def wordNYSndAdv (E : WordExplicitCoinPKE) (N : WordNIZK)
    (A : Encryption.WordCCA2Adversary) (n : ℕ) (crs : List Bool) :
    ProbComp (Option (List Bool × List Bool)) := do
  let k0 ← E.keyGen n; let k1 ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (wordFirstBadOracle
        (fun req => encOption encBits (wordNYDecrypt E N n (nyPack4 k0.2 k0.1 k1.1 crs) req))
        (fun req => let c := nyUnpack3 req;
          N.verify n crs (nyPack4 k0.1 k1.1 c.1 c.2.1) c.2.2 &&
            !(E.decrypt n k0.2 c.1 == E.decrypt n k1.2 c.2.1))))
    (A.choose n (nyPack3 k0.1 k1.1 crs))).run none
  return out.2.map fun ct => let c := nyUnpack3 ct; (nyPack4 k0.1 k1.1 c.1 c.2.1, c.2.2)
private def wordNYCRSAdv (E : WordExplicitCoinPKE) (N : WordNIZK)
    (A : Encryption.WordCCA2Adversary) (n : ℕ) (crs : List Bool) : ProbComp Bool :=
  Option.isSome <$> wordNYSndAdv E N A n crs

private theorem isPPT_wordNYZKAdv {E : WordExplicitCoinPKE} {N : WordNIZK}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {A : Encryption.WordCCA2Adversary}
    (hE : E.IsPPT) (hN : N.IsPPT)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Encryption.encChallengePairInput encBits) encBool)
    (hA : A.IsPPT) (b : Bool) : (wordNYZKAdv E N valid A b).IsPPT := by
  have hP1 := isPPTOn_wordNYPhase1 hE hN hA false; have hP2 := isPPTOn_wordPhase2Guess hA
  constructor
  · dsimp only [wordNYZKAdv]
    refine (hE.keyGen.preprocess (ComputableInPolyTime.fst encUnary encBits)).bind_with ?_
    refine (hE.keyGen.preprocess (ComputableInPolyTime.fst _ _).fst').bind_with ?_
    refine (hP1.preprocess (prepare := fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
        (List Bool × List Bool) =>
      (p.1.1.1, nyPack3 p.1.2.1 p.2.1 p.1.1.2, nyPack4 p.1.2.2 p.1.2.1 p.2.1 p.1.1.2))
      (by fun_prop)).bind_with ?_
    refine (hE.sampleCoins.preprocess (ComputableInPolyTime.fst _ _).fst'.fst'.fst').bind_with ?_
    refine (hE.sampleCoins.preprocess
      (ComputableInPolyTime.fst _ _).fst'.fst'.fst'.fst').bind_with ?_
    apply ComputableInPolyTime.isPPTOn
    let EOut := encPair (encPair (encPair (encPair (encPair (encPair encUnary encBits)
      (encPair encBits encBits)) (encPair encBits encBits))
      (encPair (Encryption.encChoiceOut encBits) (encFinEnum Unit))) encBits) encBits
    have hId : ComputableInPolyTime (fun p => p) EOut EOut := .of_eq fun _ => rfl
    have hN1 := hId.fst'.fst'.fst'.fst'.fst'.fst'; have hK0 := hId.fst'.fst'.fst'.fst'.snd'
    have hK1 := hId.fst'.fst'.fst'.snd'; have hCh := hId.fst'.fst'.snd'.fst'
    have hR0 := hId.fst'.snd'; have hR1 := hId.snd'
    have hVb := ComputableInPolyTime.ite
      ((hvalid.comp (hN1.prod (hK0.fst'.prod hCh.fst'))).bool_and'
        (hvalid.comp (hN1.prod (hK1.fst'.prod hCh.fst'))))
      (.const (encOut := encBits) [true]) (.const (encOut := encBits) [])
    have hM : ComputableInPolyTime (fun p => if b then p.1.1.2.1.1.2 else p.1.1.2.1.1.1)
        EOut encBits := by cases b <;> [exact hCh.fst'.fst'; exact hCh.fst'.snd']
    have hC0 := hE.encryptDet.comp (hN1.prod (hK0.fst'.prod (hM.prod hR0)))
    have hC1 := hE.encryptDet.comp (hN1.prod (hK1.fst'.prod (hM.prod hR1)))
    exact ((cpt_nyPack4.comp (hK0.fst'.prod (hK1.fst'.prod (hC0.prod hC1)))).prod
      (cpt_nyPack3.comp (hM.prod (hR0.prod hR1)))).prod
      (cpt_nyPack4.comp (hVb.prod (hCh.snd'.prod (hC0.prod hC1))))
  · dsimp only [wordNYZKAdv]
    have hS := cpt_nyUnpack4.comp (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).fst'
    exact IsPPTOn.cond (hS.fst'.beq (.const [true])) (hP2.preprocess
      (prepare := fun p : ℕ × List Bool × List Bool =>
        let s := nyUnpack4 p.2.1; (p.1, s.2.1, nyPack3 s.2.2.1 s.2.2.2 p.2.2)) (by fun_prop))
      (ComputableInPolyTime.const false).isPPTOn
private theorem isPPT_wordNYCPAAdv {E : WordExplicitCoinPKE} {N : WordNIZK}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {A : Encryption.WordCCA2Adversary}
    (hE : E.IsPPT) (hN : N.IsPPT)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Encryption.encChallengePairInput encBits) encBool)
    (hA : A.IsPPT) (useFirst : Bool) : (wordNYCPAAdv E N valid A useFirst).IsPPT := by
  have hP1 := isPPTOn_wordNYPhase1 hE hN hA useFirst; have hP2 := isPPTOn_wordPhase2Guess hA
  constructor
  · apply IsPPTOn.isPPT; dsimp only [wordNYCPAAdv]
    refine (hE.keyGen.preprocess (ComputableInPolyTime.fst encUnary encBits)).bind_with ?_
    refine (hN.simSetup.preprocess (ComputableInPolyTime.fst _ _).fst').bind_with ?_
    refine (hP1.preprocess (prepare := fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
        (List Bool × List Bool) =>
      let pk0 := if useFirst then p.1.1.2 else p.1.2.1
      let pk1 := if useFirst then p.1.2.1 else p.1.1.2
      (p.1.1.1, nyPack3 pk0 pk1 p.2.1, nyPack4 p.1.2.2 pk0 pk1 p.2.1))
      (by cases useFirst <;> fun_prop)).bind_with ?_
    refine (hE.sampleCoins.preprocess (ComputableInPolyTime.fst _ _).fst'.fst'.fst').bind_with ?_
    apply ComputableInPolyTime.isPPTOn
    let EOut := encPair (encPair (encPair (encPair (encPair encUnary encBits)
      (encPair encBits encBits)) (encPair encBits encBits))
      (encPair (Encryption.encChoiceOut encBits) (encFinEnum Unit))) encBits
    have hId : ComputableInPolyTime (fun p => p) EOut EOut := .of_eq fun _ => rfl
    have hN1 := hId.fst'.fst'.fst'.fst'.fst'; have hPkc := hId.fst'.fst'.fst'.fst'.snd'
    have hKo := hId.fst'.fst'.fst'.snd'; have hCt := hId.fst'.fst'.snd'
    have hCh := hId.fst'.snd'.fst'; have hRo := hId.snd'
    have hVb := ComputableInPolyTime.ite (hvalid.comp (hN1.prod (hKo.fst'.prod hCh.fst')))
      (.const (encOut := encBits) [true]) (.const (encOut := encBits) [])
    have hM : ComputableInPolyTime (fun p => if useFirst then p.1.2.1.1.2 else p.1.2.1.1.1)
        EOut encBits := by cases useFirst <;> [exact hCh.fst'.fst'; exact hCh.fst'.snd']
    have hPk0 : ComputableInPolyTime (fun p => if useFirst then p.1.1.1.1.2 else p.1.1.1.2.1)
        EOut encBits := by cases useFirst <;> [exact hKo.fst'; exact hPkc]
    have hPk1 : ComputableInPolyTime (fun p => if useFirst then p.1.1.1.2.1 else p.1.1.1.1.2)
        EOut encBits := by cases useFirst <;> [exact hPkc; exact hKo.fst']
    have hCo := hE.encryptDet.comp (hN1.prod (hKo.fst'.prod (hM.prod hRo)))
    exact hCh.fst'.prod (cpt_nyPack3.comp ((cpt_nyPack3.comp (hVb.prod (hCh.snd'.prod hCo))).prod
      ((cpt_nyPack3.comp (hPk0.prod (hPk1.prod hCt.fst'))).prod hCt.snd')))
  · dsimp only [wordNYCPAAdv]
    have hG := cpt_nyUnpack3.comp (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).fst'
    refine IsPPTOn.cond ((cpt_nyUnpack3.comp hG.fst').fst'.beq (.const [true])) ?_
      (ComputableInPolyTime.const false).isPPTOn
    refine (hN.simProve.preprocess (prepare := fun p : ℕ × List Bool × List Bool =>
      let g := nyUnpack3 p.2.1; let s1 := nyUnpack3 g.1; let s2 := nyUnpack3 g.2.1
      let c0 := if useFirst then p.2.2 else s1.2.2; let c1 := if useFirst then s1.2.2 else p.2.2
      (p.1, s2.2.2, g.2.2, nyPack4 s2.1 s2.2.1 c0 c1))
      (by cases useFirst <;> fun_prop)).bind_with ?_
    exact hP2.preprocess (prepare := fun p : (ℕ × List Bool × List Bool) × List Bool =>
      let g := nyUnpack3 p.1.2.1; let s1 := nyUnpack3 g.1
      let c0 := if useFirst then p.1.2.2 else s1.2.2; let c1 := if useFirst then s1.2.2 else p.1.2.2
      (p.1.1, s1.2.1, nyPack3 c0 c1 p.2)) (by cases useFirst <;> fun_prop)
private theorem isPPTOn_wordNYSndAdv {E : WordExplicitCoinPKE} {N : WordNIZK}
    {A : Encryption.WordCCA2Adversary} (hE : E.IsPPT) (hN : N.IsPPT) (hA : A.IsPPT) :
    IsPPTOn (encPair encUnary encBits) (encOption (encPair encBits encBits))
      (fun p => wordNYSndAdv E N A p.1 p.2) := by
  have hdec := cpt_wordNYDecryptWith hE hN false; unfold wordNYSndAdv
  refine (hE.keyGen.preprocess (ComputableInPolyTime.fst encUnary encBits)).bind_with ?_
  refine (hE.keyGen.preprocess (ComputableInPolyTime.fst _ _).fst').bind_with ?_
  let Caller := ((ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × List Bool)
  let ECaller : Caller ↪ List Bool :=
    encPair (encPair (encPair encUnary encBits) (encPair encBits encBits)) (encPair encBits encBits)
  let EStep := encPair (encPair (encFinEnum Unit) encBits) (encOption encBits)
  let ERes := encPair (Encryption.encChoiceOut encBits) (encOption encBits)
  have hRun : IsPPTOn ECaller ERes (fun p : Caller => (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (wordFirstBadOracle (fun req => encOption encBits
            (wordNYDecrypt E N p.1.1.1 (nyPack4 p.1.2.2 p.1.2.1 p.2.1 p.1.1.2) req))
          (fun req => let c := nyUnpack3 req;
            N.verify p.1.1.1 p.1.1.2 (nyPack4 p.1.2.1 p.2.1 c.1 c.2.1) c.2.2 &&
              !(E.decrypt p.1.1.1 p.1.2.2 c.1 == E.decrypt p.1.1.1 p.2.2 c.2.1))))
      (A.choose p.1.1.1 (nyPack3 p.1.2.1 p.2.1 p.1.1.2))).run none) := by
    have hRes : ComputableInPolyTime (fun q : Caller × List Bool =>
        (encOption encBits (wordNYDecrypt E N q.1.1.1.1
          (nyPack4 q.1.1.2.2 q.1.1.2.1 q.1.2.1 q.1.1.1.2) q.2)).length +
        (encOption encBits (some q.2)).length) (encPair ECaller encBits) encUnary := by
      have hP := ComputableInPolyTime.fst ECaller encBits
      have hR := ComputableInPolyTime.snd ECaller encBits
      have hSk := cpt_nyPack4.comp (hP.fst'.snd'.snd'.prod (hP.fst'.snd'.fst'.prod
        (hP.snd'.fst'.prod hP.fst'.fst'.snd')))
      exact ((ComputableInPolyTime.encoding_length encBits).comp
        (hdec.comp (hP.fst'.fst'.fst'.prod (hSk.prod hR))).encoding_comp).unary_add'
        ((ComputableInPolyTime.encoding_length encBits).comp
          ((ComputableInPolyTime.optionSome encBits).comp hR).encoding_comp)
    refine hA.choose.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
      (prepare := fun p : Caller => (p.1.1.1, nyPack3 p.1.2.1 p.2.1 p.1.1.2))
      (initial := fun _ => none) (resources := fun p req => (encOption encBits (wordNYDecrypt E N
        p.1.1.1 (nyPack4 p.1.2.2 p.1.2.1 p.2.1 p.1.1.2) req)).length +
        (encOption encBits (some req)).length)
      (by fun_prop) ?_ (.const none) (fun _ _ => True) (fun _ => trivial) hRes
      (fun _ _ state _ result hresult => by
        obtain rfl : result = _ := by simpa [wordFirstBadOracle] using hresult
        refine ⟨trivial, Nat.le_add_right _ _, ?_⟩
        cases state <;> dsimp only [Option.none_or, Option.some_or] <;>
          [split_ifs <;> omega; omega])
    apply ComputableInPolyTime.isPPTOn
    have hP := ComputableInPolyTime.fst ECaller EStep
    have hReq := (ComputableInPolyTime.snd ECaller EStep).fst'.snd'
    have hSt := (ComputableInPolyTime.snd ECaller EStep).snd'; have hC := cpt_nyUnpack3.comp hReq
    have hSk := cpt_nyPack4.comp (hP.fst'.snd'.snd'.prod (hP.fst'.snd'.fst'.prod
      (hP.snd'.fst'.prod hP.fst'.fst'.snd')))
    have hReply := (hdec.comp (hP.fst'.fst'.fst'.prod (hSk.prod hReq))).encoding_comp
    have hV := hN.verify.comp (hP.fst'.fst'.fst'.prod (hP.fst'.fst'.snd'.prod ((cpt_nyPack4.comp
      (hP.fst'.snd'.fst'.prod (hP.snd'.fst'.prod (hC.fst'.prod hC.snd'.fst')))).prod hC.snd'.snd')))
    have hN0 := hP.fst'.fst'.fst'
    have hD0 := (hE.decrypt.comp (hN0.prod (hP.fst'.snd'.snd'.prod hC.fst'))).encoding_comp
    have hD1 := (hE.decrypt.comp (hN0.prod (hP.snd'.snd'.prod hC.snd'.fst'))).encoding_comp
    have hNone := ComputableInPolyTime.ite (hV.bool_and' (ComputableInPolyTime.bool_not.comp
      (hD0.beq hD1))) ((ComputableInPolyTime.optionSome encBits).comp hReq) (.const none)
    have hNext := ComputableInPolyTime.optionElimWithInput (body := fun _ x => some x) hSt hNone
      ((ComputableInPolyTime.optionSome encBits).comp
        (ComputableInPolyTime.snd (encPair ECaller EStep) encBits))
    convert hReply.prod hNext using 1; funext p
    cases p.2.2 <;> simp [(encOption encBits).injective.eq_iff]
  refine hRun.bind_with ?_; apply ComputableInPolyTime.isPPTOn
  have hOpt := (ComputableInPolyTime.snd ECaller ERes).snd'
  have hQ1 := ComputableInPolyTime.fst (encPair ECaller ERes) encBits
  have hCt := cpt_nyUnpack3.comp (ComputableInPolyTime.snd (encPair ECaller ERes) encBits)
  exact ComputableInPolyTime.optionMapWithInput hOpt
    ((cpt_nyPack4.comp (hQ1.fst'.fst'.snd'.fst'.prod (hQ1.fst'.snd'.fst'.prod
      (hCt.fst'.prod hCt.snd'.fst')))).prod hCt.snd'.snd')
private theorem isPPTOn_wordNYCRSAdv {E : WordExplicitCoinPKE} {N : WordNIZK}
    {A : Encryption.WordCCA2Adversary} (hE : E.IsPPT) (hN : N.IsPPT) (hA : A.IsPPT) :
    IsPPTOn (encPair encUnary encBits) encBool (fun p => wordNYCRSAdv E N A p.1 p.2) :=
  (isPPTOn_wordNYSndAdv hE hN hA).map (ComputableInPolyTime.optionIsSome (.of_eq fun _ => rfl))
private theorem runWith_wordToNYSub_nyOracle (E : WordExplicitCoinPKE) (N : WordNIZK)
    (A : Encryption.WordCCA2Adversary) (n : ℕ) (useSecond : Bool) (pk0 pk1 crs sk : List Bool) :
    ProbComp.eval (wordNYPhase1 E N useSecond A n (nyPack3 pk0 pk1 crs)
      (nyPack4 sk pk0 pk1 crs)) = ProbOracleComp.runWith
      (fun q (s : Unit) => PMF.pure ((if useSecond then nyOracle1 (E.atLevel n) (N.atLevel n)
        pk0 pk1 crs sk q else nyOracle0 (E.atLevel n) (N.atLevel n) pk0 pk1 crs sk q), s))
      ((wordToNYAdv A n).choose (pk0, pk1, crs)) () := by
  have h1 := runWith_wordToNYSub_gen (id : Unit → Unit)
    (fun q => if useSecond then nyOracle1 (E.atLevel n) (N.atLevel n) pk0 pk1 crs sk q
      else nyOracle0 (E.atLevel n) (N.atLevel n) pk0 pk1 crs sk q)
    (fun _ s => s) (fun _ s => s) (fun _ _ => rfl) (A.choose n (nyPack3 pk0 pk1 crs)) ()
  rw [show (fun p : Encryption.ChoiceOut (List Bool) × Unit => (p.1, id p.2)) = id from rfl,
    PMF.map_id] at h1
  have hO : (fun req (s : Unit) => pure (encOption encBits
      ((if useSecond then nyOracle1 (E.atLevel n) (N.atLevel n) pk0 pk1 crs sk (nyUnpack3 req.2)
        else nyOracle0 (E.atLevel n) (N.atLevel n) pk0 pk1 crs sk (nyUnpack3 req.2))), s)) =
    Encryption.cca2Phase1Oracle encBits (wordNYDecryptWith E N useSecond) n
      (nyPack4 sk pk0 pk1 crs) := by
    funext req s; cases useSecond <;>
      (simp only [Encryption.cca2Phase1Oracle, wordNYDecryptWith, nyOracle0, nyOracle1,
        WordExplicitCoinPKE.atLevel, WordNIZK.atLevel, nyUnpack4_nyPack4, Bool.false_eq_true,
        ↓reduceIte]; rfl)
  rw [hO] at h1; exact h1.symm

/-- **Asymptotic word-level Naor–Yung '90 IND-CCA1 security** (`naorYung_word_indcca1On`). -/
theorem naorYung_word_indcca1On (E : WordExplicitCoinPKE) (N : WordNIZK)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (hEPPT : E.IsPPT) (hEcorr : E.IsCorrect) (hNPPT : N.IsPPT)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Encryption.encChallengePairInput encBits) encBool)
    (hCPA : Encryption.INDCPAOn valid encBits E.keyGen E.encrypt)
    (hZK : N.IsAdaptiveZK (wordNYEqualRel E)) (hCRS : N.IsCRSIndist)
    (hSnd : N.IsSound (wordNYEqualRel E)) :
    Encryption.INDCCA1On (wordNYValid valid) encBits encBits
      (wordNYKeyGen E N) (wordNYEncrypt E N) (wordNYDecrypt E N) := by
  intro A ⟨hAPPT, hA0⟩
  have hzk := fun b => hZK (wordNYZKAdv E N valid A b)
    (isPPT_wordNYZKAdv hEPPT hNPPT hvalid hAPPT b) (wordNYZKAdv_isValid E N valid A b)
  have hcpa := fun u => hCPA (wordNYCPAAdv E N valid A u)
    (isPPT_wordNYCPAAdv hEPPT hNPPT hvalid hAPPT u)
  have hcrs := hCRS (wordNYCRSAdv E N A) (isPPTOn_wordNYCRSAdv hEPPT hNPPT hAPPT)
  have hsnd := hSnd (wordNYSndAdv E N A) (isPPTOn_wordNYSndAdv hEPPT hNPPT hAPPT)
  refine negligible_of_le
    (((((hzk false).add (hcpa false)).add ((hcrs.add hsnd).const_mul 2)).add (hcpa true)).add
      (hzk true)) fun n => ?_
  let En := E.atLevel n; let Nn := N.atLevel n; let An := wordToNYAdv A n
  have hCCA : ∀ b, ProbComp.eval (Encryption.cca2GameOn (wordNYValid valid) encBits
      (wordNYKeyGen E N) (wordNYEncrypt E N) (wordNYDecrypt E N) A b n) =
      nyCCA1GameOn (valid n) En Nn An b := fun b => by
    simp only [Encryption.cca2GameOn, wordNYKeyGen, wordNYEncrypt, wordNYValid, nyCCA1GameOn, En,
      Nn, An, WordExplicitCoinPKE.atLevel, WordNIZK.atLevel, wordToNYAdv, runDetOracle,
      nyUnpack3_nyPack3, Encryption.ChoiceOut.msg₀, Encryption.ChoiceOut.msg₁,
      Encryption.ChoiceOut.msgs, Encryption.ChoiceOut.state, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    congr 1; funext k0; congr 1; funext k1; congr 1; funext crs
    have hP1 := runWith_wordToNYSub_nyOracle E N A n false k0.1 k1.1 crs k0.2
    simp only [wordNYPhase1, Bool.false_eq_true, ↓reduceIte, wordToNYAdv] at hP1
    rw [hP1]; congr 1; funext chOut
    cases valid n k0.1 chOut.1.1.1 chOut.1.1.2 && valid n k1.1 chOut.1.1.1 chOut.1.1.2
    · rfl
    · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      congr 1; funext r0; congr 1; funext r1; congr 1; funext π
      let m := if b then chOut.1.1.2 else chOut.1.1.1
      let ct := nyPack3 (E.encryptDet n k0.1 m r0) (E.encryptDet n k1.1 m r1) π
      unfold wordPhase2Guess
      rw [interpret_eq_of_isQueryBounded_zero (O₁ := Encryption.cca2Phase2Oracle encBits
        (wordNYDecrypt E N) n (nyPack4 k0.2 k0.1 k1.1 crs) ct)
        (O₂ := Encryption.cca2Phase2Oracle encBits (fun _ _ _ => none) n [] ct)
        (hA0 n chOut.1.2 ct), ProbComp.eval_map, PMF.map]; rfl
  have hZKBoth : ∀ b,
      ProbComp.eval (N.zkRealGame (wordNYZKAdv E N valid A b) n) =
        Nn.zkRealGame (nyZKAdvOn (valid n) En Nn An b) ∧
      ProbComp.eval (N.zkSimGame (wordNYZKAdv E N valid A b) n) =
        Nn.zkSimGame (nyZKAdvOn (valid n) En Nn An b) := fun b => by
    constructor <;> (
      simp only [WordNIZK.zkRealGame, NIZKScheme.zkRealGame, WordNIZK.zkSimGame,
        NIZKScheme.zkSimGame, wordNYZKAdv, nyZKAdvOn, En, Nn, An, WordExplicitCoinPKE.atLevel,
        WordNIZK.atLevel, wordToNYAdv, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind]
      congr 1; funext x; congr 1; funext k0; congr 1; funext k1
      first | rw [runWith_wordToNYSub_nyOracle E N A n false k0.1 k1.1 x k0.2]
            | rw [runWith_wordToNYSub_nyOracle E N A n false k0.1 k1.1 x.1 k0.2]
      congr 1; funext chOut; congr 1; funext r0; congr 1; funext r1; congr 1; funext π
      cases valid n k0.1 chOut.1.1.1 chOut.1.1.2 && valid n k1.1 chOut.1.1.1 chOut.1.1.2 <;>
        simp [nyUnpack4_nyPack4])
  have hCPA : ∀ useFirst b, ProbComp.eval (Encryption.gameOn valid E.keyGen E.encrypt
      (wordNYCPAAdv E N valid A useFirst) b n) =
      En.cpaGameOn (valid n) (nyCPAAdvOn (valid n) En Nn An useFirst) b := fun useFirst b => by
    cases useFirst <;>
    · simp only [Encryption.gameOn, ExplicitCoinPKE.cpaGameOn, WordExplicitCoinPKE.encrypt,
        wordNYCPAAdv, nyCPAAdvOn, En, Nn, An, WordExplicitCoinPKE.atLevel, WordNIZK.atLevel,
        wordToNYAdv, Bool.false_eq_true, ↓reduceIte, Encryption.ChoiceOut.msg₀,
        Encryption.ChoiceOut.msg₁, Encryption.ChoiceOut.msgs, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      congr 1; funext kc; congr 1; funext ko; congr 1; funext ct
      first | rw [runWith_wordToNYSub_nyOracle E N A n false ko.1 kc.1 ct.1 ko.2]
            | rw [runWith_wordToNYSub_nyOracle E N A n true kc.1 ko.1 ct.1 ko.2]
      congr 1; funext chOut; congr 1; funext ro; cases valid n kc.1 chOut.1.1.1 chOut.1.1.2
      · rfl
      · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        congr 1; funext rc; cases valid n ko.1 chOut.1.1.1 chOut.1.1.2 <;> simp [nyUnpack3_nyPack3]
  have hBadEq : ∀ crs, ProbComp.eval (wordNYSndAdv E N A n crs) =
      (nySoundnessAdv En Nn An crs).map (Option.map fun p =>
        (nyPack4 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2, p.2)) := fun crs => by
    simp only [wordNYSndAdv, nySoundnessAdv, En, Nn, An, WordExplicitCoinPKE.atLevel,
      WordNIZK.atLevel, wordToNYAdv, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.map_comp]; congr 1; funext k0; congr 1; funext k1
    have hFB := congrArg (PMF.map Prod.snd) (runWith_wordToNYSub_gen (Option.map nyUnpack3)
      (nyOracle0 En Nn k0.1 k1.1 crs k0.2)
      (fun q s => s.or (if nyBadQuery En Nn k0.1 k1.1 k0.2 k1.2 crs q then some q else none))
      (fun ct s => s.or
        (if nyBadQuery En Nn k0.1 k1.1 k0.2 k1.2 crs (nyUnpack3 ct) then some ct else none))
      (fun ct s => by cases s <;> split_ifs <;> rfl) (A.choose n (nyPack3 k0.1 k1.1 crs)) none)
    have hO : (fun req (s : Option (List Bool)) =>
        pure (encOption encBits (nyOracle0 En Nn k0.1 k1.1 crs k0.2 (nyUnpack3 req.2)),
          s.or (if nyBadQuery En Nn k0.1 k1.1 k0.2 k1.2 crs (nyUnpack3 req.2)
            then some req.2 else none))) =
      wordFirstBadOracle
        (fun req => encOption encBits (wordNYDecrypt E N n (nyPack4 k0.2 k0.1 k1.1 crs) req))
        (fun req => let c := nyUnpack3 req;
          N.verify n crs (nyPack4 k0.1 k1.1 c.1 c.2.1) c.2.2 &&
            !(E.decrypt n k0.2 c.1 == E.decrypt n k1.2 c.2.1)) := by
      funext req s
      simp only [wordFirstBadOracle, wordNYDecrypt, wordNYDecryptWith, nyOracle0, nyBadQuery, En,
        Nn, WordExplicitCoinPKE.atLevel, WordNIZK.atLevel, nyUnpack4_nyPack4, Bool.false_eq_true,
        ↓reduceIte]
      rw [show ∀ a b : Option (List Bool), decide (a ≠ b) = !(a == b) from
        fun a b => by by_cases h : a = b <;> simp [h]]
    rw [hO] at hFB; simp only [Option.map_none, PMF.map_comp] at hFB
    change _ = (runFirstBad (nyOracle0 En Nn k0.1 k1.1 crs k0.2)
      (nyBadQuery En Nn k0.1 k1.1 k0.2 k1.2 crs)
      (wordToNYSub (A.choose n (nyPack3 k0.1 k1.1 crs))) none).map _
    rw [runFirstBad, hFB, PMF.map_comp, PMF.map]; congr 1; funext out; cases h : out.2 <;> simp [h]
  have hCRSEq : ∀ crs, ProbComp.eval (wordNYCRSAdv E N A n crs) = nyCRSAdv En Nn An crs :=
    fun crs => by
      simp only [wordNYCRSAdv, nyCRSAdv, ProbComp.eval_map, hBadEq, PMF.map_comp]
      congr 1; funext x; cases x <;> rfl
  have hSndEq : N.soundnessGame (wordNYEqualRel E) (wordNYSndAdv E N A) n =
      Nn.soundnessGame (nyEqualRel En) (nySoundnessAdv En Nn An) := by
    classical
    simp only [WordNIZK.soundnessGame, NIZKScheme.soundnessGame, hBadEq, PMF.bind_map, En, Nn,
      WordExplicitCoinPKE.atLevel, WordNIZK.atLevel]
    congr 1; funext crs; congr 1; funext res
    cases res with
    | none => rfl
    | some p =>
      rcases p with ⟨⟨pk0, pk1, c0, c1⟩, π⟩
      have hiff : (∃ w, wordNYEqualRel E n w (nyPack4 pk0 pk1 c0 c1)) ↔
          (∃ w, nyEqualRel (E.atLevel n) w (pk0, pk1, c0, c1)) :=
        ⟨fun ⟨w, hw⟩ => by
          simp only [wordNYEqualRel, nyUnpack4_nyPack4] at hw; exact ⟨nyUnpack3 w, hw⟩,
         fun ⟨⟨m, r0, r1⟩, h0, h1⟩ => ⟨nyPack3 m r0 r1, by
           simp only [wordNYEqualRel, nyUnpack3_nyPack3, nyUnpack4_nyPack4]; exact ⟨h0, h1⟩⟩⟩
      dsimp only [Option.map_some, Function.comp_def]
      congr 1; congr 1; exact decide_eq_decide.mpr (not_congr hiff)
  dsimp only [Pi.add_apply]
  rw [hCCA false, hCCA true, (hZKBoth false).1, (hZKBoth false).2, (hZKBoth true).1,
    (hZKBoth true).2, hCPA false false, hCPA false true, hCPA true false, hCPA true true, hSndEq,
    show ProbComp.eval (N.setup n >>= wordNYCRSAdv E N A n) = Nn.setup.bind (nyCRSAdv En Nn An) by
      simp [ProbComp.eval_bind, Nn, WordNIZK.atLevel, hCRSEq],
    show ProbComp.eval (N.simSetup n >>= fun ct => wordNYCRSAdv E N A n ct.1) =
      Nn.simSetup.bind fun ct => nyCRSAdv En Nn An ct.1 by
      simp [ProbComp.eval_bind, Nn, WordNIZK.atLevel, hCRSEq]]
  exact naorYung_cca1On_advantage_le (valid n) En Nn An (hEcorr n)

/-! ## Section 4: Dual-Key ElGamal Chaum–Pedersen Sigma Protocol and Fiat–Shamir NIZK -/

section DualKeyElGamal
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Dual-key equal-plaintexts relation over `G`. -/
@[expose] def dualKeyEqualPlaintextsRel (g : G) (w : ZMod q × ZMod q) :
    G × G × (G × G) × (G × G) → Prop
  | (u₀, u₁, ct₀, ct₁) =>
      w.1 • g = ct₀.1 ∧ w.2 • g = ct₁.1 ∧ w.1 • u₀ - w.2 • u₁ = ct₀.2 - ct₁.2
/-- Exact equivalence between `dualKeyEqualPlaintextsRel` and encrypting a common plaintext `m`
under two independent ElGamal public keys `(u₀, u₁)`. -/
theorem dualKeyEqualPlaintextsRel_iff (g u₀ u₁ : G) (ct₀ ct₁ : G × G) :
    (∃ r₀ r₁ : ZMod q, dualKeyEqualPlaintextsRel g (r₀, r₁) (u₀, u₁, ct₀, ct₁)) ↔
      ∃ (m : G) (r₀ r₁ : ZMod q), ct₀ = (r₀ • g, r₀ • u₀ + m) ∧ ct₁ = (r₁ • g, r₁ • u₁ + m) := by
  constructor
  · rintro ⟨r₀, r₁, h0, h1, hdiff⟩
    refine ⟨ct₀.2 - r₀ • u₀, r₀, r₁, Prod.ext h0.symm (add_sub_cancel _ _).symm,
      Prod.ext h1.symm ?_⟩
    have : r₁ • u₁ + (ct₀.2 - r₀ • u₀) = ct₀.2 - (r₀ • u₀ - r₁ • u₁) := by abel
    rw [this, hdiff, sub_sub_cancel]
  · rintro ⟨m, r₀, r₁, rfl, rfl⟩; exact ⟨r₀, r₁, rfl, rfl, (add_sub_add_right_eq_sub _ _ _).symm⟩
/-- Statement-dependent `ZMod q`-linear map `(r₀, r₁) ↦ (r₀ • g, r₁ • g, r₀ • u₀ - r₁ • u₁)`. -/
@[expose] def dualKeyEqualPlaintextsPsi (g : G) (y : G × G × (G × G) × (G × G)) :
    (ZMod q × ZMod q) →ₗ[ZMod q] (G × G × G) where
  toFun w := (w.1 • g, w.2 • g, w.1 • y.1 - w.2 • y.2.1)
  map_add' w₁ w₂ := by
    refine Prod.ext (add_smul _ _ _) (Prod.ext (add_smul _ _ _) ?_)
    simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' c w := by
    refine Prod.ext (smul_assoc c w.1 g) (Prod.ext (smul_assoc c w.2 g) ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub, smul_assoc]
/-- Statement target map `(u₀, u₁, (v₀, e₀), (v₁, e₁)) ↦ (v₀, v₁, e₀ - e₁)`. -/
@[expose] def dualKeyEqualPlaintextsTarget : G × G × (G × G) × (G × G) → G × G × G
  | (_, _, ct₀, ct₁) => (ct₀.1, ct₁.1, ct₀.2 - ct₁.2)
private theorem dualKeyPsi_eq_target_iff (g : G) (w : ZMod q × ZMod q)
    (y : G × G × (G × G) × (G × G)) :
    dualKeyEqualPlaintextsPsi g y w = dualKeyEqualPlaintextsTarget y ↔
      dualKeyEqualPlaintextsRel g w y := by
  rcases y with ⟨u₀, u₁, ct₀, ct₁⟩
  simp [dualKeyEqualPlaintextsPsi, dualKeyEqualPlaintextsTarget, dualKeyEqualPlaintextsRel,
    Prod.ext_iff]
/-- Injectivity of `dualKeyEqualPlaintextsPsi g y` for prime `q` and nonzero generator `g ≠ 0`. -/
theorem dualKeyEqualPlaintextsPsi_injective [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (y : G × G × (G × G) × (G × G)) : Function.Injective (dualKeyEqualPlaintextsPsi (q := q) g y) :=
  fun w₁ w₂ h => by
    simp only [dualKeyEqualPlaintextsPsi, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
    exact Prod.ext
      (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h.1, sub_self])).resolve_right hg))
      (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h.2.1, sub_self])).resolve_right hg))

variable [NeZero q] {C : Type} [DecidableEq G]

/-- Dual-key ElGamal Chaum–Pedersen Sigma protocol via `SigmaProtocol.linear`. -/
@[expose] noncomputable def dualKeyEqualPlaintexts (ι : C ↪ ZMod q) (g : G) :
    SigmaProtocol (ZMod q × ZMod q) (G × G × (G × G) × (G × G)) (G × G × G) C (ZMod q × ZMod q) :=
  SigmaProtocol.linear (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι
/-- Completeness of `dualKeyEqualPlaintexts`. -/
theorem dualKeyEqualPlaintexts_complete {ι : C ↪ ZMod q} {g : G} :
    (dualKeyEqualPlaintexts ι g).Complete (dualKeyEqualPlaintextsRel g) :=
  (linear_complete _ _ ι).mono fun w y h => (dualKeyPsi_eq_target_iff g w y).mpr h
/-- Special soundness of `dualKeyEqualPlaintexts` for prime `q`. -/
theorem dualKeyEqualPlaintexts_specialSoundness [Fact q.Prime] {ι : C ↪ ZMod q} {g : G} :
    (dualKeyEqualPlaintexts ι g).SpecialSoundness (dualKeyEqualPlaintextsRel (q := q) g)
      (linearExtract ι) :=
  (linear_specialSoundness _ _ ι).mono fun w y h => (dualKeyPsi_eq_target_iff g w y).mp h
/-- Special honest-verifier zero knowledge of `dualKeyEqualPlaintexts`. -/
theorem dualKeyEqualPlaintexts_specialHVZK {ι : C ↪ ZMod q} {g : G} :
    (dualKeyEqualPlaintexts ι g).SpecialHVZK (dualKeyEqualPlaintextsRel g)
      (linearSimulate (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι) :=
  (linear_specialHVZK _ _ ι).mono fun w y h => (dualKeyPsi_eq_target_iff g w y).mpr h
/-- Perfect completeness of the Fiat–Shamir NIZK instantiation of `dualKeyEqualPlaintexts`. -/
theorem dualKeyEqualPlaintexts_fiatShamirNIZK_complete [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G} {w : ZMod q × ZMod q} {y : G × G × (G × G) × (G × G)}
    (hwy : dualKeyEqualPlaintextsRel g w y)
    (cache : List (((G × G × (G × G) × (G × G)) × (G × G × G)) × C)) :
    (do
      let coins ← (dualKeyEqualPlaintexts ι g).commit w y
      let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle C)
        (fiatShamirNIZKProve (dualKeyEqualPlaintexts ι g) w y coins)).run cache
      let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle C)
        (fiatShamirNIZKVerify (dualKeyEqualPlaintexts ι g) y prf)).run cache'
      return acc) = PMF.pure true :=
  fiatShamirNIZK_complete dualKeyEqualPlaintexts_complete hwy cache
/-- Adaptive multi-theorem Fiat–Shamir NIZK ZK bound `Qp * (Qp + Qro) / q^2`. -/
theorem dualKeyEqualPlaintexts_fiatShamirNIZK_zk_le [Fact q.Prime] [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G} (hg : g ≠ 0)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod q × ZMod q) (G × G × (G × G) × (G × G))
      (G × G × G) C (ZMod q × ZMod q)) Bool} {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    (Game.advantage
      (fiatShamirNIZKRealGame (dualKeyEqualPlaintexts ι g)
        (fun w y => decide (dualKeyEqualPlaintextsPsi g y w = dualKeyEqualPlaintextsTarget y)) D)
      (fiatShamirNIZKSimGame
        (linearSimulate (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι)
        (fun w y => decide (dualKeyEqualPlaintextsPsi g y w = dualKeyEqualPlaintextsTarget y)) D) :
      ℝ) ≤ Qp * (Qp + Qro) / (q : ℝ) ^ 2 := by
  have h := linear_advantage_fiatShamirNIZKRealGame_simGame_le
    (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι
    (fun _ y _ => dualKeyEqualPlaintextsPsi_injective hg y) hD
  unfold dualKeyEqualPlaintexts; simpa [Fintype.card_prod, ZMod.card, sq] using h
/-- Plain ROM proof-of-knowledge bound for Fiat–Shamir NIZK of `dualKeyEqualPlaintexts`. -/
theorem dualKeyEqualPlaintexts_fiatShamirNIZK_pok_le [Fact q.Prime] [Fintype C] [Nonempty C]
    [DecidableEq C] {ι : C ↪ ZMod q} {g : G}
    (A : NIZKProver (G × G × (G × G) × (G × G)) (G × G × G) C (ZMod q × ZMod q))
    {Qro : ℕ} (y : G × G × (G × G) × (G × G))
    (hQro : ∀ s, OracleComp.IsQueryBounded (A.prove y s) Qro) :
    (Game.succProbability (fiatShamirNIZKPokGame (dualKeyEqualPlaintexts ι g) A y) : ℝ) ≤
      (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability
          (fiatShamirNIZKExtractGame
            (fun w y => dualKeyEqualPlaintextsPsi g y w = dualKeyEqualPlaintextsTarget y)
            (fiatShamirNIZKExtract (dualKeyEqualPlaintexts ι g) (linearExtract ι) A Qro y) y)) :=
  linear_succProbability_fiatShamirNIZKPokGame_le _ _ ι A y hQro
/-- Connection to `PrimeOrderGroupFamily`: dual-key ElGamal satisfies `dualKeyEqualPlaintextsRel`
and decrypts to `m` under both keys. -/
theorem elGamal_dualKeyEqualPlaintextsRel (F : PrimeOrderGroupFamily) (d : F.Desc)
    (m : F.Carrier d) (sk₀ sk₁ r₀ r₁ : ZMod (F.order d)) :
    let u₀ := sk₀ • F.generator d; let u₁ := sk₁ • F.generator d
    let ct₀ := F.elGamalEncrypt d u₀ m r₀; let ct₁ := F.elGamalEncrypt d u₁ m r₁
    dualKeyEqualPlaintextsRel (F.generator d) (r₀, r₁) (u₀, u₁, ct₀, ct₁) ∧
      F.elGamalDecrypt d sk₀ ct₀ = m ∧ F.elGamalDecrypt d sk₁ ct₁ = m :=
  ⟨⟨rfl, rfl, by simp [PrimeOrderGroupFamily.elGamalEncrypt]⟩,
    F.elGamalDecrypt_elGamalEncrypt d sk₀ r₀ m, F.elGamalDecrypt_elGamalEncrypt d sk₁ r₁ m⟩

end DualKeyElGamal
/-! ## Section 5: Malleability Separation (IND-CCA1 ≠ IND-CCA2) and Concrete `ZMod 5` Witness -/
/-- Dummy-bit-padded NIZK: prepends `false` to proofs while verification ignores the leading bit. -/
@[expose] def padBitNIZK (N : WordNIZK) : WordNIZK where
  setup := N.setup; prove n crs x w := (false :: ·) <$> N.prove n crs x w
  verify n crs x π := !(π == []) && N.verify n crs x π.tail
  simSetup := N.simSetup; simProve n crs trap x := (false :: ·) <$> N.simProve n crs trap x
/-- 1-query Phase-2 malleability map flipping the padded leading proof bit to `true`. -/
@[expose] def maulFlipProofBit (ct : List Bool) : List Bool :=
  let c := nyUnpack3 ct; nyPack3 c.1 c.2.1 (true :: c.2.2.tail)
private theorem padBitNIZK_isPPT {N : WordNIZK} (hN : N.IsPPT) : (padBitNIZK N).IsPPT where
  setup := hN.setup; prove := hN.prove.map (by fun_prop)
  verify := by
    have hPi := (ComputableInPolyTime.snd encUnary
      (encPair encBits (encPair encBits encBits))).snd'.snd'
    have h1 := ComputableInPolyTime.bool_not.comp (hPi.beq (.const []))
    have h2 := hN.verify.comp ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.snd _ _).fst'.prod ((ComputableInPolyTime.snd _ _).snd'.fst'.prod
        (by fun_prop : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
          p.2.2.2.tail) _ encBits))))
    exact h1.bool_and' h2
  simSetup := hN.simSetup; simProve := hN.simProve.map (by fun_prop)
private theorem padBitNIZK_isAdaptiveZK {N : WordNIZK} {Rel : ℕ → List Bool → List Bool → Prop}
    (hZK : N.IsAdaptiveZK Rel) : (padBitNIZK N).IsAdaptiveZK Rel := by
  intro D hDPPT hDVal
  let D' : WordZKAdv := { choose := D.choose, guess := fun n st π => D.guess n st (false :: π) }
  have hD'PPT : D'.IsPPT := ⟨hDPPT.choose, hDPPT.guess.preprocess
    (prepare := fun p : ℕ × List Bool × List Bool => (p.1, p.2.1, false :: p.2.2)) (by fun_prop)⟩
  simpa [WordNIZK.zkRealGame, WordNIZK.zkSimGame, padBitNIZK, D', ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def] using hZK D' hD'PPT hDVal
private theorem padBitNIZK_isSound {N : WordNIZK} {Rel : ℕ → List Bool → List Bool → Prop}
    (hSnd : N.IsSound Rel) : (padBitNIZK N).IsSound Rel := by
  intro B hBPPT
  let strip : Option (List Bool × List Bool) → Option (List Bool × List Bool) := fun
    | none => none
    | some p => if p.2 == [] then none else some (p.1, p.2.tail)
  have hStrip : ComputableInPolyTime strip (encOption (encPair encBits encBits))
      (encOption (encPair encBits encBits)) := by
    have hId : ComputableInPolyTime (fun x => x) (encOption (encPair encBits encBits))
        (encOption (encPair encBits encBits)) := .of_eq fun _ => rfl
    have hBody : ComputableInPolyTime
        (fun q : Option (List Bool × List Bool) × (List Bool × List Bool) =>
          if q.2.2 == [] then none else some (q.2.1, q.2.2.tail))
        (encPair (encOption (encPair encBits encBits)) (encPair encBits encBits))
        (encOption (encPair encBits encBits)) :=
      ComputableInPolyTime.ite ((ComputableInPolyTime.snd _ _).snd'.beq (.const [])) (.const none)
        ((ComputableInPolyTime.optionSome (encPair encBits encBits)).comp (by fun_prop))
    convert ComputableInPolyTime.optionElimWithInput
      (body := fun _ p => if p.2 == [] then none else some (p.1, p.2.tail))
      hId (.const none) hBody using 1; funext x; cases x <;> rfl
  refine negligible_of_le (hSnd (fun n crs => strip <$> B n crs) (hBPPT.map hStrip)) fun n =>
    le_of_eq (congrArg Game.succProbability ?_)
  classical
  simp only [WordNIZK.soundnessGame, padBitNIZK, ProbComp.eval_map, PMF.bind_map]
  congr 1; funext crs; congr 1; funext r
  cases r with | none => rfl | some p => cases h : p.2 <;> simp [strip, h]

/-- **IND-CCA1 vs. IND-CCA2 separation for Naor–Yung '90** (`naorYung_malleable_not_cca2`):
padding a dummy bit onto a sound ZK NIZK preserves `INDCCA1On` while breaking `INDCCA2On` in a
single Phase-2 query (justifying simulation-soundness [Sahai '99] for CCA2). -/
theorem naorYung_malleable_not_cca2 (E : WordExplicitCoinPKE) (N : WordNIZK)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (hEPPT : E.IsPPT) (hEcorr : E.IsCorrect) (hNPPT : N.IsPPT)
    (hNcomp : N.IsComplete (wordNYEqualRel E))
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Encryption.encChallengePairInput encBits) encBool)
    (hCPA : Encryption.INDCPAOn valid encBits E.keyGen E.encrypt)
    (hZK : N.IsAdaptiveZK (wordNYEqualRel E)) (hCRS : N.IsCRSIndist)
    (hSnd : N.IsSound (wordNYEqualRel E)) (msg₀ msg₁ : ℕ → List Bool → List Bool)
    (hmsg₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₀ n pk) (encPair encUnary encBits) encBits)
    (hmsg₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₁ n pk) (encPair encUnary encBits) encBits)
    (hadm : ∀ n, ∀ keys ∈ (ProbComp.eval (wordNYKeyGen E (padBitNIZK N) n)).support,
      wordNYValid valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hne : ∀ n, ∀ keys ∈ (ProbComp.eval (wordNYKeyGen E (padBitNIZK N) n)).support,
      msg₀ n keys.1 ≠ msg₁ n keys.1) :
    Encryption.INDCCA1On (wordNYValid valid) encBits encBits
      (wordNYKeyGen E (padBitNIZK N)) (wordNYEncrypt E (padBitNIZK N))
      (wordNYDecrypt E (padBitNIZK N)) ∧
    ¬ Encryption.INDCCA2On (wordNYValid valid) encBits encBits
      (wordNYKeyGen E (padBitNIZK N)) (wordNYEncrypt E (padBitNIZK N))
      (wordNYDecrypt E (padBitNIZK N)) := by
  refine ⟨naorYung_word_indcca1On E (padBitNIZK N) valid hEPPT hEcorr (padBitNIZK_isPPT hNPPT)
    hvalid hCPA (padBitNIZK_isAdaptiveZK hZK) hCRS (padBitNIZK_isSound hSnd),
    Encryption.not_indcca2On_of_maulAdversary (msg₀ := msg₀) (msg₁ := msg₁)
      (maul := fun _ _ ct => maulFlipProofBit ct)
      (target := fun n pk => encOption encBits (some (msg₁ n pk)))
      hmsg₀ hmsg₁ (by unfold maulFlipProofBit; fun_prop)
      ((ComputableInPolyTime.optionSome encBits).comp hmsg₁).encoding_comp hadm ?_⟩
  intro n bit keys hkeys ct hct
  simp only [wordNYKeyGen, wordNYEncrypt, padBitNIZK, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hkeys hct
  obtain ⟨k0, hk0, k1, hk1, crs, hcrs, rfl⟩ := hkeys
  simp only [nyUnpack3_nyPack3] at hct; obtain ⟨r0, _, r1, _, _, ⟨π, hπ, rfl⟩, rfl⟩ := hct
  set m := if bit then msg₁ n (nyPack3 k0.1 k1.1 crs) else msg₀ n (nyPack3 k0.1 k1.1 crs)
  have hvis := hNcomp n crs hcrs _ _ (by simp [wordNYEqualRel]) π hπ
  refine ⟨fun heq => by
    have h := congrArg (fun w => (nyUnpack3 w).2.2) heq; simp [maulFlipProofBit] at h, ?_⟩
  have hdec : wordNYDecrypt E (padBitNIZK N) n (nyPack4 k0.2 k0.1 k1.1 crs)
      (maulFlipProofBit (nyPack3 (E.encryptDet n k0.1 m r0)
        (E.encryptDet n k1.1 m r1) (false :: π))) = some m := by
    simp only [wordNYDecrypt, wordNYDecryptWith, maulFlipProofBit, padBitNIZK, nyUnpack4_nyPack4,
      nyUnpack3_nyPack3, List.tail_cons, hvis, ↓reduceIte, Bool.false_eq_true]
    exact hEcorr n k0 hk0 m r0
  rw [hdec, (encOption encBits).injective.eq_iff, Option.some.injEq]
  cases bit
  · simp only [Bool.false_eq_true, iff_false]
    exact hne n _ (by simp only [wordNYKeyGen, padBitNIZK, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]; exact ⟨k0, hk0, k1, hk1, crs, hcrs, rfl⟩)
  · simp [m]

/-- Concrete non-vacuity witness over `ZMod 5` (`g = 1, u₀ = 2, u₁ = 3, m = 4, r₀ = 1, r₁ = 2`):
verifies `g ≠ 0`, `dualKeyEqualPlaintextsRel`, ElGamal decryption, Sigma completeness, and flip. -/
theorem witness_ny90_zmod5 :
    let g : ZMod 5 := 1; let u₀ : ZMod 5 := 2; let u₁ : ZMod 5 := 3
    let m : ZMod 5 := 4; let r₀ : ZMod 5 := 1; let r₁ : ZMod 5 := 2
    let ct₀ : ZMod 5 × ZMod 5 := (r₀ • g, r₀ • u₀ + m)
    let ct₁ : ZMod 5 × ZMod 5 := (r₁ • g, r₁ • u₁ + m)
    let P := dualKeyEqualPlaintexts (Function.Embedding.refl (ZMod 5)) g
    g ≠ 0 ∧ dualKeyEqualPlaintextsRel g (r₀, r₁) (u₀, u₁, ct₀, ct₁) ∧
    ct₀.2 - (2 : ZMod 5) • ct₀.1 = m ∧ ct₁.2 - (3 : ZMod 5) • ct₁.1 = m ∧
    (∀ c : ZMod 5, ∀ tz ∈ (P.transcript (r₀, r₁) (u₀, u₁, ct₀, ct₁) c).support,
      P.Accepts (u₀, u₁, ct₀, ct₁) tz.1 c tz.2) ∧
    (let ct := nyPack3 [false] [true] (false :: [true]);
      maulFlipProofBit ct ≠ ct ∧
      nyUnpack3 (maulFlipProofBit ct) = ([false], [true], [true, true])) := by
  have hrel : dualKeyEqualPlaintextsRel (1 : ZMod 5) (1, 2)
      (2, 3, ((1 : ZMod 5) • 1, (1 : ZMod 5) • 2 + 4),
        ((2 : ZMod 5) • 1, (2 : ZMod 5) • 3 + 4)) := ⟨rfl, rfl, by decide⟩
  refine ⟨by decide, hrel, by decide, by decide,
    fun c tz htz => dualKeyEqualPlaintexts_complete _ _ hrel c tz htz,
    fun h => by have := congrArg (fun w => (nyUnpack3 w).2.2) h; simp [maulFlipProofBit] at this,
    by simp [maulFlipProofBit]⟩

end PaperLib.InformationTheory.Cryptography.PublicKeyEncryption
