module

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG

import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Verifiable Random Functions and the Dodis–Yampolskiy '05 Construction

This module formalizes the core interface, construction, algebraic hardness assumption, and
polynomial-division algebra for Verifiable Random Functions (VRFs):

1. **Canonical VRF interface (Micali–Rabin–Vadhan, FOCS 1999)**: the `VRF` scheme carrier
   (`keyGen`, `eval`, `verify`), completeness (`VRF.CompleteOn`), uniqueness (`VRF.UniqueOn`,
   `VRF.StronglyUniqueOn`), selective and adaptive pseudorandomness games (`VRF.SelectiveGame`,
   `VRF.AdaptiveGame`, `VRF.selectiveAdvantage`, `VRF.adaptiveAdvantage`), and the generic
   exact guessing reduction from adaptive to selective pseudorandomness on any finite domain
   (`VRF.adaptiveAdvantage_eq_card_mul_avg_selective`).
2. **Dodis–Yampolskiy '05 VRF without random oracles (PKC 2005)**: over any asymmetric prime-order
   `Cslib.Crypto.PairingGroupFamily`, defines the fixed-generator evaluation/verification core
   (`dyEval`, `dyVerify`) and randomized-generator VRF (`dyVRF`, `dyVRFOn`), proves completeness
   (`dyVRF_complete`, `dyVRF_completeOn`) and unconditional uniqueness even against malicious keys
   (`dyVRF_unique`, `dyVRF_stronglyUniqueOn`, `dyVRF_uniqueOn`), defines the asymmetric Decision
   `Q`-BDHI assumption (`qDBDHIRealExperiment`, `qDBDHIRandomExperiment`, `qDBDHIAdvantage`,
   `DecisionQDBDHI`), and proves the degree-`Q` polynomial-division algebra (`dyPoly`,
   `dyQueryPoly`, `dyChallengeQuot`, `dy_challenge_identity`).

For the selective and adaptive `Q`-DBDHI security reductions (`dyVRF_selective_pr_of_qDBDHI`,
`dyVRF_adaptive_pr_of_polyDomain`) and concrete `ZMod 11` non-vacuity witnesses, see
`PaperLib.InformationTheory.Cryptography.VerifiableRandomFunction.DodisYampolskiySecurity`.

## Main definitions

- `VRF`, `VRF.CompleteOn`, `VRF.UniqueOn`, `VRF.StronglyUniqueOn`: canonical VRF interface.
- `VRF.SelectiveAdversary`, `VRF.AdaptiveAdversary`, `VRF.adaptiveToSelective`,
  `VRF.SelectiveGame`, `VRF.AdaptiveGame`, `VRF.selectiveAdvantage`, `VRF.adaptiveAdvantage`:
  selective and adaptive VRF pseudorandomness experiments.
- `dyEval`, `dyVerify`, `DYPublicKey`, `DYSecretKey`, `dyVRF`, `dyVRFOn`: the Dodis–Yampolskiy
  pairing-based VRF (fixed-generator core and randomized-generator `VRF` instance).
- `QDBDHIDistinguisher`, `qDBDHIRealExperiment`, `qDBDHIRandomExperiment`, `qDBDHIAdvantage`,
  `QDBDHIInput`, `encQDBDHIInput`, `QDBDHIFamilyDistinguisher`, `qDBDHIRealGame`,
  `qDBDHIRandomGame`, `DecisionQDBDHI`: asymmetric Decision `Q`-BDHI experiments and assumption.
- `dyPoly`, `dyQueryPoly`, `dyChallengeQuot`: degree-`Q` reduction polynomials.

## Main results

- `VRF.adaptiveAdvantage_eq_card_mul_avg_selective`: exact factor-`|X|` identity linking adaptive
  VRF advantage to selective VRF advantage averaged over a uniform target guess `x* ←$ X`.
- `dyVRF_complete`, `dyVRF_completeOn`: completeness on all valid inputs with `s + x ≠ 0`.
- `dyVRF_unique`: unconditional output and proof uniqueness for EVERY `pk : P.G₁.Carrier d`
  (even maliciously chosen).
- `dyVRF_stronglyUniqueOn`, `dyVRF_uniqueOn`: unconditional uniqueness for all non-identity base
  generators in `dyVRF` / `dyVRFOn`.
- `dy_challenge_identity`: exact degree-`Q` algebraic identity
  `p(α) * f(α) + f(0) * p(α) + f(0)^2 * α⁻¹ = f(α)^2 * α⁻¹`.

## References

- S. Micali, M. O. Rabin, and S. P. Vadhan, *Verifiable Random Functions*, 40th Annual Symposium
  on Foundations of Computer Science (FOCS 1999), IEEE, pp. 120–130,
  doi:10.1109/SFFCS.1999.814584.
- Y. Dodis and A. Yampolskiy, *A Verifiable Random Function with Short Proofs and Keys*, PKC 2005,
  LNCS 3386, pp. 416–431, doi:10.1007/978-3-540-30580-4_28.
- D. Boneh and X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004, LNCS 3027, pp. 223–238, doi:10.1007/978-3-540-24676-3_14.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.VerifiableRandomFunction

open Cslib Cslib.Crypto Cslib.Probability Polynomial Finset Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.PolynomialCommitment
open scoped BigOperators ENNReal NNReal

/-! ## Layer 1: Canonical VRF Interface (Micali–Rabin–Vadhan '99) -/

/-- A Verifiable Random Function (VRF) scheme (Micali–Rabin–Vadhan, FOCS 1999) with public keys
`PK`, secret keys `SK`, domain `X`, output range `Y`, and proofs `Proof`. -/
structure VRF (PK SK X Y Proof : Type) where
  /-- Probabilistic key generation producing a public/secret key pair `(pk, sk)`. -/
  keyGen : ProbComp (PK × SK)
  /-- Deterministic evaluation producing the pseudorandom value `y` and proof `π`. -/
  eval : SK → X → Y × Proof
  /-- Deterministic verification checking whether `π` certifies `y` at input `x` under `pk`. -/
  verify : PK → X → Y → Proof → Bool

namespace VRF

variable {PK SK X Y Proof : Type}

/-- Completeness of a VRF on all key pairs in the support of `keyGen` and all inputs satisfying
`Valid sk x`. -/
@[expose] def CompleteOn (vrf : VRF PK SK X Y Proof) (Valid : SK → X → Prop) : Prop :=
  ∀ pk sk, (pk, sk) ∈ (ProbComp.eval vrf.keyGen).support →
    ∀ x, Valid sk x →
      let res := vrf.eval sk x
      vrf.verify pk x res.1 res.2 = true

/-- Output uniqueness of a VRF (Micali–Rabin–Vadhan, FOCS 1999): for every public key satisfying
`ValidPK pk` and every input `x`, at most one output `y` has a verifying proof. -/
@[expose] def UniqueOn (vrf : VRF PK SK X Y Proof) (ValidPK : PK → Prop) : Prop :=
  ∀ pk, ValidPK pk → ∀ x y₁ y₂ π₁ π₂,
    vrf.verify pk x y₁ π₁ = true → vrf.verify pk x y₂ π₂ = true → y₁ = y₂

/-- Strong uniqueness (unique output and unique proof) of a VRF for every public key satisfying
`ValidPK pk`. -/
@[expose] def StronglyUniqueOn (vrf : VRF PK SK X Y Proof) (ValidPK : PK → Prop) : Prop :=
  ∀ pk, ValidPK pk → ∀ x y₁ y₂ π₁ π₂,
    vrf.verify pk x y₁ π₁ = true → vrf.verify pk x y₂ π₂ = true → y₁ = y₂ ∧ π₁ = π₂

/-- Strong uniqueness immediately implies standard VRF output uniqueness. -/
theorem StronglyUniqueOn.uniqueOn {vrf : VRF PK SK X Y Proof} {ValidPK : PK → Prop}
    (h : vrf.StronglyUniqueOn ValidPK) : vrf.UniqueOn ValidPK :=
  fun pk hpk x y₁ y₂ π₁ π₂ h₁ h₂ => (h pk hpk x y₁ y₂ π₁ π₂ h₁ h₂).1

/-! ### Oracle Runners and Selective / Adaptive Adversaries -/

/-- Run an oracle program against an oracle defined on `X \ {forbid}`, aborting immediately with
`none` if `forbid` is ever queried. -/
@[expose] def runGuard [DecidableEq X] {R α : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R)
    (prog : ProbOracleComp (fun _ : X => R) α) : ProbComp (Option α) :=
  OptionT.run <|
    OracleComp.interpret
      (OracleComp.sumHandler
        (m := OptionT ProbComp)
        (fun n => OptionT.lift (ProbComp.unifFin n))
        (fun x => if h : x = forbid then OptionT.mk (pure none) else OptionT.lift (O ⟨x, h⟩)))
      prog

/-- Run a Boolean oracle program against an oracle on `X \ {forbid}`, returning `false` if `forbid`
is ever queried. -/
@[expose] def runWithout [DecidableEq X] {R : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R)
    (prog : ProbOracleComp (fun _ : X => R) Bool) : ProbComp Bool :=
  (·.getD false) <$> runGuard forbid O prog

/-- Run an oracle program against a deterministic oracle `O`, prepending every queried point onto
the query log `qs`. -/
@[expose] def runLogged {R α : Type} (O : X → R)
    (prog : ProbOracleComp (fun _ : X => R) α) (qs : List X) : ProbComp (α × List X) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (m := StateT (List X) ProbComp)
      (fun n => StateT.lift (ProbComp.unifFin n))
      (fun x => fun log => pure (O x, x :: log)))
    prog).run qs

private theorem runGuard_pure [DecidableEq X] {R α : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R) (a : α) :
    runGuard forbid O (pure a) = pure (some a) := rfl

private theorem runGuard_bind [DecidableEq X] {R α β : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R)
    (prog : ProbOracleComp (fun _ : X => R) α)
    (next : α → ProbOracleComp (fun _ : X => R) β) :
    runGuard forbid O (prog >>= next) =
      runGuard forbid O prog >>= fun
        | none => pure none
        | some a => runGuard forbid O (next a) := by
  simp only [runGuard, OracleComp.interpret_bind, OptionT.run_bind, Option.elimM]
  congr 1; funext o; cases o <;> rfl

private theorem runGuard_sample_unifFin_bind [DecidableEq X] {R α : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : X => R) α) :
    runGuard forbid O (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) =
      ProbComp.unifFin n >>= fun i => runGuard forbid O (cont i) := by
  rw [runGuard_bind]
  simp only [runGuard, ProbOracleComp.sample_unifFin, OracleComp.interpret_query,
    OptionT.run_lift, bind_assoc, pure_bind]

private theorem runGuard_query_bind [DecidableEq X] {R α : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R) (x : X)
    (cont : R → ProbOracleComp (fun _ : X => R) α) :
    runGuard forbid O (ProbOracleComp.query x >>= cont) =
      if h : x = forbid then pure none else O ⟨x, h⟩ >>= fun r => runGuard forbid O (cont r) := by
  rw [runGuard_bind]
  simp only [runGuard, ProbOracleComp.query, OracleComp.interpret_query, OracleComp.sumHandler]
  split_ifs with h
  · simp only [OptionT.run_mk, pure_bind]
  · simp only [OptionT.run_lift, bind_assoc, pure_bind]

private theorem runLogged_pure {R α : Type} (O : X → R) (a : α) (qs : List X) :
    runLogged O (pure a) qs = pure (a, qs) := rfl

private theorem runLogged_sample_unifFin_bind {R α : Type} (O : X → R) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : X => R) α) (qs : List X) :
    runLogged O (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) qs =
      ProbComp.unifFin n >>= fun i => runLogged O (cont i) qs := by
  simp only [runLogged, OracleComp.interpret_bind, ProbOracleComp.sample_unifFin,
    OracleComp.interpret_query, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

private theorem runLogged_query_bind {R α : Type} (O : X → R) (x : X)
    (cont : R → ProbOracleComp (fun _ : X => R) α) (qs : List X) :
    runLogged O (ProbOracleComp.query x >>= cont) qs =
      runLogged O (cont (O x)) (x :: qs) := by
  simp only [runLogged, OracleComp.interpret_bind, ProbOracleComp.query,
    OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind]
  dsimp only [StateT.run]
  rw [pure_bind]

/-- Exact correspondence between a logged run against `O` filtered by `forbid ∉ log` and a guarded
run against `O` restricted to `X \ {forbid}`. -/
theorem eval_runLogged_guard_eq_runGuard [DecidableEq X] {R α : Type} (forbid : X)
    (O : X → R) (prog : ProbOracleComp (fun _ : X => R) α) (qs : List X) :
    (ProbComp.eval (runLogged O prog qs)).bind
        (fun res => if forbid ∈ res.2 then PMF.pure none else PMF.pure (some res.1)) =
      if forbid ∈ qs then PMF.pure none
      else ProbComp.eval (runGuard forbid (fun x => pure (O x.1)) prog) := by
  induction prog using ProbOracleComp.induction generalizing qs with
  | pure a =>
    simp only [runLogged_pure, runGuard_pure, ProbComp.eval_pure, PMF.pure_bind]
  | sample_bind n cont ih =>
    rw [runLogged_sample_unifFin_bind, runGuard_sample_unifFin_bind, ProbComp.eval_bind,
      PMF.bind_bind]
    split_ifs with hqs
    · calc
        (ProbComp.eval (ProbComp.unifFin n)).bind (fun i =>
            (ProbComp.eval (runLogged O (cont i) qs)).bind
              (fun res => if forbid ∈ res.2 then PMF.pure none else PMF.pure (some res.1)))
          = (ProbComp.eval (ProbComp.unifFin n)).bind (fun _ => PMF.pure none) := by
              congr 1; funext i; simp only [ih i qs, hqs, ↓reduceIte]
        _ = PMF.pure none := PMF.bind_const _ _
    · rw [ProbComp.eval_bind]
      congr 1; funext i
      simp only [ih i qs, hqs, ↓reduceIte]
  | query_bind x cont ih =>
    rw [runLogged_query_bind, runGuard_query_bind, ih (O x) (x :: qs)]
    by_cases hqs : forbid ∈ qs
    · have hmem : forbid ∈ x :: qs := List.mem_cons_of_mem x hqs
      simp only [hqs, hmem, ↓reduceIte]
    · simp only [hqs, ↓reduceIte]
      by_cases hx : x = forbid
      · subst hx
        simp
      · have hnotmem : forbid ∉ x :: qs := by
          simp [hqs, Ne.symm hx]
        simp [hx, hnotmem]

/-- A selective VRF distinguisher: given public key `pk` and challenge output `y*` for a fixed
target `x*`, it has oracle access to VRF evaluations on `X \ {x*}` and outputs a bit. -/
abbrev SelectiveAdversary (PK X Y Proof : Type) : Type :=
  PK → Y → ProbOracleComp (fun _ : X => Y × Proof) Bool

/-- An adaptive VRF distinguisher: Phase 1 queries the evaluation oracle and picks a challenge input
`x*` together with state `st`; Phase 2 receives the challenge output `y*` and `st`, continues
querying the evaluation oracle, and outputs a bit. -/
structure AdaptiveAdversary (PK X Y Proof : Type) where
  /-- State carried from Phase 1 to Phase 2. -/
  State : Type
  /-- Phase 1: given `pk` and oracle access to `eval`, output challenge input `x*` and state. -/
  phase1 : PK → ProbOracleComp (fun _ : X => Y × Proof) (X × State)
  /-- Phase 2: given challenge `y*` and Phase-1 state, continue querying `eval` and output a bit. -/
  phase2 : Y → State → ProbOracleComp (fun _ : X => Y × Proof) Bool

/-- Turn an adaptive VRF adversary into a selective VRF adversary targeting `xStar`: runs Phase 1
and aborts with `false` unless Phase 1 chooses `xStar`, in which case it runs Phase 2. -/
@[expose] def adaptiveToSelective [DecidableEq X] (xStar : X)
    (A : AdaptiveAdversary PK X Y Proof) : SelectiveAdversary PK X Y Proof :=
  fun pk yStar => do
    let res ← A.phase1 pk
    if res.1 = xStar then A.phase2 yStar res.2 else pure false

/-! ### Selective and Adaptive Pseudorandomness Games -/

/-- The selective VRF pseudorandomness experiment (`isRandom = false` gives the real VRF output
`(vrf.eval sk xStar).1`; `isRandom = true` gives a uniform output `$ᵗ Y`). Any oracle query to
`xStar` immediately aborts with `false`. -/
@[expose] noncomputable def selectiveExperiment [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (isRandom : Bool) (xStar : X)
    (A : SelectiveAdversary PK X Y Proof) : Experiment := do
  let (pk, sk) ← vrf.keyGen
  let yStar ← if isRandom then $ᵗ Y else pure (vrf.eval sk xStar).1
  runWithout xStar (fun x => pure (vrf.eval sk x.1)) (A pk yStar)

/-- The selective VRF pseudorandomness game distribution (`PMF Bool`). -/
@[expose] noncomputable def SelectiveGame [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (isRandom : Bool) (xStar : X)
    (A : SelectiveAdversary PK X Y Proof) : Game :=
  ProbComp.eval (vrf.selectiveExperiment isRandom xStar A)

/-- The selective VRF distinguishing advantage of `A` at target `xStar`. -/
@[expose] noncomputable def selectiveAdvantage [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (xStar : X)
    (A : SelectiveAdversary PK X Y Proof) : ℝ≥0 :=
  Game.advantage (vrf.SelectiveGame false xStar A) (vrf.SelectiveGame true xStar A)

/-- The adaptive VRF pseudorandomness experiment (`isRandom = false` gives the real VRF output at
the adversary's chosen `x*`; `isRandom = true` gives a uniform output `$ᵗ Y`). If the adversary
ever queries `x*` in either phase, the experiment returns `false`. -/
@[expose] noncomputable def adaptiveExperiment [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (isRandom : Bool)
    (A : AdaptiveAdversary PK X Y Proof) : Experiment := do
  let (pk, sk) ← vrf.keyGen
  let ((xStar, st), qs₁) ← runLogged (vrf.eval sk) (A.phase1 pk) []
  let yStar ← if isRandom then $ᵗ Y else pure (vrf.eval sk xStar).1
  let (b, qs₂) ← runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁
  pure (b && decide (xStar ∉ qs₂))

/-- The adaptive VRF pseudorandomness game distribution (`PMF Bool`). -/
@[expose] noncomputable def AdaptiveGame [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (isRandom : Bool)
    (A : AdaptiveAdversary PK X Y Proof) : Game :=
  ProbComp.eval (vrf.adaptiveExperiment isRandom A)

/-- The adaptive VRF distinguishing advantage of `A`. -/
@[expose] noncomputable def adaptiveAdvantage [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (A : AdaptiveAdversary PK X Y Proof) : ℝ≥0 :=
  Game.advantage (vrf.AdaptiveGame false A) (vrf.AdaptiveGame true A)

/-! ### Exact Adaptive-to-Selective Guessing Reduction -/

private theorem eval_adaptive_at_eq_selective [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (isRandom : Bool) (pk : PK) (sk : SK) (xGuess : X)
    (A : AdaptiveAdversary PK X Y Proof) :
    ProbComp.eval (do
        let ((xStar, st), qs₁) ← runLogged (vrf.eval sk) (A.phase1 pk) []
        let yStar ← if isRandom then $ᵗ Y else pure (vrf.eval sk xStar).1
        let (b, qs₂) ← runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁
        pure (b && decide (xStar = xGuess) && decide (xStar ∉ qs₂))) =
      ProbComp.eval (do
        let yStar ← if isRandom then $ᵗ Y else pure (vrf.eval sk xGuess).1
        runWithout xGuess (fun x => pure (vrf.eval sk x.1))
          (adaptiveToSelective xGuess A pk yStar)) := by
  have hrun2 : ∀ (yStar : Y) (st : A.State) (qs₁ : List X),
      (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁)).bind
          (fun res => PMF.pure (res.1 && decide (xGuess ∉ res.2))) =
        if xGuess ∈ qs₁ then PMF.pure false
        else ProbComp.eval (runWithout xGuess (fun x => pure (vrf.eval sk x.1))
          (A.phase2 yStar st)) := by
    intro yStar st qs₁
    have h := congrArg (fun μ : PMF (Option Bool) => μ.map (·.getD false))
      (eval_runLogged_guard_eq_runGuard xGuess (vrf.eval sk) (A.phase2 yStar st) qs₁)
    rw [PMF.map_bind] at h
    have hlhs :
        (fun res : Bool × List X =>
          (if xGuess ∈ res.2 then PMF.pure (none : Option Bool) else PMF.pure (some res.1)).map
            (·.getD false)) =
        (fun res : Bool × List X => PMF.pure (res.1 && decide (xGuess ∉ res.2))) := by
      funext ⟨b, qs₂⟩
      by_cases hmem : xGuess ∈ qs₂ <;> simp [hmem]
    rw [hlhs] at h
    rw [h]
    split_ifs with hmem
    · simp
    · simp only [runWithout, ProbComp.eval_map]
  have hfixedY : ∀ (yStar : Y),
      (ProbComp.eval (runLogged (vrf.eval sk) (A.phase1 pk) [])).bind
        (fun r₁ =>
          (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 yStar r₁.1.2) r₁.2)).bind
            (fun r₂ =>
              PMF.pure (r₂.1 && decide (r₁.1.1 = xGuess) && decide (r₁.1.1 ∉ r₂.2)))) =
      ProbComp.eval (runWithout xGuess (fun x => pure (vrf.eval sk x.1))
        (adaptiveToSelective xGuess A pk yStar)) := by
    intro yStar
    have hstep1 :
        (fun r₁ : (X × A.State) × List X =>
          (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 yStar r₁.1.2) r₁.2)).bind
            (fun r₂ =>
              PMF.pure (r₂.1 && decide (r₁.1.1 = xGuess) && decide (r₁.1.1 ∉ r₂.2)))) =
        (fun r₁ : (X × A.State) × List X =>
          (if xGuess ∈ r₁.2 then PMF.pure (none : Option (X × A.State))
            else PMF.pure (some r₁.1)).bind fun
            | none => PMF.pure false
            | some p =>
              if p.1 = xGuess then
                ProbComp.eval (runWithout xGuess (fun x => pure (vrf.eval sk x.1))
                  (A.phase2 yStar p.2))
              else PMF.pure false) := by
      funext ⟨⟨xStar, st⟩, qs₁⟩
      by_cases hx : xStar = xGuess
      · subst hx
        have hinner :
            (fun r₂ : Bool × List X =>
              PMF.pure (r₂.1 && decide (xStar = xStar) && decide (xStar ∉ r₂.2))) =
            (fun r₂ : Bool × List X => PMF.pure (r₂.1 && decide (xStar ∉ r₂.2))) := by
          funext ⟨b, qs₂⟩; simp
        rw [hinner, hrun2]
        split_ifs with hmem <;> simp
      · have hinner :
            (fun r₂ : Bool × List X =>
              PMF.pure (r₂.1 && decide (xStar = xGuess) && decide (xStar ∉ r₂.2))) =
            (fun _ => PMF.pure false) := by
          funext ⟨b, qs₂⟩; simp [hx]
        rw [hinner, PMF.bind_const]
        split_ifs <;> simp [hx]
    rw [hstep1, ← PMF.bind_bind, eval_runLogged_guard_eq_runGuard]
    simp only [List.not_mem_nil, ↓reduceIte, runWithout, adaptiveToSelective, runGuard_bind,
      ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
    congr 1
    funext opt
    cases opt with
    | none => simp
    | some p =>
      dsimp only
      split_ifs with hp
      · rfl
      · simp [runGuard_pure]
  cases isRandom with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    have hrep :
        (fun r₁ : (X × A.State) × List X =>
          (ProbComp.eval (runLogged (vrf.eval sk)
              (A.phase2 (vrf.eval sk r₁.1.1).1 r₁.1.2) r₁.2)).bind
            (fun r₂ =>
              PMF.pure (r₂.1 && decide (r₁.1.1 = xGuess) && decide (r₁.1.1 ∉ r₂.2)))) =
        (fun r₁ : (X × A.State) × List X =>
          (ProbComp.eval (runLogged (vrf.eval sk)
              (A.phase2 (vrf.eval sk xGuess).1 r₁.1.2) r₁.2)).bind
            (fun r₂ =>
              PMF.pure (r₂.1 && decide (r₁.1.1 = xGuess) && decide (r₁.1.1 ∉ r₂.2)))) := by
      funext ⟨⟨xStar, st⟩, qs₁⟩
      by_cases hx : xStar = xGuess
      · subst hx; rfl
      · have h0 : ∀ y : Y,
            (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 y st) qs₁)).bind
              (fun r₂ => PMF.pure (r₂.1 && decide (xStar = xGuess) && decide (xStar ∉ r₂.2))) =
            PMF.pure false := by
          intro y
          have hfn :
              (fun r₂ : Bool × List X =>
                PMF.pure (r₂.1 && decide (xStar = xGuess) && decide (xStar ∉ r₂.2))) =
              (fun _ => PMF.pure false) := by
            funext ⟨b, qs₂⟩; simp [hx]
          rw [hfn, PMF.bind_const]
        rw [h0, h0]
    rw [hrep]
    exact hfixedY (vrf.eval sk xGuess).1
  | true =>
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    congr 1
    funext yStar
    exact hfixedY yStar

/-- Exact probability identity for the guessing reduction: choosing `x* ←$ X` uniformly scales the
adaptive game acceptance probability by `1 / |X|`. -/
theorem adaptiveGame_eq_card_mul_avg_selectiveGame [DecidableEq X] [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (vrf : VRF PK SK X Y Proof) (isRandom : Bool)
    (A : AdaptiveAdversary PK X Y Proof) :
    ((PMF.uniformOfFintype X).bind fun xStar =>
        vrf.SelectiveGame isRandom xStar (adaptiveToSelective xStar A)) true =
      (Fintype.card X : ℝ≥0∞)⁻¹ * (vrf.AdaptiveGame isRandom A) true := by
  have hsum_fixedY : ∀ (pk : PK) (sk : SK) (fY : X → PMF Y),
      ((PMF.uniformOfFintype X).bind fun xGuess =>
        (ProbComp.eval (runLogged (vrf.eval sk) (A.phase1 pk) [])).bind fun r₁ =>
          (fY r₁.1.1).bind fun yStar =>
            (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 yStar r₁.1.2) r₁.2)).bind fun r₂ =>
              PMF.pure (r₂.1 && decide (r₁.1.1 = xGuess) && decide (r₁.1.1 ∉ r₂.2))) true =
      (Fintype.card X : ℝ≥0∞)⁻¹ *
        ((ProbComp.eval (runLogged (vrf.eval sk) (A.phase1 pk) [])).bind fun r₁ =>
          (fY r₁.1.1).bind fun yStar =>
            (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 yStar r₁.1.2) r₁.2)).bind fun r₂ =>
              PMF.pure (r₂.1 && decide (r₁.1.1 ∉ r₂.2))) true := by
    intro pk sk fY
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    congr 1; funext ⟨⟨xStar, st⟩, qs₁⟩
    rw [← mul_assoc, mul_comm ((Fintype.card X : ℝ≥0∞)⁻¹), mul_assoc]
    congr 1
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    congr 1; funext yStar
    rw [← mul_assoc, mul_comm ((Fintype.card X : ℝ≥0∞)⁻¹), mul_assoc]
    congr 1
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    congr 1; funext ⟨b, qs₂⟩
    rw [← mul_assoc, mul_comm ((Fintype.card X : ℝ≥0∞)⁻¹), mul_assoc]
    congr 1
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ENNReal.tsum_mul_left]
    rw [tsum_eq_single xStar]
    · simp
    · intro xGuess hx
      simp [Ne.symm hx]
  have hsum : ∀ (pk : PK) (sk : SK),
      ((PMF.uniformOfFintype X).bind fun xGuess =>
        ProbComp.eval (do
          let yStar ← if isRandom then $ᵗ Y else pure (vrf.eval sk xGuess).1
          runWithout xGuess (fun x => pure (vrf.eval sk x.1))
            (adaptiveToSelective xGuess A pk yStar))) true =
      (Fintype.card X : ℝ≥0∞)⁻¹ *
        (ProbComp.eval (do
          let ((xStar, st), qs₁) ← runLogged (vrf.eval sk) (A.phase1 pk) []
          let yStar ← if isRandom then $ᵗ Y else pure (vrf.eval sk xStar).1
          let (b, qs₂) ← runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁
          pure (b && decide (xStar ∉ qs₂)))) true := by
    intro pk sk
    have hcongr :
        ((PMF.uniformOfFintype X).bind fun xGuess =>
          ProbComp.eval (do
            let yStar ← if isRandom then $ᵗ Y else pure (vrf.eval sk xGuess).1
            runWithout xGuess (fun x => pure (vrf.eval sk x.1))
              (adaptiveToSelective xGuess A pk yStar))) =
        (PMF.uniformOfFintype X).bind fun xGuess =>
          ProbComp.eval (do
            let ((xStar, st), qs₁) ← runLogged (vrf.eval sk) (A.phase1 pk) []
            let yStar ← if isRandom then $ᵗ Y else pure (vrf.eval sk xStar).1
            let (b, qs₂) ← runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁
            pure (b && decide (xStar = xGuess) && decide (xStar ∉ qs₂))) := by
      congr 1; funext xGuess
      exact (eval_adaptive_at_eq_selective vrf isRandom pk sk xGuess A).symm
    rw [hcongr]
    cases isRandom with
    | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] using
        hsum_fixedY pk sk (fun xStar => PMF.pure (vrf.eval sk xStar).1)
    | true =>
      simpa only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] using
        hsum_fixedY pk sk (fun _ => PMF.uniformOfFintype Y)
  unfold SelectiveGame selectiveExperiment AdaptiveGame adaptiveExperiment
  simp only [ProbComp.eval_bind]
  rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  congr 1; funext ⟨pk, sk⟩
  rw [← mul_assoc, mul_comm ((Fintype.card X : ℝ≥0∞)⁻¹), mul_assoc]
  congr 1
  simpa only [ProbComp.eval_bind] using hsum pk sk

/-- **Generic adaptive-to-selective VRF guessing reduction**: over any finite nonempty domain `X`,
the adaptive distinguishing advantage equals `|X|` times the distinguishing advantage of the
uniform-target selective game. -/
theorem adaptiveAdvantage_eq_card_mul_avg_selective [DecidableEq X] [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (vrf : VRF PK SK X Y Proof)
    (A : AdaptiveAdversary PK X Y Proof) :
    vrf.adaptiveAdvantage A =
      (Fintype.card X : ℝ≥0) *
        Game.advantage
          ((PMF.uniformOfFintype X).bind fun xStar =>
            vrf.SelectiveGame false xStar (adaptiveToSelective xStar A))
          ((PMF.uniformOfFintype X).bind fun xStar =>
            vrf.SelectiveGame true xStar (adaptiveToSelective xStar A)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := ne_of_gt hcard_pos
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_natCast, adaptiveAdvantage, Game.coe_advantage, Game.coe_advantage,
    Game.coe_succProbability, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability,
    adaptiveGame_eq_card_mul_avg_selectiveGame vrf false A,
    adaptiveGame_eq_card_mul_avg_selectiveGame vrf true A,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos), ← mul_assoc,
    mul_inv_cancel₀ hcard_ne, one_mul]

end VRF

/-! ## Layer 2: Dodis–Yampolskiy '05 VRF Construction -/

section DYConstruction

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Fixed-generator Dodis–Yampolskiy VRF evaluation `(y, π) = ((s + x)⁻¹ • gT, (s + x)⁻¹ • g₀)`
(totalized to `(0, 0)` at `s + x = 0`; guarded by `s + x ≠ 0` in `dyVRF_complete`). -/
@[expose] def dyEval (s x : ZMod (P.G₀.order d)) : P.GT.Carrier d × P.G₀.Carrier d :=
  ((s + x)⁻¹ • P.GT.generator d, (s + x)⁻¹ • P.G₀.generator d)

/-- Fixed-generator Dodis–Yampolskiy VRF verification checking
`e(π, pk + x • g₁) = gT` and `e(π, g₁) = y`. -/
@[expose] def dyVerify (pk : P.G₁.Carrier d) (x : ZMod (P.G₀.order d))
    (y : P.GT.Carrier d) (π : P.G₀.Carrier d) : Bool :=
  decide (P.pair d π (pk + x • P.G₁.generator d) = P.GT.generator d ∧
    P.pair d π (P.G₁.generator d) = y)

/-- **Completeness of fixed-generator Dodis–Yampolskiy VRF**: for every `s, x : ZMod q` with
`s + x ≠ 0`, the honest output and proof from `dyEval P d s x` pass `dyVerify`. -/
theorem dyVRF_complete (s x : ZMod (P.G₀.order d)) (h : s + x ≠ 0) :
    dyVerify P d (s • P.G₁.generator d) x (dyEval P d s x).1 (dyEval P d s x).2 = true := by
  rw [dyVerify, decide_eq_true_eq]
  simp only [dyEval]
  constructor
  · rw [← add_smul, P.pair_smul_generator_smul_generator, inv_mul_cancel₀ h, one_smul]
  · rw [LinearMap.map_smul₂, P.pair_generator]

/-- **Unconditional uniqueness of fixed-generator Dodis–Yampolskiy VRF** (even for arbitrary,
maliciously chosen `pk : P.G₁.Carrier d` and any `x : ZMod q`): both the output `y` and the
proof `π` are uniquely determined. -/
theorem dyVRF_unique (pk : P.G₁.Carrier d) (x : ZMod (P.G₀.order d))
    (y₁ y₂ : P.GT.Carrier d) (π₁ π₂ : P.G₀.Carrier d)
    (h₁ : dyVerify P d pk x y₁ π₁ = true) (h₂ : dyVerify P d pk x y₂ π₂ = true) :
    y₁ = y₂ ∧ π₁ = π₂ := by
  simp only [dyVerify, decide_eq_true_eq] at h₁ h₂
  obtain ⟨c₀, hc₀⟩ := P.G₁.toFamily.smul_generator_surjective d (pk + x • P.G₁.generator d)
  let c : ZMod (P.G₀.order d) := c₀
  have hc : c • P.G₁.generator d = pk + x • P.G₁.generator d := hc₀
  have heq₁ : c • P.pair d π₁ (P.G₁.generator d) = P.GT.generator d := by
    rw [← map_smul, hc, h₁.1]
  have heq₂ : c • P.pair d π₂ (P.G₁.generator d) = P.GT.generator d := by
    rw [← map_smul, hc, h₂.1]
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at heq₁
    exact P.GT.generator_ne_zero d heq₁.symm
  have hpair : P.pair d π₁ (P.G₁.generator d) = P.pair d π₂ (P.G₁.generator d) := by
    have hmul := congrArg (fun z => c⁻¹ • z) (heq₁.trans heq₂.symm)
    simpa [smul_smul, inv_mul_cancel₀ hc_ne] using hmul
  exact ⟨h₁.2.symm.trans (hpair.trans h₂.2), P.pair_right_generator_injective d hpair⟩

/-- Public key for the randomized-generator Dodis–Yampolskiy '05 VRF (PKC 2005 §3), bundling the
key-specific base generators `(gen₀, gen₁)` together with `key = s • gen₁`. -/
structure DYPublicKey where
  /-- Key-specific generator in `G₀`. -/
  gen₀ : P.G₀.Carrier d
  /-- Key-specific generator in `G₁`. -/
  gen₁ : P.G₁.Carrier d
  /-- Public key element `s • gen₁ ∈ G₁`. -/
  key : P.G₁.Carrier d

/-- Secret key for the randomized-generator Dodis–Yampolskiy '05 VRF. -/
structure DYSecretKey where
  /-- Key-specific generator in `G₀`. -/
  gen₀ : P.G₀.Carrier d
  /-- Key-specific generator in `G₁`. -/
  gen₁ : P.G₁.Carrier d
  /-- Secret exponent `s ∈ ZMod q`. -/
  secret : ZMod (P.G₀.order d)

/-- The Dodis–Yampolskiy '05 VRF (PKC 2005 §3) packaged as a canonical `VRF` over `ZMod q`.
`keyGen` draws a uniform nonzero synchronized generator shift `r ←$ (ZMod q)ˣ` and uniform secret
`s ←$ ZMod q`, outputting `pk = (r • g₀, r • g₁, s • (r • g₁))`. -/
@[expose] noncomputable def dyVRF :
    VRF (DYPublicKey P d) (DYSecretKey P d) (ZMod (P.G₀.order d))
      (P.GT.Carrier d) (P.G₀.Carrier d) where
  keyGen := do
    let r ← $ᵗ (ZMod (P.G₀.order d))ˣ
    let s ← $ᵗ ZMod (P.G₀.order d)
    let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
    let g₁' := (r : ZMod (P.G₀.order d)) • P.G₁.generator d
    pure (⟨g₀', g₁', s • g₁'⟩, ⟨g₀', g₁', s⟩)
  eval sk x :=
    ((sk.secret + x)⁻¹ • P.pair d sk.gen₀ sk.gen₁, (sk.secret + x)⁻¹ • sk.gen₀)
  verify pk x y π :=
    decide (P.pair d π (pk.key + x • pk.gen₁) = P.pair d pk.gen₀ pk.gen₁ ∧
      P.pair d π pk.gen₁ = y)

/-- The Dodis–Yampolskiy '05 VRF restricted to a finite domain `D : Finset (ZMod q)`. -/
@[expose] noncomputable def dyVRFOn (D : Finset (ZMod (P.G₀.order d))) :
    VRF (DYPublicKey P d) (DYSecretKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d) where
  keyGen := (dyVRF P d).keyGen
  eval sk x := (dyVRF P d).eval sk x.1
  verify pk x y π := (dyVRF P d).verify pk x.1 y π

/-- Completeness of `dyVRF` on all key pairs from `keyGen` and all inputs `x` with `s + x ≠ 0`. -/
theorem dyVRF_completeOn :
    (dyVRF P d).CompleteOn (fun sk x => sk.secret + x ≠ 0) := by
  intro pk sk hsupp x hx
  simp only [dyVRF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
  obtain ⟨r, _, s, _, rfl, rfl⟩ := hsupp
  simp only [dyVRF, decide_eq_true_eq]
  constructor
  · rw [← add_smul, P.pair_smul_smul, inv_mul_cancel₀ hx, one_smul]
  · rw [LinearMap.map_smul₂]

/-- Completeness of `dyVRFOn P d D` on all inputs `x : D` with `sk.secret + x.1 ≠ 0`. -/
theorem dyVRFOn_completeOn (D : Finset (ZMod (P.G₀.order d))) :
    (dyVRFOn P d D).CompleteOn (fun sk x => sk.secret + x.1 ≠ 0) :=
  fun pk sk hsupp x hx => dyVRF_completeOn P d pk sk hsupp x.1 hx

/-- **Unconditional strong uniqueness** of `dyVRF`: for every public key with non-identity base
generators `pk.gen₀ ≠ 0 ∧ pk.gen₁ ≠ 0` (regardless of how `pk.key` was chosen) and every input `x`,
both output `y` and proof `π` are uniquely determined. -/
theorem dyVRF_stronglyUniqueOn :
    (dyVRF P d).StronglyUniqueOn (fun pk => pk.gen₀ ≠ 0 ∧ pk.gen₁ ≠ 0) := by
  intro pk ⟨hg₀, hg₁⟩ x y₁ y₂ π₁ π₂ h₁ h₂
  simp only [dyVRF, decide_eq_true_eq] at h₁ h₂
  obtain ⟨a₀, ha₀⟩ := P.G₀.smul_generator_surjective d pk.gen₀
  obtain ⟨b₀, hb₀⟩ := P.G₁.toFamily.smul_generator_surjective d pk.gen₁
  let a : ZMod (P.G₀.order d) := a₀
  let b : ZMod (P.G₀.order d) := b₀
  have ha : a • P.G₀.generator d = pk.gen₀ := ha₀
  have hb : b • P.G₁.generator d = pk.gen₁ := hb₀
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, zero_smul] at ha; exact hg₀ ha.symm
  have hb_ne : b ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hb; exact hg₁ hb.symm
  have hpair_ne : P.pair d pk.gen₀ pk.gen₁ ≠ 0 := by
    rw [← ha, ← hb, P.pair_smul_generator_smul_generator]
    intro h0
    have hmul : a * b = 0 := by
      have hinj := P.GT.toFamily.smul_generator_injective d
      apply hinj
      simpa using h0
    exact mul_ne_zero ha_ne hb_ne hmul
  obtain ⟨c₀, hc₀⟩ := P.G₁.toFamily.smul_generator_surjective d (pk.key + x • pk.gen₁)
  let c : ZMod (P.G₀.order d) := c₀
  have hc : c • P.G₁.generator d = pk.key + x • pk.gen₁ := hc₀
  have heq₁ : c • P.pair d π₁ (P.G₁.generator d) = P.pair d pk.gen₀ pk.gen₁ := by
    rw [← map_smul, hc, h₁.1]
  have heq₂ : c • P.pair d π₂ (P.G₁.generator d) = P.pair d pk.gen₀ pk.gen₁ := by
    rw [← map_smul, hc, h₂.1]
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, zero_smul] at heq₁; exact hpair_ne heq₁.symm
  have hpair : P.pair d π₁ (P.G₁.generator d) = P.pair d π₂ (P.G₁.generator d) := by
    have hmul := congrArg (fun z => c⁻¹ • z) (heq₁.trans heq₂.symm)
    simpa [smul_smul, inv_mul_cancel₀ hc_ne] using hmul
  have hπ : π₁ = π₂ := P.pair_right_generator_injective d hpair
  exact ⟨h₁.2.symm.trans (by rw [hπ]; exact h₂.2), hπ⟩

/-- Unconditional output uniqueness of `dyVRF` for all non-identity base generators. -/
theorem dyVRF_uniqueOn :
    (dyVRF P d).UniqueOn (fun pk => pk.gen₀ ≠ 0 ∧ pk.gen₁ ≠ 0) :=
  (dyVRF_stronglyUniqueOn P d).uniqueOn

/-- Unconditional strong uniqueness of `dyVRFOn P d D` for all non-identity base generators. -/
theorem dyVRFOn_stronglyUniqueOn (D : Finset (ZMod (P.G₀.order d))) :
    (dyVRFOn P d D).StronglyUniqueOn (fun pk => pk.gen₀ ≠ 0 ∧ pk.gen₁ ≠ 0) :=
  fun pk hpk x => dyVRF_stronglyUniqueOn P d pk hpk x.1

/-- Unconditional output uniqueness of `dyVRFOn P d D` for all non-identity base generators. -/
theorem dyVRFOn_uniqueOn (D : Finset (ZMod (P.G₀.order d))) :
    (dyVRFOn P d D).UniqueOn (fun pk => pk.gen₀ ≠ 0 ∧ pk.gen₁ ≠ 0) :=
  (dyVRFOn_stronglyUniqueOn P d D).uniqueOn

end DYConstruction

/-! ## Layer 2: Asymmetric Decision `Q`-BDHI Assumption -/

section QDBDHI

/-- A fixed-group asymmetric Decision `Q`-BDHI distinguisher: receives a degree-`Q` KZG SRS
`(g₀, α•g₀, ..., α^Q•g₀; g₁, α•g₁, ..., α^{Q+1}•g₁)` and a target challenge `Z ∈ GT`, and outputs
a bit. -/
abbrev QDBDHIDistinguisher (P : PairingGroupFamily) (d : P.G₀.Desc) (Q : ℕ) : Type :=
  KZG.SRS (P.G₀.Carrier d) (P.G₁.Carrier d) Q → P.GT.Carrier d → ProbComp Bool

/-- The real world of the fixed-group asymmetric Decision `Q`-BDHI experiment (Boneh–Boyen 2004;
Dodis–Yampolskiy 2005): draws uniform `α ←$ ZMod q` and gives
`(honestSRS g₀ g₁ Q α, α⁻¹ • gT)` to `distinguisher` (at the single probability-`1/q` point
`α = 0`, `0⁻¹ = 0` by totalization). -/
@[expose] noncomputable def qDBDHIRealExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (Q : ℕ) (distinguisher : QDBDHIDistinguisher P d Q) : Experiment := do
  let α ← $ᵗ ZMod (P.G₀.order d)
  let srs := KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α
  distinguisher srs (α⁻¹ • P.GT.generator d)

/-- The random world of the fixed-group asymmetric Decision `Q`-BDHI experiment: draws independent
uniform `α, δ ←$ ZMod q` and gives `(honestSRS g₀ g₁ Q α, δ • gT)` to `distinguisher`. -/
@[expose] noncomputable def qDBDHIRandomExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (Q : ℕ) (distinguisher : QDBDHIDistinguisher P d Q) : Experiment := do
  let α ← $ᵗ ZMod (P.G₀.order d)
  let δ ← $ᵗ ZMod (P.G₀.order d)
  let srs := KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α
  distinguisher srs (δ • P.GT.generator d)

/-- The fixed-group asymmetric Decision `Q`-BDHI distinguishing advantage. -/
@[expose] noncomputable def qDBDHIAdvantage (P : PairingGroupFamily) (d : P.G₀.Desc)
    (Q : ℕ) (distinguisher : QDBDHIDistinguisher P d Q) : ℝ≥0 :=
  Experiment.advantage
    (qDBDHIRealExperiment P d Q distinguisher)
    (qDBDHIRandomExperiment P d Q distinguisher)

/-- Input bundle of a family-level asymmetric Decision `Q`-BDHI distinguisher. -/
structure QDBDHIInput (P : PairingGroupFamily) (Q : P.G₀.Desc → ℕ) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public pairing-group parameters `d`. -/
  groupParameters : P.G₀.Desc
  /-- Degree-`Q d` asymmetric SRS `(α^j • g₀)_{j ≤ Q d}` and `(α^j • g₁)_{j ≤ Q d + 1}`. -/
  srs : KZG.SRS (P.G₀.Carrier groupParameters) (P.G₁.Carrier groupParameters)
    (Q groupParameters)
  /-- Target challenge element in `GT`. -/
  candidateTarget : P.GT.Carrier groupParameters

/-- Bit-string encoding of `QDBDHIInput P Q`. -/
def encQDBDHIInput (P : PairingGroupFamily) (Q : P.G₀.Desc → ℕ) :
    QDBDHIInput P Q ↪ List Bool :=
  let flat : QDBDHIInput P Q →
      ℕ × P.G₀.Desc × List (List Bool) × List (List Bool) × List Bool :=
    fun x =>
      (x.secParam, x.groupParameters,
        List.ofFn (fun j => P.G₀.encode x.groupParameters (x.srs.powersG₁ j)),
        List.ofFn (fun j => P.G₁.encode x.groupParameters (x.srs.powersG₂ j)),
        P.GT.encode x.groupParameters x.candidateTarget)
  have hflat : Function.Injective flat := by
    intro x₁ x₂ h
    rcases x₁ with ⟨n₁, d₁, ⟨p₁, q₁⟩, z₁⟩
    rcases x₂ with ⟨n₂, d₂, ⟨p₂, q₂⟩, z₂⟩
    simp only [flat, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, hp, hq, hz⟩ := h
    have hp' : p₁ = p₂ :=
      funext fun j => P.G₀.encode_injective d₁ (congrFun (List.ofFn_inj.mp hp) j)
    have hq' : q₁ = q₂ :=
      funext fun j => P.G₁.encode_injective d₁ (congrFun (List.ofFn_inj.mp hq) j)
    have hz' : z₁ = z₂ := P.GT.encode_injective d₁ hz
    subst hp' hq' hz'
    rfl
  (⟨flat, hflat⟩ : QDBDHIInput P Q ↪ _).trans
    (encPair encUnary (encPair P.G₀.encDesc
      (encPair (encList encBits) (encPair (encList encBits) encBits))))

/-- A family-level asymmetric Decision `Q`-BDHI distinguisher over `P`. -/
abbrev QDBDHIFamilyDistinguisher (P : PairingGroupFamily) (Q : P.G₀.Desc → ℕ) : Type :=
  ℕ → (d : P.G₀.Desc) → QDBDHIDistinguisher P d (Q d)

/-- Uniform strict-PPT predicate for a family-level asymmetric Decision `Q`-BDHI distinguisher. -/
@[expose] def QDBDHIFamilyDistinguisher.IsPPT {P : PairingGroupFamily} {Q : P.G₀.Desc → ℕ}
    (distinguisher : QDBDHIFamilyDistinguisher P Q) : Prop :=
  IsPPTOn (encQDBDHIInput P Q) encBool fun x =>
    distinguisher x.secParam x.groupParameters x.srs x.candidateTarget

/-- Asymptotic real Decision `Q`-BDHI game drawing `d ← setup n`. -/
@[expose] noncomputable def qDBDHIRealGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (Q : P.G₀.Desc → ℕ)
    (distinguisher : QDBDHIFamilyDistinguisher P Q) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => qDBDHIRealExperiment P d (Q d) (distinguisher n d)

/-- Asymptotic random Decision `Q`-BDHI game drawing `d ← setup n`. -/
@[expose] noncomputable def qDBDHIRandomGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (Q : P.G₀.Desc → ℕ)
    (distinguisher : QDBDHIFamilyDistinguisher P Q) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => qDBDHIRandomExperiment P d (Q d) (distinguisher n d)

/-- The asymptotic asymmetric Decision `Q`-BDHI hardness assumption (Boneh–Boyen 2004;
Dodis–Yampolskiy 2005): every uniform strict-PPT distinguisher has negligible advantage between
`qDBDHIRealGame` and `qDBDHIRandomGame`. This is an explicit hardness hypothesis, not an axiom. -/
@[expose] def DecisionQDBDHI (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (Q : P.G₀.Desc → ℕ) : Prop :=
  Game.Indistinguishable (qDBDHIRealGame P setup Q) (qDBDHIRandomGame P setup Q)
    QDBDHIFamilyDistinguisher.IsPPT

end QDBDHI

/-! ## Layer 2: Degree-`Q` Polynomial-Division Algebra -/

section DYPolynomialAlgebra

variable {F : Type*} [Field F]

private theorem monic_X_add_C (c : F) : (Polynomial.X + Polynomial.C c).Monic := by
  simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-c)

private theorem natDegree_X_add_C (c : F) : (Polynomial.X + Polynomial.C c).natDegree = 1 := by
  simp

variable [DecidableEq F]

/-- The shifted vanishing polynomial `f(X) = ∏_{x ∈ D \ {x*}} (X + (x - x*))` used in the
Dodis–Yampolskiy '05 selective `Q`-DBDHI reduction. -/
noncomputable def dyPoly (D : Finset F) (xStar : F) : Polynomial F :=
  ∏ x ∈ D.erase xStar, (Polynomial.X + Polynomial.C (x - xStar))

/-- The query quotient polynomial `f(X) / (X + (x - x*))` over `(D \ {x*}) \ {x}`,
used to answer VRF evaluation queries `x ∈ D \ {x*}`. -/
noncomputable def dyQueryPoly (D : Finset F) (xStar x : F) : Polynomial F :=
  ∏ y ∈ (D.erase xStar).erase x, (Polynomial.X + Polynomial.C (y - xStar))

/-- The challenge quotient polynomial `p(X) = (f(X) - f(0)) / X` (`KZG.quotPoly (dyPoly D x*) 0`),
so `f(X) = X * p(X) + f(0)` and `natDegree p < Q`. -/
noncomputable def dyChallengeQuot (D : Finset F) (xStar : F) : Polynomial F :=
  KZG.quotPoly (dyPoly D xStar) 0

/-- `dyPoly D xStar` is always monic. -/
theorem monic_dyPoly (D : Finset F) (xStar : F) : (dyPoly D xStar).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun x _ => monic_X_add_C (x - xStar)

/-- Exact degree `(dyPoly D xStar).natDegree = (D.erase xStar).card`. -/
theorem natDegree_dyPoly (D : Finset F) (xStar : F) :
    (dyPoly D xStar).natDegree = (D.erase xStar).card := by
  unfold dyPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => monic_X_add_C (x - xStar))]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]

/-- Degree bound `(dyPoly D xStar).natDegree ≤ Q` whenever `xStar ∈ D` and `D.card ≤ Q + 1`. -/
theorem natDegree_dyPoly_le {D : Finset F} {xStar : F} {Q : ℕ}
    (hxStar : xStar ∈ D) (hD : D.card ≤ Q + 1) :
    (dyPoly D xStar).natDegree ≤ Q := by
  rw [natDegree_dyPoly, Finset.card_erase_of_mem hxStar]
  omega

/-- Degree bound for the public-key polynomial `(X - C xStar) * dyPoly D xStar`. -/
theorem natDegree_pkPoly_le {D : Finset F} {xStar : F} {Q : ℕ}
    (hxStar : xStar ∈ D) (hD : D.card ≤ Q + 1) :
    ((Polynomial.X - Polynomial.C xStar) * dyPoly D xStar).natDegree ≤ Q + 1 := by
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_X_sub_C, natDegree_dyPoly, Finset.card_erase_of_mem hxStar]
  have hpos : 1 ≤ D.card := Finset.one_le_card.mpr ⟨xStar, hxStar⟩
  omega

/-- Degree bound for `dyQueryPoly D xStar x`. -/
theorem natDegree_dyQueryPoly_le {D : Finset F} {xStar : F} {Q : ℕ} (x : F)
    (hxStar : xStar ∈ D) (hD : D.card ≤ Q + 1) :
    (dyQueryPoly D xStar x).natDegree ≤ Q := by
  unfold dyQueryPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun y _ => monic_X_add_C (y - xStar))]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
  exact (Finset.card_erase_le).trans (by rw [Finset.card_erase_of_mem hxStar]; omega)

/-- Degree bound for `dyChallengeQuot D xStar`. -/
theorem natDegree_dyChallengeQuot_le {D : Finset F} {xStar : F} {Q : ℕ}
    (hxStar : xStar ∈ D) (hD : D.card ≤ Q + 1) :
    (dyChallengeQuot D xStar).natDegree ≤ Q :=
  KZG.natDegree_quotPoly_le 0 (natDegree_dyPoly_le hxStar hD)

/-- Evaluation formula for `dyPoly D xStar`. -/
theorem eval_dyPoly (D : Finset F) (xStar α : F) :
    (dyPoly D xStar).eval α = ∏ x ∈ D.erase xStar, (α + (x - xStar)) := by
  simp [dyPoly, Polynomial.eval_prod]

/-- The constant term `f(0)` of `dyPoly D xStar` is always nonzero. -/
theorem eval_dyPoly_zero_ne_zero (D : Finset F) (xStar : F) :
    (dyPoly D xStar).eval 0 ≠ 0 := by
  rw [eval_dyPoly]
  refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
  rw [zero_add]
  exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hx)

/-- `dyPoly D xStar` is nonzero at every `α` outside the bad shift set `D.image (xStar - ·)`. -/
theorem eval_dyPoly_ne_zero_of_not_mem {D : Finset F} {xStar α : F}
    (hα : α ∉ D.image (fun x => xStar - x)) :
    (dyPoly D xStar).eval α ≠ 0 := by
  rw [eval_dyPoly]
  refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
  intro h0
  apply hα
  refine Finset.mem_image.mpr ⟨x, Finset.mem_of_mem_erase hx, ?_⟩
  linear_combination -h0

/-- Exact factorization `(X + C (x - x*)) * dyQueryPoly D x* x = dyPoly D x*` for every
`x ∈ D.erase x*`. -/
theorem mul_dyQueryPoly {D : Finset F} {xStar x : F} (hx : x ∈ D.erase xStar) :
    (Polynomial.X + Polynomial.C (x - xStar)) * dyQueryPoly D xStar x = dyPoly D xStar :=
  Finset.mul_prod_erase (D.erase xStar) (fun y => Polynomial.X + Polynomial.C (y - xStar)) hx

/-- Pointwise evaluation identity for `dyQueryPoly`: when `α + (x - x*) ≠ 0`,
`dyQueryPoly(α) = (α - x* + x)⁻¹ * f(α)`. -/
theorem eval_dyQueryPoly {D : Finset F} {xStar x α : F}
    (hx : x ∈ D.erase xStar) (hne : α - xStar + x ≠ 0) :
    (dyQueryPoly D xStar x).eval α = (α - xStar + x)⁻¹ * (dyPoly D xStar).eval α := by
  have hev := congrArg (Polynomial.eval α) (mul_dyQueryPoly hx)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hev
  have hlin : α + (x - xStar) = α - xStar + x := by ring
  rw [hlin] at hev
  apply mul_left_cancel₀ hne
  rw [hev, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- **Exact degree-`Q` algebraic challenge identity** (Dodis–Yampolskiy '05 Theorem 2):
for every `α ≠ 0`, `p(α) * f(α) + f(0) * p(α) + f(0)^2 * α⁻¹ = f(α)^2 * α⁻¹`. -/
theorem dy_challenge_identity (D : Finset F) (xStar : F) {α : F} (hα : α ≠ 0) :
    (dyChallengeQuot D xStar).eval α * (dyPoly D xStar).eval α +
      (dyPoly D xStar).eval 0 * (dyChallengeQuot D xStar).eval α +
      (dyPoly D xStar).eval 0 ^ 2 * α⁻¹ =
      (dyPoly D xStar).eval α ^ 2 * α⁻¹ := by
  have hq : (dyChallengeQuot D xStar).eval α * α =
      (dyPoly D xStar).eval α - (dyPoly D xStar).eval 0 := by
    simpa [dyChallengeQuot, sub_zero] using KZG.eval_quotPoly_mul (dyPoly D xStar) 0 α
  apply mul_right_cancel₀ hα
  calc
    ((dyChallengeQuot D xStar).eval α * (dyPoly D xStar).eval α +
        (dyPoly D xStar).eval 0 * (dyChallengeQuot D xStar).eval α +
        (dyPoly D xStar).eval 0 ^ 2 * α⁻¹) * α
      = ((dyChallengeQuot D xStar).eval α * α) * (dyPoly D xStar).eval α +
          (dyPoly D xStar).eval 0 * ((dyChallengeQuot D xStar).eval α * α) +
          (dyPoly D xStar).eval 0 ^ 2 * (α⁻¹ * α) := by ring
    _ = ((dyPoly D xStar).eval α - (dyPoly D xStar).eval 0) * (dyPoly D xStar).eval α +
          (dyPoly D xStar).eval 0 * ((dyPoly D xStar).eval α - (dyPoly D xStar).eval 0) +
          (dyPoly D xStar).eval 0 ^ 2 * 1 := by rw [hq, inv_mul_cancel₀ hα]
    _ = (dyPoly D xStar).eval α ^ 2 * 1 := by ring
    _ = (dyPoly D xStar).eval α ^ 2 * (α⁻¹ * α) := by rw [inv_mul_cancel₀ hα]
    _ = (dyPoly D xStar).eval α ^ 2 * α⁻¹ * α := by ring

end DYPolynomialAlgebra

/-! ## Concrete `ZMod 11` Algebraic Witness -/

/-- Non-vacuity witness for the exact degree-`Q` challenge identity over `ZMod 11` with
`D = {0, 1, 2, 3}`, `Q = 3`, `x* = 2`, and `α = 5`. -/
example :
    letI : Fact (Nat.Prime 11) := ⟨by decide⟩
    let D : Finset (ZMod 11) := {0, 1, 2, 3}
    let xStar : ZMod 11 := 2
    let α : ZMod 11 := 5
    (dyPoly D xStar).natDegree ≤ 3 ∧
      (dyPoly D xStar).eval 0 ≠ 0 ∧
      (dyChallengeQuot D xStar).eval α * (dyPoly D xStar).eval α +
          (dyPoly D xStar).eval 0 * (dyChallengeQuot D xStar).eval α +
          (dyPoly D xStar).eval 0 ^ 2 * α⁻¹ =
        (dyPoly D xStar).eval α ^ 2 * α⁻¹ := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ⟨natDegree_dyPoly_le (show (2 : ZMod 11) ∈ ({0, 1, 2, 3} : Finset (ZMod 11)) by decide)
      (by decide),
    eval_dyPoly_zero_ne_zero ({0, 1, 2, 3} : Finset (ZMod 11)) (2 : ZMod 11),
    dy_challenge_identity ({0, 1, 2, 3} : Finset (ZMod 11)) (2 : ZMod 11)
      (show (5 : ZMod 11) ≠ 0 by decide)⟩

end PaperLib.InformationTheory.Cryptography.VerifiableRandomFunction
