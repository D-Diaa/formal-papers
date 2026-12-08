module

public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Crypto.Protocols.MPC.Beaver
public import CslibFrontier.Crypto.Protocols.VOLE.Circuit
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind

/-!
# SPDZ Online Phase Against Active Additive-Error Adversaries

This module formalizes the online phase of the SPDZ protocol ([DPSZ12]) for an arbitrary
arithmetic circuit over a prime field `ZMod p` among `m` parties in the Beaver-triple hybrid
([Beaver91]), against an active adversary that adds arbitrary errors to every broadcast opening
and shifts its `MACCheck` residuals, and proves that the batch `MACCheck` of [DKLPSS13] catches
every opening error except with probability `2 / p`, independently of the circuit size. The
companion module `SPDZOnlineSimulation` proves simulation with abort against a dishonest majority.

## Model

* **Online evaluation (`evalGates`, `evalCircuitOnline`).** Gates are evaluated in program order
  on SPDZ authenticated sharings `AuthShare p m`: additions locally (`AuthShare.add`), public
  constants by `AuthShare.addConst`, and multiplications by `AuthShare.mulOnline` with a Beaver
  triple, after broadcasting `d = (⟨x⟩ - ⟨a⟩).secret + Δd` and `e = (⟨y⟩ - ⟨b⟩).secret + Δe`,
  where `(Δd, Δe)` is the adversary's additive error at that gate. Each `GateRecord` logs the
  opened sharings and the broadcast values; outputs are opened with additive errors.
* **Adversary (`SPDZActiveAdversary`).** Additive errors on every multiplication opening
  (`mulErr`) and output opening (`outErr`), and a weight-adaptive shift `deltaShift` of the
  corrupt parties' `MACCheck` residuals. As in [DKLPSS13], App. D.3, tampering with corrupt MAC
  shares is absorbed into this shift.
* **Offline data (`SPDZOfflineData`, `offlineOf`).** The global key `alpha` with additive key
  shares, authenticated inputs, and one authenticated Beaver triple per gate. The real game samples
  a uniform key, uniform value shares of each triple's `a` and `b`, and completes each
  constrained sharing (key, inputs, `c = a * b`, MACs) at a party `h₀` from uniform raw shares;
  the resulting view does not depend on `h₀` (`eval_spdzOnlineRealView_pivot`).
* **Batch `MACCheck` (`checkInputs`, `macCheckAccepts`).** All opened values are audited at
  once by the `δ`-adapted residual check `checkResidual` of
  `Cslib.Crypto.Protocols.MPC.SPDZ`, with uniform public weights; acceptance is the sum of the
  honest residuals and the adversary's shift being `0`. The commit-then-open transport of the
  residuals (`macCheckProtocol`) is abstracted away.
* **Real game (`spdzOnlineOutcome`, `spdzOnlineRealGame`).** Output the opened outputs on
  acceptance and abort (`none`) otherwise.

## Main results

* `evalCircuitOnline_valid` (with `valid_evalGates`): every sharing of the run keeps the MAC
  invariant `AuthShare.Valid alpha`, whatever the errors.
* `openingErrors_evalCircuitOnline`: the opening-error log depends on the adversary alone.
* `evalCircuitOnline_eq_circuitEval_of_zero_err` (with `secret_evalGates`): with a zero
  opening-error log the opened outputs are exactly `C.eval (arithInterpretation (ZMod p)) x`.
* `macCheckAccepts_eq_true_iff`: `MACCheck` accepts exactly on the cheating equation.
* `evalCircuitOnline_honest_accepts`: without errors the real game outputs `some (C.eval x)`
  with probability `1`.
* `spdzOnline_cheat_prob_le`: against every active adversary, the real game outputs a wrong
  result with probability at most `2 / p`.

## Deviations from the sources

* Prime fields `ZMod p` only ([DPSZ12] works over `𝔽_{p^k}`).
* Triples are indexed by all gates of the circuit; only those at multiplication gates are
  consumed. The opened batch has `2 * C.size + nOut` entries, with the zero sharing opened as
  `0` at gates that open nothing (contributing nothing to `MACCheck`).
* A single batch `MACCheck` audits all openings at the end, the weights are uniform instead of
  coin-flipped and PRG-expanded, and inputs are authenticated by the preprocessing rather than by
  opening input masks.
* The adversary's errors and residual shift are fixed before the key is sampled (the additive
  error model of [DKLPSS13], App. D.3).

## References

* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*, CRYPTO 2012][DPSZ12]
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ Limits*, ESORICS 2013][DKLPSS13]
* [D. Beaver, *Efficient Multiparty Protocols Using Circuit Randomization*, CRYPTO 1991][Beaver91]
-/

public section

namespace PaperLib.InformationTheory.Cryptography.MultipartyComputation.SPDZOnline

open Cslib Cslib.Circuits Cslib.Probability
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal

/-! ### Online evaluation over authenticated shares -/

/-- The all-zero authenticated sharing `⟨0⟩` (zero modifier, value shares and MAC shares). -/
@[expose] def zeroShare (p m : ℕ) : AuthShare p m := ⟨0, 0, 0⟩

@[simp] theorem secret_zeroShare (p m : ℕ) : (zeroShare p m).secret = 0 := by
  simp [zeroShare, AuthShare.secret]

theorem valid_zeroShare {p m : ℕ} (alpha : ZMod p) : (zeroShare p m).Valid alpha := by
  simp [AuthShare.Valid, zeroShare, AuthShare.macSum, AuthShare.secret]

/-- An authenticated Beaver triple `(⟨a⟩, ⟨b⟩, ⟨c⟩)`. -/
abbrev Triple (p m : ℕ) := AuthShare p m × AuthShare p m × AuthShare p m

/-- All three components of a triple are `Valid alpha`. -/
def TripleValid {p m : ℕ} (alpha : ZMod p) (t : Triple p m) : Prop :=
  t.1.Valid alpha ∧ t.2.1.Valid alpha ∧ t.2.2.Valid alpha

/-- Whether an arithmetic operation is a multiplication gate. -/
@[expose] def opIsMul {F : Type} : ArithOp F → Bool
  | .mul => true
  | _ => false

/-- The record of one evaluated gate: its output sharing, the two masked sharings
`⟨x⟩ - ⟨a⟩`, `⟨y⟩ - ⟨b⟩` that a multiplication gate opens, and the two broadcast values
`d`, `e` (each the true opening plus the adversary's additive error). Non-multiplication gates
open nothing; their masked sharings are `zeroShare` and their broadcast values are `0`. -/
structure GateRecord (p m : ℕ) where
  /-- The authenticated sharing on the gate's output wire. -/
  out : AuthShare p m
  /-- The sharing opened as `d` (`⟨x⟩ - ⟨a⟩` at a multiplication gate). -/
  maskedX : AuthShare p m
  /-- The sharing opened as `e` (`⟨y⟩ - ⟨b⟩` at a multiplication gate). -/
  maskedY : AuthShare p m
  /-- The broadcast value `d`. -/
  openX : ZMod p
  /-- The broadcast value `e`. -/
  openY : ZMod p

/-- The additive opening errors `(d - (⟨x⟩ - ⟨a⟩).secret, e - (⟨y⟩ - ⟨b⟩).secret)` of a gate. -/
@[expose] def GateRecord.err {p m : ℕ} (r : GateRecord p m) : ZMod p × ZMod p :=
  (r.openX - r.maskedX.secret, r.openY - r.maskedY.secret)

/-- One online gate step on authenticated shares: local addition, Beaver multiplication with the
broadcast openings tampered by the additive error `err`, or a public constant. -/
@[expose] def stepOp {p m : ℕ} : (op : ArithOp (ZMod p)) →
    (Fin ((arithSignature (ZMod p)).Arity op) → AuthShare p m) →
    Triple p m → ZMod p × ZMod p → GateRecord p m
  | .add, v, _, _ => ⟨v 0 + v 1, zeroShare p m, zeroShare p m, 0, 0⟩
  | .mul, v, t, err =>
      ⟨AuthShare.mulOnline t.1 t.2.1 t.2.2 ((v 0 - t.1).secret + err.1)
          ((v 1 - t.2.1).secret + err.2),
        v 0 - t.1, v 1 - t.2.1, (v 0 - t.1).secret + err.1, (v 1 - t.2.1).secret + err.2⟩
  | .const c, _, _, _ => ⟨AuthShare.addConst c (zeroShare p m), zeroShare p m, zeroShare p m, 0, 0⟩

/-- Online step of a circuit line, reading its argument wires from the input sharings `xs` and the
earlier gate sharings `prior`. -/
@[expose] def lineStep {p m n k : ℕ} (line : Line (arithSignature (ZMod p)) n k)
    (xs : Fin n → AuthShare p m) (prior : Fin k → AuthShare p m) (t : Triple p m)
    (err : ZMod p × ZMod p) : GateRecord p m :=
  stepOp line.op (Wire.elim xs prior ∘ line.wires) t err

/-- Gate-by-gate online evaluation of a straight-line arithmetic program over authenticated
shares, with gate `k` consuming triple `T k` and suffering additive opening errors `E k`. -/
@[expose] def evalGates {p m n : ℕ} : {g : ℕ} → Program (arithSignature (ZMod p)) n g →
    (Fin n → AuthShare p m) → (Fin g → Triple p m) → (Fin g → ZMod p × ZMod p) →
    Fin g → GateRecord p m
  | 0, .empty, _, _, _ => Fin.elim0
  | _ + 1, .gate P line, xs, T, E =>
      let prior := evalGates P xs (T ∘ Fin.castSucc) (E ∘ Fin.castSucc)
      Fin.lastCases (lineStep line xs (fun j => (prior j).out) (T (Fin.last _)) (E (Fin.last _)))
        prior

section EvalGates

variable {p m n g : ℕ}

@[simp] theorem evalGates_gate_last (P : Program (arithSignature (ZMod p)) n g)
    (line : Line (arithSignature (ZMod p)) n g) (xs : Fin n → AuthShare p m)
    (T : Fin (g + 1) → Triple p m) (E : Fin (g + 1) → ZMod p × ZMod p) :
    evalGates (P.gate line) xs T E (Fin.last g) =
      lineStep line xs (fun j => (evalGates P xs (T ∘ Fin.castSucc) (E ∘ Fin.castSucc) j).out)
        (T (Fin.last g)) (E (Fin.last g)) := by
  simp [evalGates]

@[simp] theorem evalGates_gate_castSucc (P : Program (arithSignature (ZMod p)) n g)
    (line : Line (arithSignature (ZMod p)) n g) (xs : Fin n → AuthShare p m)
    (T : Fin (g + 1) → Triple p m) (E : Fin (g + 1) → ZMod p × ZMod p) (k : Fin g) :
    evalGates (P.gate line) xs T E k.castSucc =
      evalGates P xs (T ∘ Fin.castSucc) (E ∘ Fin.castSucc) k := by
  simp [evalGates]

theorem err_stepOp (op : ArithOp (ZMod p))
    (v : Fin ((arithSignature (ZMod p)).Arity op) → AuthShare p m) (t : Triple p m)
    (err : ZMod p × ZMod p) :
    (stepOp op v t err).err = if opIsMul op then err else 0 := by
  cases op <;> simp [stepOp, GateRecord.err, opIsMul]

/-- The opening error of every gate is the adversary's error at multiplication gates and `0`
elsewhere, independently of the shares. -/
theorem err_evalGates (P : Program (arithSignature (ZMod p)) n g) (xs : Fin n → AuthShare p m)
    (T : Fin g → Triple p m) (E : Fin g → ZMod p × ZMod p) (k : Fin g) :
    (evalGates P xs T E k).err = if opIsMul (P.lines k).op then E k else 0 := by
  induction P with
  | empty => exact Fin.elim0 k
  | gate P line ih =>
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [lineStep, err_stepOp]
      · simp [ih]

theorem valid_stepOp [NeZero m] {alpha : ZMod p} (op : ArithOp (ZMod p))
    (v : Fin ((arithSignature (ZMod p)).Arity op) → AuthShare p m) (t : Triple p m)
    (err : ZMod p × ZMod p) (hv : ∀ a, (v a).Valid alpha) (ht : TripleValid alpha t) :
    (stepOp op v t err).out.Valid alpha ∧ (stepOp op v t err).maskedX.Valid alpha ∧
      (stepOp op v t err).maskedY.Valid alpha := by
  obtain ⟨ha, hb, hc⟩ := ht
  cases op with
  | add => exact ⟨(hv 0).add (hv 1), valid_zeroShare _, valid_zeroShare _⟩
  | mul => exact ⟨AuthShare.Valid.mulOnline _ _ ha hb hc, (hv 0).sub ha, (hv 1).sub hb⟩
  | const c =>
      exact ⟨AuthShare.Valid.addConst c (valid_zeroShare _), valid_zeroShare _,
        valid_zeroShare _⟩

/-- MAC invariance: every output and opened sharing produced by `evalGates` is `Valid alpha`,
whatever the additive opening errors `E`. -/
theorem valid_evalGates [NeZero m] {alpha : ZMod p} (P : Program (arithSignature (ZMod p)) n g)
    (xs : Fin n → AuthShare p m) (T : Fin g → Triple p m) (E : Fin g → ZMod p × ZMod p)
    (hxs : ∀ i, (xs i).Valid alpha) (hT : ∀ k, TripleValid alpha (T k)) (k : Fin g) :
    (evalGates P xs T E k).out.Valid alpha ∧ (evalGates P xs T E k).maskedX.Valid alpha ∧
      (evalGates P xs T E k).maskedY.Valid alpha := by
  induction P with
  | empty => exact Fin.elim0 k
  | gate P line ih =>
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [evalGates_gate_last]
        refine valid_stepOp _ _ _ _ (fun a => ?_) (hT _)
        cases h : line.wires a with
        | input i => simpa [h] using hxs i
        | gate j => simpa [h] using (ih (T ∘ Fin.castSucc) (E ∘ Fin.castSucc)
            (fun k => hT k.castSucc) j).1
      · rw [evalGates_gate_castSucc]
        exact ih _ _ (fun k => hT k.castSucc) j

theorem secret_stepOp [NeZero m] (op : ArithOp (ZMod p))
    (v : Fin ((arithSignature (ZMod p)).Arity op) → AuthShare p m) (t : Triple p m)
    (err : ZMod p × ZMod p) (ht : t.2.2.secret = t.1.secret * t.2.1.secret)
    (herr : (stepOp op v t err).err = 0) :
    (stepOp op v t err).out.secret = arithInterpretation (ZMod p) op (fun a => (v a).secret) := by
  rw [err_stepOp] at herr
  cases op with
  | add => simp [stepOp, arithInterpretation]
  | mul =>
      simp only [opIsMul, ite_true] at herr
      simp only [stepOp, herr, Prod.fst_zero, Prod.snd_zero, add_zero, arithInterpretation,
        arithInterpretationWith_mul]
      exact AuthShare.secret_mulOnline_eq_mul (v 0) (v 1) _ _ _ _ _ (AuthShare.secret_sub _ _)
        (AuthShare.secret_sub _ _) ht
  | const c => simp [stepOp, arithInterpretation]

/-- Honest-execution exactness of `evalGates`: with valid Beaver products and zero opening
errors, every gate sharing reconstructs the plain program evaluation on the input secrets. -/
theorem secret_evalGates [NeZero m] (P : Program (arithSignature (ZMod p)) n g)
    (xs : Fin n → AuthShare p m) (T : Fin g → Triple p m) (E : Fin g → ZMod p × ZMod p)
    (hT : ∀ k, (T k).2.2.secret = (T k).1.secret * (T k).2.1.secret)
    (herr : ∀ k, (evalGates P xs T E k).err = 0) (k : Fin g) :
    (evalGates P xs T E k).out.secret =
      P.eval (arithInterpretation (ZMod p)) (fun i => (xs i).secret) k := by
  induction P with
  | empty => exact Fin.elim0 k
  | gate P line ih =>
      have ih' := ih (T ∘ Fin.castSucc) (E ∘ Fin.castSucc) (fun k => hT k.castSucc)
        (fun k => by simpa using herr k.castSucc)
      refine Fin.lastCases ?_ (fun j => ?_) k
      · have hl := herr (Fin.last _)
        rw [evalGates_gate_last] at hl ⊢
        rw [lineStep, secret_stepOp _ _ _ _ (hT _) hl, Program.eval_gate_last, Line.eval]
        congr 1
        funext a
        simp only [Function.comp_apply]
        cases line.wires a with
        | input i => rfl
        | gate j => exact ih' j
      · rw [evalGates_gate_castSucc, Program.eval_gate_castSucc]
        exact ih' j

end EvalGates

/-! ### Circuit-level online run, active adversary, and opened batch -/

/-- An active additive-error adversary against the SPDZ online phase of a circuit with `g` gates
and `nOut` outputs: additive errors on the broadcast openings `(d, e)` of every multiplication gate
(`mulErr`, ignored at other gates), additive errors on the opened outputs (`outErr`), and an
`e`-adaptive shift of the corrupt parties' `MACCheck` residual shares (`deltaShift`). -/
structure SPDZActiveAdversary (p g nOut : ℕ) where
  /-- Additive errors `(Δd, Δe)` on the openings of gate `k` (used at multiplication gates). -/
  mulErr : Fin g → ZMod p × ZMod p
  /-- Additive errors on the opened output values. -/
  outErr : Fin nOut → ZMod p
  /-- Shift of the corrupt residual shares in `MACCheck`, chosen after seeing the weights. -/
  deltaShift : (Fin (2 * g + nOut) → ZMod p) → ZMod p

/-- The adversary introducing no errors. -/
@[expose] def SPDZActiveAdversary.honest (p g nOut : ℕ) : SPDZActiveAdversary p g nOut :=
  ⟨0, 0, 0⟩

/-- The public and authenticated outcome of an online run: the gate records, the output-wire
sharings, and the (possibly tampered) opened output values. -/
structure OnlineRun (p m g nOut : ℕ) where
  /-- The record of every gate. -/
  gates : Fin g → GateRecord p m
  /-- The sharing on every output wire. -/
  outShares : Fin nOut → AuthShare p m
  /-- The opened output values, including the adversary's output errors. -/
  openedOut : Fin nOut → ZMod p

/-- The SPDZ online phase of a circuit `C`: evaluate every gate on authenticated shares in the
Beaver-triple hybrid, with triple `triples k` consumed at gate `k` and the adversary's additive
errors on every broadcast opening, then open the output wires with the output errors. -/
@[expose] def evalCircuitOnline {p m nIn nOut : ℕ}
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (inShares : Fin nIn → AuthShare p m)
    (triples : Fin C.size → Triple p m) (adv : SPDZActiveAdversary p C.size nOut) :
    OnlineRun p m C.size nOut :=
  let gates := evalGates C.program inShares triples adv.mulErr
  let outShares := fun j => Wire.elim inShares (fun k => (gates k).out) (C.outputs j)
  ⟨gates, outShares, fun j => (outShares j).secret + adv.outErr j⟩

/-- Lay out per-gate pairs and per-output values as one batch indexed by `Fin (2 * g + nOut)`. -/
@[expose] def batchOf {α : Type*} {g nOut : ℕ} (gate : Fin 2 → Fin g → α) (out : Fin nOut → α) :
    Fin (2 * g + nOut) → α :=
  Fin.append (fun l => gate (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2) out

theorem comp_batchOf {α β : Type*} {g nOut : ℕ} (φ : α → β) (gate : Fin 2 → Fin g → α)
    (out : Fin nOut → α) (l : Fin (2 * g + nOut)) :
    φ (batchOf gate out l) = batchOf (fun s k => φ (gate s k)) (fun j => φ (out j)) l := by
  refine Fin.addCases (fun l => ?_) (fun j => ?_) l <;> simp [batchOf]

theorem batchOf_sub_batchOf {α : Type*} [Sub α] {g nOut : ℕ} (gate gate' : Fin 2 → Fin g → α)
    (out out' : Fin nOut → α) (l : Fin (2 * g + nOut)) :
    batchOf gate out l - batchOf gate' out' l =
      batchOf (fun s k => gate s k - gate' s k) (fun j => out j - out' j) l := by
  refine Fin.addCases (fun l => ?_) (fun j => ?_) l <;> simp [batchOf]

theorem forall_batchOf {α : Type*} {g nOut : ℕ} {P : α → Prop} {gate : Fin 2 → Fin g → α}
    {out : Fin nOut → α} (hgate : ∀ s k, P (gate s k)) (hout : ∀ j, P (out j))
    (l : Fin (2 * g + nOut)) : P (batchOf gate out l) := by
  refine Fin.addCases (fun l => ?_) (fun j => ?_) l
  · simpa [batchOf] using hgate _ _
  · simpa [batchOf] using hout j

theorem batchOf_eq_zero_iff {α : Type*} [Zero α] {g nOut : ℕ} {gate : Fin 2 → Fin g → α}
    {out : Fin nOut → α} :
    batchOf gate out = 0 ↔ (∀ s k, gate s k = 0) ∧ ∀ j, out j = 0 := by
  constructor
  · intro h
    refine ⟨fun s k => ?_, fun j => ?_⟩
    · have h' := congrFun h (Fin.castAdd nOut (finProdFinEquiv (s, k)))
      simpa only [batchOf, Fin.append_left, Equiv.symm_apply_apply, Pi.zero_apply] using h'
    · simpa [batchOf] using congrFun h (Fin.natAdd (2 * g) j)
  · rintro ⟨hgate, hout⟩
    funext l
    exact forall_batchOf (P := (· = 0)) hgate hout l

section Run

variable {p m g nOut : ℕ}

/-- The batch of sharings opened during a run: `⟨x⟩ - ⟨a⟩` and `⟨y⟩ - ⟨b⟩` at every gate, then
the output-wire sharings. -/
@[expose] def OnlineRun.batchShare (run : OnlineRun p m g nOut) :
    Fin (2 * g + nOut) → AuthShare p m :=
  batchOf (fun s k => ![(run.gates k).maskedX, (run.gates k).maskedY] s) run.outShares

/-- The broadcast values of the batch: `d` and `e` at every gate, then the opened outputs. -/
@[expose] def OnlineRun.batchValue (run : OnlineRun p m g nOut) : Fin (2 * g + nOut) → ZMod p :=
  batchOf (fun s k => ![(run.gates k).openX, (run.gates k).openY] s) run.openedOut

/-- The publicly opened values `(a'_ℓ, δ_ℓ)` audited by `MACCheck`. -/
@[expose] def OnlineRun.batchOpened (run : OnlineRun p m g nOut) :
    Fin (2 * g + nOut) → OpenedValue p :=
  fun l => ⟨run.batchValue l, (run.batchShare l).delta⟩

/-- The opening-error log `a'_ℓ - a_ℓ` of every opened value of a run. -/
@[expose] def OnlineRun.openingErrors (run : OnlineRun p m g nOut) : Fin (2 * g + nOut) → ZMod p :=
  fun l => run.batchValue l - (run.batchShare l).secret

end Run

section Circuit

variable {p m nIn nOut : ℕ}

/-- The effective opening errors of gate `k`: the adversary's errors at a multiplication gate,
`0` at gates that open nothing. -/
@[expose] def effErr (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (adv : SPDZActiveAdversary p C.size nOut) (k : Fin C.size) : ZMod p × ZMod p :=
  if opIsMul (C.program.lines k).op then adv.mulErr k else 0

/-- The opening-error vector determined by the adversary alone. -/
@[expose] def advOpeningErrors (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (adv : SPDZActiveAdversary p C.size nOut) : Fin (2 * C.size + nOut) → ZMod p :=
  batchOf (fun s k => ![(effErr C adv k).1, (effErr C adv k).2] s) adv.outErr

/-- The opening-error log of an online run is the adversary's error vector, whatever the shares. -/
theorem openingErrors_evalCircuitOnline (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (inShares : Fin nIn → AuthShare p m) (triples : Fin C.size → Triple p m)
    (adv : SPDZActiveAdversary p C.size nOut) :
    (evalCircuitOnline C inShares triples adv).openingErrors = advOpeningErrors C adv := by
  funext l
  simp only [OnlineRun.openingErrors, OnlineRun.batchValue, OnlineRun.batchShare,
    comp_batchOf AuthShare.secret, batchOf_sub_batchOf, advOpeningErrors]
  congr 1
  · funext s k
    have h := err_evalGates C.program inShares triples adv.mulErr k
    simp only [GateRecord.err] at h
    fin_cases s
    · simpa [evalCircuitOnline, effErr] using congrArg Prod.fst h
    · simpa [evalCircuitOnline, effErr] using congrArg Prod.snd h
  · funext j
    simp [evalCircuitOnline]

/-- The opening-error vector vanishes iff every effective gate error and every output error does. -/
theorem advOpeningErrors_eq_zero_iff (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (adv : SPDZActiveAdversary p C.size nOut) :
    advOpeningErrors C adv = 0 ↔ (∀ k, effErr C adv k = 0) ∧ adv.outErr = 0 := by
  rw [advOpeningErrors, batchOf_eq_zero_iff, funext_iff]
  refine and_congr ⟨fun h k => Prod.ext (by simpa using h 0 k) (by simpa using h 1 k),
    fun h s k => ?_⟩ Iff.rfl
  fin_cases s <;> simp [h k]

/-- Honest-execution exactness of the online phase: whenever the opening-error log vanishes,
the opened outputs equal the plain circuit evaluation `C.eval` on the shared inputs. -/
theorem evalCircuitOnline_eq_circuitEval_of_zero_err [NeZero m]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (inShares : Fin nIn → AuthShare p m)
    (triples : Fin C.size → Triple p m) (adv : SPDZActiveAdversary p C.size nOut)
    (x : Fin nIn → ZMod p) (hx : ∀ i, (inShares i).secret = x i)
    (hT : ∀ k, (triples k).2.2.secret = (triples k).1.secret * (triples k).2.1.secret)
    (herr : (evalCircuitOnline C inShares triples adv).openingErrors = 0) :
    (evalCircuitOnline C inShares triples adv).openedOut =
      C.eval (arithInterpretation (ZMod p)) x := by
  rw [openingErrors_evalCircuitOnline, advOpeningErrors_eq_zero_iff] at herr
  obtain ⟨hk, hout⟩ := herr
  have hgate : ∀ k, (evalGates C.program inShares triples adv.mulErr k).err = 0 := fun k => by
    rw [err_evalGates]
    simpa [effErr] using hk k
  have hsec := secret_evalGates C.program inShares triples adv.mulErr hT hgate
  have hx' : (fun i => (inShares i).secret) = x := funext hx
  funext j
  simp only [evalCircuitOnline, hout, Pi.zero_apply, add_zero, Circuit.eval, Function.comp_apply,
    Program.trace]
  cases C.outputs j with
  | input i => simpa using hx i
  | gate k => simpa [hx'] using hsec k

end Circuit

/-! ### Beaver-triple hybrid offline data and batch `MACCheck` -/

/-- Offline data of the SPDZ Beaver-triple hybrid for `m` parties, `nIn` inputs and `g` gates:
the global MAC key `alpha` with its additive shares, authenticated input sharings, and one
authenticated Beaver triple per gate (only those at multiplication gates are consumed). -/
@[ext] structure SPDZOfflineData (p m nIn g : ℕ) where
  /-- The global MAC key `α`. -/
  alpha : ZMod p
  /-- Party `i`'s additive share `α_i` of the key. -/
  alphaShares : Fin m → ZMod p
  /-- Authenticated input sharings. -/
  inShares : Fin nIn → AuthShare p m
  /-- Authenticated Beaver triple available at each gate. -/
  triples : Fin g → Triple p m
  /-- The key shares sum to the key. -/
  sum_alphaShares : ∑ i, alphaShares i = alpha
  /-- Every input sharing carries a valid MAC. -/
  inShares_valid : ∀ j, (inShares j).Valid alpha
  /-- Every triple component carries a valid MAC. -/
  triples_valid : ∀ k, TripleValid alpha (triples k)
  /-- Every triple is a Beaver product `c = a * b`. -/
  triples_mul : ∀ k, (triples k).2.2.secret = (triples k).1.secret * (triples k).2.1.secret

section MACCheck

variable {p m nIn g nOut : ℕ}

/-- Party `i`'s local input to the batch `MACCheck` of a run. -/
@[expose] def checkInputs (off : SPDZOfflineData p m nIn g) (run : OnlineRun p m g nOut)
    (e : Fin (2 * g + nOut) → ZMod p) (i : Fin m) : PartyCheckInput p (2 * g + nOut) where
  opened := run.batchOpened
  macShares l := (run.batchShare l).macShares i
  keyShare := off.alphaShares i
  weights := e

/-- Batch `MACCheck` acceptance: the honest residuals plus the adversary's residual shift sum
to `0`. -/
@[expose] def macCheckAccepts (off : SPDZOfflineData p m nIn g) (run : OnlineRun p m g nOut)
    (shift : ZMod p) (e : Fin (2 * g + nOut) → ZMod p) : Bool :=
  decide (∑ i, checkResidual (checkInputs off run e i) + shift = 0)

/-- `MACCheck` accepts exactly on the cheating equation `α * ∑ ℓ, e_ℓ * err_ℓ = shift`. -/
theorem macCheckAccepts_eq_true_iff (off : SPDZOfflineData p m nIn g)
    (run : OnlineRun p m g nOut) (shift : ZMod p) (e : Fin (2 * g + nOut) → ZMod p)
    (hvalid : ∀ l, (run.batchShare l).Valid off.alpha) :
    macCheckAccepts off run shift e = true ↔
      off.alpha * linearCombAddHom run.openingErrors e = shift := by
  have hauth : PartyCheckInput.AuthenticFor off.alpha run.batchShare run.batchOpened e
      (checkInputs off run e) :=
    { opened_eq := fun _ => rfl
      weights_eq := fun _ => rfl
      macShares_eq := fun _ _ => rfl
      delta_eq := fun _ => rfl
      sum_keyShare := off.sum_alphaShares
      valid_shares := hvalid }
  rw [macCheckAccepts, decide_eq_true_iff]
  exact sum_checkResidual_add_eq_zero_iff hauth shift

end MACCheck

/-! ### The real-world game -/

section Outcome

variable {p m nIn nOut : ℕ}

/-- **MAC invariance of the online phase.** In the Beaver-triple hybrid, every gate output, every
opened masked sharing, and every output-wire sharing of the online run keeps the SPDZ MAC
invariant `Valid alpha`, whatever the adversary's additive errors. -/
theorem evalCircuitOnline_valid [NeZero m] (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (off : SPDZOfflineData p m nIn C.size) (adv : SPDZActiveAdversary p C.size nOut) :
    (∀ k, ((evalCircuitOnline C off.inShares off.triples adv).gates k).out.Valid off.alpha ∧
      ((evalCircuitOnline C off.inShares off.triples adv).gates k).maskedX.Valid off.alpha ∧
      ((evalCircuitOnline C off.inShares off.triples adv).gates k).maskedY.Valid off.alpha) ∧
    ∀ j, ((evalCircuitOnline C off.inShares off.triples adv).outShares j).Valid off.alpha := by
  have hg := valid_evalGates C.program off.inShares off.triples adv.mulErr off.inShares_valid
    off.triples_valid
  refine ⟨hg, fun j => ?_⟩
  simp only [evalCircuitOnline]
  cases C.outputs j with
  | input i => exact off.inShares_valid i
  | gate k => exact (hg k).1

/-- Every sharing opened by an online run is `Valid alpha`. -/
theorem valid_batchShare [NeZero m] (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (off : SPDZOfflineData p m nIn C.size) (adv : SPDZActiveAdversary p C.size nOut)
    (l : Fin (2 * C.size + nOut)) :
    ((evalCircuitOnline C off.inShares off.triples adv).batchShare l).Valid off.alpha := by
  obtain ⟨hg, hout⟩ := evalCircuitOnline_valid C off adv
  refine forall_batchOf (P := fun s : AuthShare p m => s.Valid off.alpha) (fun s k => ?_) hout l
  fin_cases s
  · exact (hg k).2.1
  · exact (hg k).2.2

/-- The outcome of the real execution: run the online phase, then the batch `MACCheck` with
public weights `e`; output the opened values on acceptance and abort (`none`) otherwise. -/
@[expose] def spdzOnlineOutcome (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (off : SPDZOfflineData p m nIn C.size) (adv : SPDZActiveAdversary p C.size nOut)
    (e : Fin (2 * C.size + nOut) → ZMod p) : Option (Fin nOut → ZMod p) :=
  let run := evalCircuitOnline C off.inShares off.triples adv
  if macCheckAccepts off run (adv.deltaShift e) e then some run.openedOut else none

/-- The real execution delivers an output iff the `MACCheck` cheating equation holds. -/
theorem isSome_spdzOnlineOutcome_iff [NeZero m] (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (off : SPDZOfflineData p m nIn C.size) (adv : SPDZActiveAdversary p C.size nOut)
    (e : Fin (2 * C.size + nOut) → ZMod p) :
    (spdzOnlineOutcome C off adv e).isSome ↔
      off.alpha * linearCombAddHom (advOpeningErrors C adv) e = adv.deltaShift e := by
  rw [← openingErrors_evalCircuitOnline C off.inShares off.triples adv,
    ← macCheckAccepts_eq_true_iff _ _ _ _ (valid_batchShare C off adv)]
  simp only [spdzOnlineOutcome]
  split_ifs with h <;> simp [h]

/-- Without opening errors, every delivered output is the circuit evaluation. -/
theorem eq_circuitEval_of_spdzOnlineOutcome_eq_some [NeZero m]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (off : SPDZOfflineData p m nIn C.size)
    (adv : SPDZActiveAdversary p C.size nOut) (e : Fin (2 * C.size + nOut) → ZMod p)
    (x : Fin nIn → ZMod p) (hx : ∀ i, (off.inShares i).secret = x i)
    (herr : advOpeningErrors C adv = 0) {y : Fin nOut → ZMod p}
    (hy : spdzOnlineOutcome C off adv e = some y) :
    y = C.eval (arithInterpretation (ZMod p)) x := by
  simp only [spdzOnlineOutcome] at hy
  split_ifs at hy
  rw [← Option.some_inj.mp hy]
  exact evalCircuitOnline_eq_circuitEval_of_zero_err C _ _ adv x hx off.triples_mul
    ((openingErrors_evalCircuitOnline _ _ _ _).trans herr)

end Outcome

/-- Additive sharing of `s` completed at party `h₀`: every other party `i` holds the raw
randomness `r i` and party `h₀` holds `s - ∑ i ≠ h₀, r i`. -/
@[expose] def shareWith {p m : ℕ} (h₀ : Fin m) (s : ZMod p) (r : Fin m → ZMod p) :
    Fin m → ZMod p :=
  r + Pi.single h₀ (s - ∑ i, r i)

@[simp] theorem sum_shareWith {p m : ℕ} (h₀ : Fin m) (s : ZMod p) (r : Fin m → ZMod p) :
    ∑ i, shareWith h₀ s r i = s := by
  simp [shareWith, Finset.sum_add_distrib]

theorem shareWith_of_ne {p m : ℕ} {h₀ i : Fin m} (h : i ≠ h₀) (s : ZMod p) (r : Fin m → ZMod p) :
    shareWith h₀ s r i = r i := by
  simp [shareWith, h]

/-- Raw randomness of one Beaver triple: value shares of `a` and `b` (uniform, so `a` and `b`
are uniform), and the raw randomness of the completed sharings of `c = a * b` and of the MACs. -/
structure TripleRand (p m : ℕ) where
  /-- Value shares of `a`. -/
  aVal : Fin m → ZMod p
  /-- Value shares of `b`. -/
  bVal : Fin m → ZMod p
  /-- Raw randomness of the sharing of `c = a * b`. -/
  cVal : Fin m → ZMod p
  /-- Raw randomness of the MAC sharing of `a`. -/
  aMac : Fin m → ZMod p
  /-- Raw randomness of the MAC sharing of `b`. -/
  bMac : Fin m → ZMod p
  /-- Raw randomness of the MAC sharing of `c`. -/
  cMac : Fin m → ZMod p

/-- `TripleRand` as a product of six share vectors. -/
@[expose] def TripleRand.equivProd (p m : ℕ) :
    TripleRand p m ≃ (Fin m → ZMod p) × (Fin m → ZMod p) × (Fin m → ZMod p) ×
      (Fin m → ZMod p) × (Fin m → ZMod p) × (Fin m → ZMod p) where
  toFun t := (t.aVal, t.bVal, t.cVal, t.aMac, t.bMac, t.cMac)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {p m : ℕ} [NeZero p] : Fintype (TripleRand p m) :=
  Fintype.ofEquiv _ (TripleRand.equivProd p m).symm

instance {p m : ℕ} : Nonempty (TripleRand p m) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Raw randomness of the offline phase: key-share randomness, input-sharing randomness, and one
`TripleRand` per gate. -/
structure PrepRand (p m nIn g : ℕ) where
  /-- Raw randomness of the key sharing. -/
  alphaRand : Fin m → ZMod p
  /-- Raw randomness of the value sharing of each input. -/
  inVal : Fin nIn → Fin m → ZMod p
  /-- Raw randomness of the MAC sharing of each input. -/
  inMac : Fin nIn → Fin m → ZMod p
  /-- Raw randomness of the triple at each gate. -/
  tri : Fin g → TripleRand p m

/-- `PrepRand` as a product. -/
@[expose] def PrepRand.equivProd (p m nIn g : ℕ) :
    PrepRand p m nIn g ≃ (Fin m → ZMod p) × (Fin nIn → Fin m → ZMod p) ×
      (Fin nIn → Fin m → ZMod p) × (Fin g → TripleRand p m) where
  toFun r := (r.alphaRand, r.inVal, r.inMac, r.tri)
  invFun r := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {p m nIn g : ℕ} [NeZero p] : Fintype (PrepRand p m nIn g) :=
  Fintype.ofEquiv _ (PrepRand.equivProd p m nIn g).symm

instance {p m nIn g : ℕ} : Nonempty (PrepRand p m nIn g) := ⟨⟨0, 0, 0, fun _ => ⟨0, 0, 0, 0, 0, 0⟩⟩⟩

section Sampling

variable {p m nIn g : ℕ}

/-- The authenticated triple built from raw randomness, completed at party `h₀`. -/
@[expose] def mkTriple (h₀ : Fin m) (alpha : ZMod p) (t : TripleRand p m) : Triple p m :=
  (⟨0, t.aVal, shareWith h₀ (alpha * ∑ i, t.aVal i) t.aMac⟩,
    ⟨0, t.bVal, shareWith h₀ (alpha * ∑ i, t.bVal i) t.bMac⟩,
    ⟨0, shareWith h₀ ((∑ i, t.aVal i) * ∑ i, t.bVal i) t.cVal,
      shareWith h₀ (alpha * ((∑ i, t.aVal i) * ∑ i, t.bVal i)) t.cMac⟩)

/-- The authenticated sharing of an input `x`, completed at party `h₀`. -/
@[expose] def mkInput (h₀ : Fin m) (alpha x : ZMod p) (rv rm : Fin m → ZMod p) : AuthShare p m :=
  ⟨0, shareWith h₀ x rv, shareWith h₀ (alpha * x) rm⟩

/-- The Beaver-triple hybrid offline data generated from key `alpha` and raw randomness `r`.
Following the preprocessing functionality of [DPSZ12], every party other than `h₀` receives raw
uniform shares and party `h₀` receives the share completing each constrained sharing. -/
@[expose] def offlineOf (h₀ : Fin m) (x : Fin nIn → ZMod p) (alpha : ZMod p)
    (r : PrepRand p m nIn g) : SPDZOfflineData p m nIn g where
  alpha := alpha
  alphaShares := shareWith h₀ alpha r.alphaRand
  inShares j := mkInput h₀ alpha (x j) (r.inVal j) (r.inMac j)
  triples k := mkTriple h₀ alpha (r.tri k)
  sum_alphaShares := sum_shareWith _ _ _
  inShares_valid j := by simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, mkInput]
  triples_valid k := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, mkTriple]
  triples_mul k := by simp [AuthShare.secret, mkTriple]

/-- The generated input sharings reconstruct the inputs. -/
theorem secret_inShares_offlineOf (h₀ : Fin m) (x : Fin nIn → ZMod p) (alpha : ZMod p)
    (r : PrepRand p m nIn g) (i : Fin nIn) : ((offlineOf h₀ x alpha r).inShares i).secret = x i :=
  by simp [offlineOf, mkInput, AuthShare.secret]

end Sampling

section Game

variable {p m nIn nOut : ℕ}

/-- The real-world game of the SPDZ online phase in the Beaver-triple hybrid: sample a uniform key
`alpha` and offline randomness (completed at party `h₀`), run the online phase against the
active adversary `adv`, run batch `MACCheck` with uniform weights `e`, and output `none` on
abort or the opened outputs on acceptance. -/
@[expose] noncomputable def spdzOnlineRealGame [NeZero p]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (x : Fin nIn → ZMod p) (adv : SPDZActiveAdversary p C.size nOut) (h₀ : Fin m) :
    ProbComp (Option (Fin nOut → ZMod p)) := do
  let alpha ← ProbComp.uniform (ZMod p)
  let r ← ProbComp.uniform (PrepRand p m nIn C.size)
  let e ← ProbComp.uniform (Fin (2 * C.size + nOut) → ZMod p)
  return spdzOnlineOutcome C (offlineOf h₀ x alpha r) adv e

/-- The probability of an event is the probability that its indicator is `true`. -/
theorem toOuterMeasure_eq_map_decide {α : Type*} (μ : PMF α) (B : Set α)
    [DecidablePred (· ∈ B)] : μ.toOuterMeasure B = (μ.map fun a => decide (a ∈ B)) true := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext a
  simp

/-- The `MACCheck` cheating-equation bound of [DKLPSS13], Lemma 1, stated directly on `PMF`s: for
independent uniform key `alpha` and weights `e`, the probability that the error vector `err` is
nonzero and `alpha * ∑ ℓ, e_ℓ * err_ℓ = deltaShift e` is at most `2 / p`. -/
theorem uniform_bind_cheat_le [Fact (Nat.Prime p)] {T : ℕ} (err : Fin T → ZMod p)
    (deltaShift : (Fin T → ZMod p) → ZMod p) :
    ((PMF.uniformOfFintype (ZMod p)).bind fun alpha =>
      (PMF.uniformOfFintype (Fin T → ZMod p)).bind fun e =>
        PMF.pure (decide (err ≠ 0 ∧ alpha * linearCombAddHom err e = deltaShift e))) true ≤
      2 / (p : ℝ≥0∞) := by
  by_cases herr : err = 0
  · simp [herr]
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp herr
  simp only [herr, ne_eq, not_false_eq_true, true_and]
  rw [PMF.bind_comm, PMF.bind_apply]
  let μ := PMF.uniformOfFintype (Fin T → ZMod p)
  let S : Set (Fin T → ZMod p) := {e | ∑ l, e l * err l = 0}
  have hstep (e : Fin T → ZMod p) :
      μ e * ((PMF.uniformOfFintype (ZMod p)).bind
        (fun alpha => PMF.pure (decide (alpha * linearCombAddHom err e = deltaShift e)))) true ≤
      S.indicator μ e + μ e * (p : ℝ≥0∞)⁻¹ := by
    have hkey := eval_macKey_guess_le (linearCombAddHom err e) (deltaShift e)
    rw [PMF.map] at hkey
    refine (mul_le_mul_right hkey (μ e)).trans ?_
    by_cases he : ∑ l, e l * err l = 0 <;> simp [S, he, linearCombAddHom_apply, mul_add]
  calc ∑' e, μ e *
        ((PMF.uniformOfFintype (ZMod p)).bind
          (fun alpha => PMF.pure (decide (alpha * linearCombAddHom err e = deltaShift e)))) true
      ≤ ∑' e, (S.indicator μ e + μ e * (p : ℝ≥0∞)⁻¹) := tsum_le_tsum hstep
    _ = μ.toOuterMeasure S + (p : ℝ≥0∞)⁻¹ := by
        rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right,
          PMF.tsum_coe, one_mul]
    _ = (p : ℝ≥0∞)⁻¹ + (p : ℝ≥0∞)⁻¹ := by
        rw [toOuterMeasure_uniform_linearComb_eq_zero hl₀, ZMod.card, one_div]
    _ = 2 / (p : ℝ≥0∞) := by rw [div_eq_mul_inv, two_mul]

/-- Master soundness bound: any event of the real game that forces a nonzero opening-error log and
the `MACCheck` cheating equation has probability at most `2 / p`. -/
theorem toOuterMeasure_spdzOnlineRealGame_le [Fact (Nat.Prime p)]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p)
    (adv : SPDZActiveAdversary p C.size nOut) (h₀ : Fin m) (B : Set (Option (Fin nOut → ZMod p)))
    (hB : ∀ alpha (r : PrepRand p m nIn C.size) e,
      spdzOnlineOutcome C (offlineOf h₀ x alpha r) adv e ∈ B →
        advOpeningErrors C adv ≠ 0 ∧
          alpha * linearCombAddHom (advOpeningErrors C adv) e = adv.deltaShift e) :
    (ProbComp.eval (spdzOnlineRealGame C x adv h₀)).toOuterMeasure B ≤ 2 / (p : ℝ≥0∞) := by
  classical
  refine le_trans ?_ (uniform_bind_cheat_le (advOpeningErrors C adv) adv.deltaShift)
  rw [toOuterMeasure_eq_map_decide]
  simp only [spdzOnlineRealGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  refine PMF.bind_apply_mono_on_support _ _ fun alpha _ => ?_
  refine le_of_le_of_eq ?_ (congrArg (fun μ : PMF Bool => μ true)
    (PMF.bind_const (PMF.uniformOfFintype (PrepRand p m nIn C.size)) _))
  refine PMF.bind_apply_mono_on_support _ _ fun r _ => ?_
  refine PMF.bind_apply_mono_on_support _ _ fun e _ => ?_
  by_cases h : spdzOnlineOutcome C (offlineOf h₀ x alpha r) adv e ∈ B
  · obtain ⟨h1, h2⟩ := hB alpha r e h
    rw [linearCombAddHom_apply] at h2
    simp [h, h1, h2]
  · simp [h]

/-- **Batch `MACCheck` abort soundness.** For every prime `p`, circuit `C`, inputs `x`, and active
additive-error adversary `adv`, the real game outputs a wrong result `some y` with
`y ≠ C.eval x` with probability at most `2 / p`, independently of the size of `C`. -/
theorem spdzOnline_cheat_prob_le [Fact (Nat.Prime p)]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p)
    (adv : SPDZActiveAdversary p C.size nOut) (h₀ : Fin m) :
    (ProbComp.eval (spdzOnlineRealGame C x adv h₀)).toOuterMeasure
        {o | ∃ y, o = some y ∧ y ≠ C.eval (arithInterpretation (ZMod p)) x} ≤
      2 / (p : ℝ≥0∞) := by
  have : NeZero m := NeZero.of_pos (Fin.pos h₀)
  refine toOuterMeasure_spdzOnlineRealGame_le C x adv h₀ _ fun alpha r e ⟨y, hy, hne⟩ => ?_
  have herr : advOpeningErrors C adv ≠ 0 := fun herr =>
    hne (eq_circuitEval_of_spdzOnlineOutcome_eq_some C _ adv e x
      (secret_inShares_offlineOf h₀ x alpha r) herr hy)
  refine ⟨herr, ?_⟩
  exact (isSome_spdzOnlineOutcome_iff C (offlineOf h₀ x alpha r) adv e).1 (by simp [hy])

/-- **Honest acceptance.** Against the error-free adversary, batch `MACCheck` accepts with
probability `1` and the real game outputs `some (C.eval x)`. -/
theorem evalCircuitOnline_honest_accepts [NeZero p]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p) (h₀ : Fin m) :
    ProbComp.eval (spdzOnlineRealGame C x (SPDZActiveAdversary.honest p C.size nOut) h₀) =
      PMF.pure (some (C.eval (arithInterpretation (ZMod p)) x)) := by
  have : NeZero m := NeZero.of_pos (Fin.pos h₀)
  have herr : advOpeningErrors C (SPDZActiveAdversary.honest p C.size nOut) = 0 := by
    rw [advOpeningErrors_eq_zero_iff]
    exact ⟨fun k => by simp [effErr, SPDZActiveAdversary.honest], rfl⟩
  have hout : ∀ alpha (r : PrepRand p m nIn C.size) e,
      spdzOnlineOutcome C (offlineOf h₀ x alpha r) (SPDZActiveAdversary.honest p C.size nOut) e =
        some (C.eval (arithInterpretation (ZMod p)) x) := fun alpha r e => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
      ((isSome_spdzOnlineOutcome_iff C (offlineOf h₀ x alpha r)
        (SPDZActiveAdversary.honest p C.size nOut) e).2
        (by rw [herr]; simp [SPDZActiveAdversary.honest]))
    rw [hy, eq_circuitEval_of_spdzOnlineOutcome_eq_some C _ _ e x
      (secret_inShares_offlineOf h₀ x alpha r) herr hy]
  simp only [spdzOnlineRealGame, hout, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_const]

end Game

end PaperLib.InformationTheory.Cryptography.MultipartyComputation.SPDZOnline
