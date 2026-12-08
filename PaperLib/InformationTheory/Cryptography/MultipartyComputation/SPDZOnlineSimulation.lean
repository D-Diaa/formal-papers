module

public import PaperLib.InformationTheory.Cryptography.MultipartyComputation.SPDZOnline

import CslibFrontier.Probability.PMF.Bind

/-!
# SPDZ Online Phase: Ideal-World Simulation With Abort

This module proves that the SPDZ online phase of `SPDZOnline` ([DPSZ12], [DKLPSS13]) securely
evaluates an arbitrary arithmetic circuit with abort against an active additive-error adversary
corrupting any coalition `I` that misses at least one party (a dishonest majority is allowed):
the adversary's real view is within statistical distance `2 / p` of the view produced by a
simulator that only learns the circuit output.

## Views and simulator

* `SPDZView`: the corrupt parties' offline material (`PartyPrep`), the broadcast openings
  `(d, e)` of every gate, the public `MACCheck` weights, and the honest parties' output.
* `spdzOnlineRealView`: the real execution of `spdzOnlineRealGame`, recording this view.
* `spdzOnlineSim` / `spdzOnlineIdealWithAbort`: the simulator picks an honest party `h₀ ∉ I`,
  samples the corrupt offline material uniformly, simulates every opened pair `(d, e)` of a
  multiplication gate as an exact uniform element of `ZMod p × ZMod p` (the one-time pads of
  `h₀`'s Beaver shares), and delivers the ideal output `y = C.eval x` exactly when the adversary
  introduces no opening error and no residual shift, aborting otherwise.

## Proof outline

* `eval_spdzOnlineRealView_pivot`: the real view does not depend on the party completing the
  constrained sharings (the re-randomization `movePrep` is a bijection).
* `shear_injective`, `shearPrep_bijective`: replacing `h₀`'s value shares of each triple's `a`
  and `b` by the broadcast openings is a bijection of the offline randomness (a triangular
  one-time pad, gate by gate), under which the real view becomes the simulated view
  (`realViewOf_eq_simViewOf_shearPrep`).
* `eval_spdzOnlineRealView_eq_of_advOpeningErrors_eq_zero`: without opening errors the
  simulation is perfect.
* `eval_spdzOnlineIdealWithAbort_eq_map_abort`: with opening errors the ideal view is the real
  view with its outcome replaced by an abort, and the real game accepts with probability at most
  `2 / p` (`toOuterMeasure_spdzOnlineRealGame_le`).

## Main results

* `spdzOnline_closeTo_idealWithAbort`: `CloseTo` real view and ideal view with abort within
  `2 / p`, for every completing party of the real preprocessing and every honest `h₀ ∉ I`.
* `spdzOnline_closeTo_idealWithAbort_of_ne_univ`: the same for every coalition `I ≠ univ`.
* A concrete witness: three parties over `ZMod 11` with corrupt majority `{0, 1}` evaluating
  `(x₀ + x₁) * x₂`.

## Deviations from the sources

* The view records the opened values and the output delivered after a successful batch check;
  the honest parties' output-share and residual broadcasts are not part of it.
* The adversary is the deterministic additive-error adversary of `SPDZActiveAdversary`; its
  strategy does not adapt to its view.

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

/-! ### Views -/

/-- The offline material held by one party: its key share, its value and MAC shares of every
input, and its value and MAC shares of every triple component. -/
@[ext] structure PartyPrep (p nIn g : ℕ) where
  /-- Key share `α_i`. -/
  alphaShare : ZMod p
  /-- Value share of each input. -/
  inVal : Fin nIn → ZMod p
  /-- MAC share of each input. -/
  inMac : Fin nIn → ZMod p
  /-- Value share of `a` at each gate. -/
  aVal : Fin g → ZMod p
  /-- Value share of `b` at each gate. -/
  bVal : Fin g → ZMod p
  /-- Value share of `c` at each gate. -/
  cVal : Fin g → ZMod p
  /-- MAC share of `a` at each gate. -/
  aMac : Fin g → ZMod p
  /-- MAC share of `b` at each gate. -/
  bMac : Fin g → ZMod p
  /-- MAC share of `c` at each gate. -/
  cMac : Fin g → ZMod p

/-- The adversary's view of an execution: the offline material of every corrupt party (`none`
for honest parties), the broadcast openings `(d, e)` of every gate (`(0, 0)` at gates that open
nothing), the public `MACCheck` weights, and the honest parties' output (`none` on abort). -/
structure SPDZView (p m nIn g nOut : ℕ) where
  /-- Offline material of the corrupt parties. -/
  corrupt : Fin m → Option (PartyPrep p nIn g)
  /-- Broadcast openings of every gate. -/
  opened : Fin g → ZMod p × ZMod p
  /-- Public `MACCheck` weights. -/
  weights : Fin (2 * g + nOut) → ZMod p
  /-- Output delivered to the honest parties. -/
  outcome : Option (Fin nOut → ZMod p)

section Views

variable {p m nIn nOut : ℕ}

/-- Party `i`'s offline material in offline data `off`. -/
@[expose] def partyPrepOf {g : ℕ} (off : SPDZOfflineData p m nIn g) (i : Fin m) :
    PartyPrep p nIn g :=
  ⟨off.alphaShares i, fun j => (off.inShares j).valShares i, fun j => (off.inShares j).macShares i,
    fun k => (off.triples k).1.valShares i, fun k => (off.triples k).2.1.valShares i,
    fun k => (off.triples k).2.2.valShares i, fun k => (off.triples k).1.macShares i,
    fun k => (off.triples k).2.1.macShares i, fun k => (off.triples k).2.2.macShares i⟩

/-- Party `i`'s coordinate of the raw offline randomness. -/
@[expose] def partyPrepRaw {g : ℕ} (r : PrepRand p m nIn g) (i : Fin m) : PartyPrep p nIn g :=
  ⟨r.alphaRand i, fun j => r.inVal j i, fun j => r.inMac j i, fun k => (r.tri k).aVal i,
    fun k => (r.tri k).bVal i, fun k => (r.tri k).cVal i, fun k => (r.tri k).aMac i,
    fun k => (r.tri k).bMac i, fun k => (r.tri k).cMac i⟩

/-- Parties other than the completing party hold their raw randomness. -/
theorem partyPrepOf_offlineOf_of_ne {g : ℕ} {h₀ i : Fin m} (hi : i ≠ h₀) (x : Fin nIn → ZMod p)
    (alpha : ZMod p) (r : PrepRand p m nIn g) :
    partyPrepOf (offlineOf h₀ x alpha r) i = partyPrepRaw r i := by
  ext <;> simp [partyPrepOf, partyPrepRaw, offlineOf, mkInput, mkTriple, shareWith_of_ne hi]

/-- The adversary's view of the real execution with corrupt coalition `I`. -/
@[expose] def realViewOf (C : Circuit (arithSignature (ZMod p)) nIn nOut) (I : Finset (Fin m))
    (off : SPDZOfflineData p m nIn C.size) (adv : SPDZActiveAdversary p C.size nOut)
    (e : Fin (2 * C.size + nOut) → ZMod p) : SPDZView p m nIn C.size nOut :=
  let run := evalCircuitOnline C off.inShares off.triples adv
  ⟨fun i => if i ∈ I then some (partyPrepOf off i) else none,
    fun k => ((run.gates k).openX, (run.gates k).openY), e, spdzOnlineOutcome C off adv e⟩

/-- The real-world view game: the real execution of `spdzOnlineRealGame`, recording the
adversary's view of coalition `I`. -/
@[expose] noncomputable def spdzOnlineRealView [NeZero p]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (x : Fin nIn → ZMod p) (I : Finset (Fin m)) (adv : SPDZActiveAdversary p C.size nOut)
    (h₀ : Fin m) : ProbComp (SPDZView p m nIn C.size nOut) := do
  let alpha ← ProbComp.uniform (ZMod p)
  let r ← ProbComp.uniform (PrepRand p m nIn C.size)
  let e ← ProbComp.uniform (Fin (2 * C.size + nOut) → ZMod p)
  return realViewOf C I (offlineOf h₀ x alpha r) adv e

/-- The simulated view, from the simulator's coins `r`, `e`, the ideal output `y`, and the
honest party `h₀`: uniform corrupt offline material, the coordinates of `h₀`'s `a`/`b` shares as
uniform openings `(d, e)` of every multiplication gate, and delivery of `y` exactly when the
adversary introduces no opening error and no residual shift. -/
@[expose] def simViewOf (C : Circuit (arithSignature (ZMod p)) nIn nOut) (I : Finset (Fin m))
    (h₀ : Fin m) (adv : SPDZActiveAdversary p C.size nOut) (y : Fin nOut → ZMod p)
    (r : PrepRand p m nIn C.size) (e : Fin (2 * C.size + nOut) → ZMod p) :
    SPDZView p m nIn C.size nOut :=
  ⟨fun i => if i ∈ I then some (partyPrepRaw r i) else none,
    fun k => if opIsMul (C.program.lines k).op then ((r.tri k).aVal h₀, (r.tri k).bVal h₀) else 0,
    e, if advOpeningErrors C adv = 0 ∧ adv.deltaShift e = 0 then some y else none⟩

/-- The simulator for coalition `I` with honest party `h₀`, given the ideal output `y`. -/
@[expose] noncomputable def spdzOnlineSim [NeZero p]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (I : Finset (Fin m)) (adv : SPDZActiveAdversary p C.size nOut) (h₀ : Fin m)
    (y : Fin nOut → ZMod p) : ProbComp (SPDZView p m nIn C.size nOut) := do
  let r ← ProbComp.uniform (PrepRand p m nIn C.size)
  let e ← ProbComp.uniform (Fin (2 * C.size + nOut) → ZMod p)
  return simViewOf C I h₀ adv y r e

/-- The ideal world with abort: the ideal functionality evaluates `y = C.eval x` and hands it to
the simulator, which produces the adversary's view and decides whether the honest parties receive
`y` or abort. -/
@[expose] noncomputable def spdzOnlineIdealWithAbort [NeZero p]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p) (I : Finset (Fin m))
    (adv : SPDZActiveAdversary p C.size nOut) (h₀ : Fin m) :
    ProbComp (SPDZView p m nIn C.size nOut) :=
  spdzOnlineSim C I adv h₀ (C.eval (arithInterpretation (ZMod p)) x)

end Views

/-! ### The one-time-pad change of variables -/

section Shear

variable {p m n g : ℕ}

/-- The broadcast pair `(d, e)` of a gate record. -/
@[expose] def GateRecord.opened (r : GateRecord p m) : ZMod p × ZMod p := (r.openX, r.openY)

theorem opened_stepOp_of_not_mul (op : ArithOp (ZMod p))
    (v : Fin ((arithSignature (ZMod p)).Arity op) → AuthShare p m) (t : Triple p m)
    (err : ZMod p × ZMod p) (h : opIsMul op = false) : (stepOp op v t err).opened = 0 := by
  cases op <;> simp_all [stepOp, GateRecord.opened, opIsMul]

/-- Gates other than multiplications broadcast nothing. -/
theorem opened_evalGates_of_not_mul (P : Program (arithSignature (ZMod p)) n g)
    (xs : Fin n → AuthShare p m) (T : Fin g → Triple p m) (E : Fin g → ZMod p × ZMod p)
    (k : Fin g) (h : opIsMul (P.lines k).op = false) : (evalGates P xs T E k).opened = 0 := by
  induction P with
  | empty => exact Fin.elim0 k
  | gate P line ih =>
      refine Fin.lastCases (fun h => ?_) (fun j h => ?_) k h
      · simp only [Program.lines_gate_last, Line.mapWires_op] at h
        rw [evalGates_gate_last, lineStep]
        exact opened_stepOp_of_not_mul _ _ _ _ h
      · simp only [Program.lines_gate_castSucc, Line.mapWires_op] at h
        rw [evalGates_gate_castSucc]
        exact ih _ _ j h

/-- Overwrite party `h₀`'s value shares of `a` and `b` by the pair `d`. -/
@[expose] def setPad (h₀ : Fin m) (d : ZMod p × ZMod p) (t : TripleRand p m) : TripleRand p m :=
  ⟨Function.update t.aVal h₀ d.1, Function.update t.bVal h₀ d.2, t.cVal, t.aMac, t.bMac, t.cMac⟩

/-- The change of variables replacing, at every multiplication gate, party `h₀`'s value shares of
`a` and `b` by the broadcast openings `(d, e)` of that gate. -/
@[expose] def shear (h₀ : Fin m) (alpha : ZMod p) (P : Program (arithSignature (ZMod p)) n g)
    (xs : Fin n → AuthShare p m) (E : Fin g → ZMod p × ZMod p) (u : Fin g → TripleRand p m) :
    Fin g → TripleRand p m := fun k =>
  if opIsMul (P.lines k).op then setPad h₀ (evalGates P xs (mkTriple h₀ alpha ∘ u) E k).opened (u k)
  else u k

theorem shear_gate_castSucc (h₀ : Fin m) (alpha : ZMod p)
    (P : Program (arithSignature (ZMod p)) n g) (line : Line (arithSignature (ZMod p)) n g)
    (xs : Fin n → AuthShare p m) (E : Fin (g + 1) → ZMod p × ZMod p)
    (u : Fin (g + 1) → TripleRand p m) (j : Fin g) :
    shear h₀ alpha (P.gate line) xs E u j.castSucc =
      shear h₀ alpha P xs (E ∘ Fin.castSucc) (u ∘ Fin.castSucc) j := by
  simp only [shear, Program.lines_gate_castSucc, Line.mapWires_op, evalGates_gate_castSucc]
  rfl

theorem shear_gate_last (h₀ : Fin m) (alpha : ZMod p)
    (P : Program (arithSignature (ZMod p)) n g) (line : Line (arithSignature (ZMod p)) n g)
    (xs : Fin n → AuthShare p m) (E : Fin (g + 1) → ZMod p × ZMod p)
    (u : Fin (g + 1) → TripleRand p m) :
    shear h₀ alpha (P.gate line) xs E u (Fin.last g) =
      if opIsMul line.op then
        setPad h₀ (lineStep line xs (fun j =>
          (evalGates P xs (mkTriple h₀ alpha ∘ (u ∘ Fin.castSucc)) (E ∘ Fin.castSucc) j).out)
          (mkTriple h₀ alpha (u (Fin.last g))) (E (Fin.last g))).opened (u (Fin.last g))
      else u (Fin.last g) := by
  simp only [shear, Program.lines_gate_last, Line.mapWires_op, evalGates_gate_last]
  rfl

theorem eq_of_sum_eq_of_forall_ne {h₀ : Fin m} {f f' : Fin m → ZMod p}
    (hsum : ∑ i, f i = ∑ i, f' i) (hne : ∀ i, i ≠ h₀ → f i = f' i) : f = f' := by
  funext i
  by_cases hi : i = h₀
  · subst hi
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ f' (Finset.mem_univ i)
    have h3 : ∑ j ∈ Finset.univ.erase i, f j = ∑ j ∈ Finset.univ.erase i, f' j :=
      Finset.sum_congr rfl fun j hj => hne j (Finset.ne_of_mem_erase hj)
    rw [h3] at h1
    exact add_right_cancel (h1.trans (hsum.trans h2.symm))
  · exact hne i hi

/-- Per-gate one-time pad: for fixed earlier gates, the shear step at a gate is injective. -/
theorem shearStep_injective {k : ℕ} (h₀ : Fin m) (alpha : ZMod p)
    (line : Line (arithSignature (ZMod p)) n k) (xs : Fin n → AuthShare p m)
    (prior : Fin k → AuthShare p m) (err : ZMod p × ZMod p) {s t : TripleRand p m}
    (h : (if opIsMul line.op then
        setPad h₀ (lineStep line xs prior (mkTriple h₀ alpha s) err).opened s else s) =
      (if opIsMul line.op then
        setPad h₀ (lineStep line xs prior (mkTriple h₀ alpha t) err).opened t else t)) :
    s = t := by
  obtain ⟨op, w⟩ := line
  cases op with
  | add => simpa [opIsMul] using h
  | const c => simpa [opIsMul] using h
  | mul =>
      obtain ⟨sa, sb, sc, sam, sbm, scm⟩ := s
      obtain ⟨ta, tb, tc, tam, tbm, tcm⟩ := t
      simp only [opIsMul, ite_true, setPad, lineStep, stepOp, GateRecord.opened,
        TripleRand.mk.injEq] at h
      obtain ⟨ha, hb, hc, ham, hbm, hcm⟩ := h
      have hda := congrFun ha h₀
      have hdb := congrFun hb h₀
      simp only [Function.update_self, add_left_inj, AuthShare.secret_sub, sub_right_inj]
        at hda hdb
      simp only [mkTriple, AuthShare.secret] at hda hdb
      have hna : ∀ i, i ≠ h₀ → sa i = ta i := fun i hi => by
        simpa [Function.update_of_ne hi] using congrFun ha i
      have hnb : ∀ i, i ≠ h₀ → sb i = tb i := fun i hi => by
        simpa [Function.update_of_ne hi] using congrFun hb i
      rw [eq_of_sum_eq_of_forall_ne hda hna, eq_of_sum_eq_of_forall_ne hdb hnb, hc, ham, hbm, hcm]

/-- The shear is injective: the broadcast openings determine party `h₀`'s pads gate by gate. -/
theorem shear_injective (h₀ : Fin m) (alpha : ZMod p) (P : Program (arithSignature (ZMod p)) n g)
    (xs : Fin n → AuthShare p m) (E : Fin g → ZMod p × ZMod p) :
    Function.Injective (shear h₀ alpha P xs E) := by
  induction P with
  | empty => exact fun u v _ => funext fun k => Fin.elim0 k
  | gate P line ih =>
      intro u v h
      have hcs : u ∘ Fin.castSucc = v ∘ Fin.castSucc := ih (E ∘ Fin.castSucc) <| funext fun j => by
        simpa only [shear_gate_castSucc] using congrFun h j.castSucc
      have hlast := congrFun h (Fin.last _)
      rw [shear_gate_last, shear_gate_last, hcs] at hlast
      have hl := shearStep_injective h₀ alpha line xs _ _ hlast
      funext k
      exact Fin.lastCases hl (fun j => congrFun hcs j) k

end Shear

/-- A uniform draw is invariant under precomposition with a bijection. -/
theorem uniform_bind_comp_of_bijective {α β : Type*} [Fintype α] [Nonempty α] {φ : α → α}
    (hφ : Function.Bijective φ) (F : α → PMF β) :
    ((PMF.uniformOfFintype α).bind fun a => F (φ a)) = (PMF.uniformOfFintype α).bind F := by
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.ofBijective φ hφ)]
  rw [PMF.bind_map]
  rfl

/-! ### Independence of the completing party -/

section Pivot

variable {p m nIn nOut g : ℕ}

/-- Re-randomization moving the completing party of a sharing of `s` from `h₀` to `h₁`: keep the
completed sharing and store the discarded coordinate `v h₀` at `h₁`. -/
@[expose] def movePivot (h₀ h₁ : Fin m) (s : ZMod p) (v : Fin m → ZMod p) : Fin m → ZMod p :=
  shareWith h₀ s v + Pi.single h₁ (v h₀)

theorem shareWith_add_single {h₁ : Fin m} {s : ZMod p} {w : Fin m → ZMod p}
    (hw : ∑ i, w i = s) (c : ZMod p) : shareWith h₁ s (w + Pi.single h₁ c) = w := by
  funext i
  simp only [shareWith, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ite_true, hw]
  by_cases hi : i = h₁
  · subst hi
    simp
  · simp [hi]

theorem shareWith_movePivot (h₀ h₁ : Fin m) (s : ZMod p) (v : Fin m → ZMod p) :
    shareWith h₁ s (movePivot h₀ h₁ s v) = shareWith h₀ s v :=
  shareWith_add_single (sum_shareWith h₀ s v) _

/-- `movePivot` is injective. -/
theorem movePivot_injective {h₀ h₁ : Fin m} {s : ZMod p} :
    Function.Injective (movePivot h₀ h₁ s) := by
  intro v v' h
  have hw : shareWith h₀ s v = shareWith h₀ s v' := by
    rw [← shareWith_movePivot h₀ h₁, h, shareWith_movePivot]
  have hc : v h₀ = v' h₀ := by
    simpa [movePivot, hw] using congrFun h h₁
  funext i
  by_cases hi : i = h₀
  · subst hi
    exact hc
  · simpa [shareWith_of_ne hi] using congrFun hw i

/-- `movePivot` on every constrained sharing of a triple. -/
@[expose] def moveTriple (h₀ h₁ : Fin m) (alpha : ZMod p) (t : TripleRand p m) :
    TripleRand p m :=
  ⟨t.aVal, t.bVal, movePivot h₀ h₁ ((∑ i, t.aVal i) * ∑ i, t.bVal i) t.cVal,
    movePivot h₀ h₁ (alpha * ∑ i, t.aVal i) t.aMac, movePivot h₀ h₁ (alpha * ∑ i, t.bVal i) t.bMac,
    movePivot h₀ h₁ (alpha * ((∑ i, t.aVal i) * ∑ i, t.bVal i)) t.cMac⟩

/-- `movePivot` on every constrained sharing of the offline randomness. -/
@[expose] def movePrep (h₀ h₁ : Fin m) (x : Fin nIn → ZMod p) (alpha : ZMod p)
    (r : PrepRand p m nIn g) : PrepRand p m nIn g :=
  ⟨movePivot h₀ h₁ alpha r.alphaRand, fun j => movePivot h₀ h₁ (x j) (r.inVal j),
    fun j => movePivot h₀ h₁ (alpha * x j) (r.inMac j), fun k => moveTriple h₀ h₁ alpha (r.tri k)⟩

/-- Moving the completing party from `h₀` to `h₁` preserves the offline data. -/
theorem offlineOf_movePrep (h₀ h₁ : Fin m) (x : Fin nIn → ZMod p) (alpha : ZMod p)
    (r : PrepRand p m nIn g) :
    offlineOf h₁ x alpha (movePrep h₀ h₁ x alpha r) = offlineOf h₀ x alpha r := by
  simp only [offlineOf, movePrep, moveTriple, mkTriple, mkInput, shareWith_movePivot]

theorem moveTriple_injective (h₀ h₁ : Fin m) (alpha : ZMod p) :
    Function.Injective (moveTriple (p := p) h₀ h₁ alpha) := by
  rintro ⟨a, b, c, am, bm, cm⟩ ⟨a', b', c', am', bm', cm'⟩ h
  simp only [moveTriple, TripleRand.mk.injEq] at h
  obtain ⟨rfl, rfl, hc, ham, hbm, hcm⟩ := h
  rw [movePivot_injective hc, movePivot_injective ham, movePivot_injective hbm,
    movePivot_injective hcm]

/-- `movePrep` is a bijection of the offline randomness. -/
theorem movePrep_bijective [NeZero p] (h₀ h₁ : Fin m) (x : Fin nIn → ZMod p) (alpha : ZMod p) :
    Function.Bijective (movePrep (g := g) h₀ h₁ x alpha) := by
  refine Finite.injective_iff_bijective.mp ?_
  rintro ⟨a, iv, im, u⟩ ⟨a', iv', im', u'⟩ h
  simp only [movePrep, PrepRand.mk.injEq] at h
  obtain ⟨ha, hiv, him, hu⟩ := h
  rw [movePivot_injective ha, funext fun j => movePivot_injective (congrFun hiv j),
    funext fun j => movePivot_injective (congrFun him j),
    funext fun k => moveTriple_injective h₀ h₁ alpha (congrFun hu k)]

/-- The real view does not depend on which party completes the constrained sharings. -/
theorem eval_spdzOnlineRealView_pivot [NeZero p] (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (x : Fin nIn → ZMod p) (I : Finset (Fin m)) (adv : SPDZActiveAdversary p C.size nOut)
    (h₀ h₁ : Fin m) :
    ProbComp.eval (spdzOnlineRealView C x I adv h₀) =
      ProbComp.eval (spdzOnlineRealView C x I adv h₁) := by
  have key : ∀ alpha, ((PMF.uniformOfFintype (PrepRand p m nIn C.size)).bind fun r =>
      (PMF.uniformOfFintype (Fin (2 * C.size + nOut) → ZMod p)).bind fun e =>
        PMF.pure (realViewOf C I (offlineOf h₀ x alpha r) adv e)) =
      (PMF.uniformOfFintype (PrepRand p m nIn C.size)).bind fun r =>
        (PMF.uniformOfFintype (Fin (2 * C.size + nOut) → ZMod p)).bind fun e =>
          PMF.pure (realViewOf C I (offlineOf h₁ x alpha r) adv e) := fun alpha => by
    rw [← uniform_bind_comp_of_bijective (movePrep_bijective h₀ h₁ x alpha)
      (fun r => (PMF.uniformOfFintype (Fin (2 * C.size + nOut) → ZMod p)).bind fun e =>
        PMF.pure (realViewOf C I (offlineOf h₁ x alpha r) adv e))]
    simp only [offlineOf_movePrep]
  simp only [spdzOnlineRealView, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    key]

end Pivot

/-! ### Simulation with abort -/

/-- A law and its image under `f` are within the `μ`-probability that `f` moves a point. -/
theorem closeTo_map_of_toOuterMeasure_ne_le {α : Type*} (μ : PMF α) (f : α → α) {ε : ℝ≥0∞}
    (h : μ.toOuterMeasure {a | f a ≠ a} ≤ ε) : CloseTo μ (μ.map f) ε := by
  intro A
  rw [PMF.toOuterMeasure_map_apply]
  calc μ.toOuterMeasure A ≤ μ.toOuterMeasure (f ⁻¹' A ∪ {a | f a ≠ a}) :=
        MeasureTheory.measure_mono fun a ha => by
          by_cases hfa : f a = a
          · exact Or.inl (by simpa [Set.mem_preimage, hfa] using ha)
          · exact Or.inr hfa
    _ ≤ μ.toOuterMeasure (f ⁻¹' A) + μ.toOuterMeasure {a | f a ≠ a} :=
        MeasureTheory.measure_union_le _ _
    _ ≤ μ.toOuterMeasure (f ⁻¹' A) + ε := add_le_add le_rfl h

section Simulation

variable {p m nIn nOut : ℕ}

/-- Replace the outcome of a view by an abort. -/
@[expose] def SPDZView.abort {g : ℕ} (v : SPDZView p m nIn g nOut) : SPDZView p m nIn g nOut :=
  { v with outcome := none }

/-- The change of variables `shear` on the full offline randomness. -/
@[expose] def shearPrep (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p)
    (h₀ : Fin m) (alpha : ZMod p) (adv : SPDZActiveAdversary p C.size nOut)
    (r : PrepRand p m nIn C.size) : PrepRand p m nIn C.size :=
  ⟨r.alphaRand, r.inVal, r.inMac,
    shear h₀ alpha C.program (offlineOf h₀ x alpha r).inShares adv.mulErr r.tri⟩

/-- `shearPrep` is a bijection of the offline randomness. -/
theorem shearPrep_bijective [NeZero p] (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (x : Fin nIn → ZMod p) (h₀ : Fin m) (alpha : ZMod p)
    (adv : SPDZActiveAdversary p C.size nOut) :
    Function.Bijective (shearPrep C x h₀ alpha adv) := by
  refine Finite.injective_iff_bijective.mp ?_
  rintro ⟨a, iv, im, u⟩ ⟨a', iv', im', u'⟩ h
  simp only [shearPrep, PrepRand.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  rw [shear_injective h₀ alpha C.program (offlineOf h₀ x alpha ⟨a, iv, im, u⟩).inShares
    adv.mulErr h]

theorem partyPrepRaw_shearPrep_of_ne (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (x : Fin nIn → ZMod p) {h₀ i : Fin m} (hi : i ≠ h₀) (alpha : ZMod p)
    (adv : SPDZActiveAdversary p C.size nOut) (r : PrepRand p m nIn C.size) :
    partyPrepRaw (shearPrep C x h₀ alpha adv r) i = partyPrepRaw r i := by
  ext k <;> simp only [partyPrepRaw, shearPrep, shear] <;> split_ifs <;>
    simp [setPad, Function.update_of_ne hi]

/-- Pointwise change of variables: away from its outcome, the real view on randomness `r` is the
simulated view on the sheared randomness `shearPrep r`. -/
theorem realViewOf_eq_simViewOf_shearPrep (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (x : Fin nIn → ZMod p) {I : Finset (Fin m)} {h₀ : Fin m} (hh₀ : h₀ ∉ I)
    (adv : SPDZActiveAdversary p C.size nOut) (y : Fin nOut → ZMod p) (alpha : ZMod p)
    (r : PrepRand p m nIn C.size) (e : Fin (2 * C.size + nOut) → ZMod p) :
    realViewOf C I (offlineOf h₀ x alpha r) adv e =
      { simViewOf C I h₀ adv y (shearPrep C x h₀ alpha adv r) e with
        outcome := spdzOnlineOutcome C (offlineOf h₀ x alpha r) adv e } := by
  simp only [realViewOf, simViewOf]
  congr 1
  · funext i
    split_ifs with hi
    · have hne : i ≠ h₀ := fun h => hh₀ (h ▸ hi)
      rw [partyPrepOf_offlineOf_of_ne hne, partyPrepRaw_shearPrep_of_ne C x hne]
    · rfl
  · funext k
    by_cases hk : opIsMul (C.program.lines k).op
    · simp only [hk, ite_true, shearPrep, shear, setPad, Function.update_self, GateRecord.opened,
        evalCircuitOnline]
      rfl
    · have h0 := opened_evalGates_of_not_mul C.program (offlineOf h₀ x alpha r).inShares
        (offlineOf h₀ x alpha r).triples adv.mulErr k (by simpa using hk)
      simp only [hk, Bool.false_eq_true, ite_false, evalCircuitOnline]
      simpa [GateRecord.opened] using h0

/-- Without opening errors, the real outcome delivers `C.eval x` iff the residual shift is `0`. -/
theorem spdzOnlineOutcome_eq_of_advOpeningErrors_eq_zero
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p) (h₀ : Fin m)
    (adv : SPDZActiveAdversary p C.size nOut) (herr : advOpeningErrors C adv = 0)
    (alpha : ZMod p) (r : PrepRand p m nIn C.size) (e : Fin (2 * C.size + nOut) → ZMod p) :
    spdzOnlineOutcome C (offlineOf h₀ x alpha r) adv e =
      if advOpeningErrors C adv = 0 ∧ adv.deltaShift e = 0 then
        some (C.eval (arithInterpretation (ZMod p)) x) else none := by
  have : NeZero m := NeZero.of_pos (Fin.pos h₀)
  have hiff : (spdzOnlineOutcome C (offlineOf h₀ x alpha r) adv e).isSome ↔
      adv.deltaShift e = 0 := by
    rw [isSome_spdzOnlineOutcome_iff, herr]
    simp [linearCombAddHom_apply, eq_comm]
  by_cases hδ : adv.deltaShift e = 0
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hiff.2 hδ)
    rw [hy, eq_circuitEval_of_spdzOnlineOutcome_eq_some C _ adv e x
      (secret_inShares_offlineOf h₀ x alpha r) herr hy]
    simp [herr, hδ]
  · rw [Option.not_isSome_iff_eq_none.mp fun h => hδ (hiff.1 h)]
    simp [hδ]

/-- The outcome marginal of the real view is the real game. -/
theorem eval_spdzOnlineRealView_map_outcome [NeZero p]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p) (I : Finset (Fin m))
    (adv : SPDZActiveAdversary p C.size nOut) (h₀ : Fin m) :
    (ProbComp.eval (spdzOnlineRealView C x I adv h₀)).map SPDZView.outcome =
      ProbComp.eval (spdzOnlineRealGame C x adv h₀) := by
  simp [spdzOnlineRealView, spdzOnlineRealGame, PMF.map_bind, PMF.map_comp, Function.comp_def,
    realViewOf]

/-- **Perfect simulation without errors.** If the adversary introduces no opening error, the real
view and the ideal view with abort are identically distributed. -/
theorem eval_spdzOnlineRealView_eq_of_advOpeningErrors_eq_zero [NeZero p]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p) {I : Finset (Fin m)}
    {h₀ : Fin m} (hh₀ : h₀ ∉ I) (adv : SPDZActiveAdversary p C.size nOut)
    (herr : advOpeningErrors C adv = 0) :
    ProbComp.eval (spdzOnlineRealView C x I adv h₀) =
      ProbComp.eval (spdzOnlineIdealWithAbort C x I adv h₀) := by
  have hview : ∀ alpha r e, realViewOf C I (offlineOf h₀ x alpha r) adv e =
      simViewOf C I h₀ adv (C.eval (arithInterpretation (ZMod p)) x)
        (shearPrep C x h₀ alpha adv r) e := fun alpha r e => by
    rw [realViewOf_eq_simViewOf_shearPrep C x hh₀ adv (C.eval (arithInterpretation (ZMod p)) x),
      spdzOnlineOutcome_eq_of_advOpeningErrors_eq_zero C x h₀ adv herr]
    rfl
  have key : ∀ alpha, ((PMF.uniformOfFintype (PrepRand p m nIn C.size)).bind fun r =>
      (PMF.uniformOfFintype (Fin (2 * C.size + nOut) → ZMod p)).bind fun e =>
        PMF.pure (simViewOf C I h₀ adv (C.eval (arithInterpretation (ZMod p)) x)
          (shearPrep C x h₀ alpha adv r) e)) =
      (PMF.uniformOfFintype (PrepRand p m nIn C.size)).bind fun r =>
        (PMF.uniformOfFintype (Fin (2 * C.size + nOut) → ZMod p)).bind fun e =>
          PMF.pure (simViewOf C I h₀ adv (C.eval (arithInterpretation (ZMod p)) x) r e) :=
    fun alpha => uniform_bind_comp_of_bijective (shearPrep_bijective C x h₀ alpha adv)
      (fun r => (PMF.uniformOfFintype (Fin (2 * C.size + nOut) → ZMod p)).bind fun e =>
        PMF.pure (simViewOf C I h₀ adv (C.eval (arithInterpretation (ZMod p)) x) r e))
  simp only [spdzOnlineRealView, spdzOnlineIdealWithAbort, spdzOnlineSim, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, hview, key, PMF.bind_const]

/-- With an opening error, the ideal view with abort is the real view with its outcome replaced
by an abort. -/
theorem eval_spdzOnlineIdealWithAbort_eq_map_abort [NeZero p]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p) {I : Finset (Fin m)}
    {h₀ : Fin m} (hh₀ : h₀ ∉ I) (adv : SPDZActiveAdversary p C.size nOut)
    (herr : advOpeningErrors C adv ≠ 0) :
    ProbComp.eval (spdzOnlineIdealWithAbort C x I adv h₀) =
      (ProbComp.eval (spdzOnlineRealView C x I adv h₀)).map SPDZView.abort := by
  have hview : ∀ alpha r e, (realViewOf C I (offlineOf h₀ x alpha r) adv e).abort =
      simViewOf C I h₀ adv (C.eval (arithInterpretation (ZMod p)) x)
        (shearPrep C x h₀ alpha adv r) e := fun alpha r e => by
    rw [realViewOf_eq_simViewOf_shearPrep C x hh₀ adv (C.eval (arithInterpretation (ZMod p)) x)]
    simp [SPDZView.abort, simViewOf, herr]
  have key : ∀ alpha, ((PMF.uniformOfFintype (PrepRand p m nIn C.size)).bind fun r =>
      (PMF.uniformOfFintype (Fin (2 * C.size + nOut) → ZMod p)).bind fun e =>
        PMF.pure (simViewOf C I h₀ adv (C.eval (arithInterpretation (ZMod p)) x)
          (shearPrep C x h₀ alpha adv r) e)) =
      (PMF.uniformOfFintype (PrepRand p m nIn C.size)).bind fun r =>
        (PMF.uniformOfFintype (Fin (2 * C.size + nOut) → ZMod p)).bind fun e =>
          PMF.pure (simViewOf C I h₀ adv (C.eval (arithInterpretation (ZMod p)) x) r e) :=
    fun alpha => uniform_bind_comp_of_bijective (shearPrep_bijective C x h₀ alpha adv)
      (fun r => (PMF.uniformOfFintype (Fin (2 * C.size + nOut) → ZMod p)).bind fun e =>
        PMF.pure (simViewOf C I h₀ adv (C.eval (arithInterpretation (ZMod p)) x) r e))
  simp only [spdzOnlineRealView, spdzOnlineIdealWithAbort, spdzOnlineSim, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, hview, key,
    PMF.bind_const]

/-- **Ideal-world simulation with abort (dishonest majority).** For every prime `p`, circuit `C`,
inputs `x`, corrupt coalition `I` missing some honest party `h₀ ∉ I` (so `|I| = m - 1` is
allowed), active additive-error adversary `adv`, and any completing party `π` of the real
preprocessing, the adversary's real view is within statistical distance `2 / p` of the ideal
world with abort run by the simulator. -/
theorem spdzOnline_closeTo_idealWithAbort [Fact (Nat.Prime p)]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p) {I : Finset (Fin m)}
    (π : Fin m) {h₀ : Fin m} (hh₀ : h₀ ∉ I) (adv : SPDZActiveAdversary p C.size nOut) :
    CloseTo (ProbComp.eval (spdzOnlineRealView C x I adv π))
      (ProbComp.eval (spdzOnlineIdealWithAbort C x I adv h₀)) (2 / (p : ℝ≥0∞)) := by
  rw [eval_spdzOnlineRealView_pivot C x I adv π h₀]
  by_cases herr : advOpeningErrors C adv = 0
  · rw [eval_spdzOnlineRealView_eq_of_advOpeningErrors_eq_zero C x hh₀ adv herr]
    exact (CloseTo.refl _).mono zero_le
  · rw [eval_spdzOnlineIdealWithAbort_eq_map_abort C x hh₀ adv herr]
    refine closeTo_map_of_toOuterMeasure_ne_le _ _ ?_
    have hset : {v : SPDZView p m nIn C.size nOut | v.abort ≠ v} =
        SPDZView.outcome ⁻¹' {o | o.isSome} := by
      ext ⟨c, o, w, out⟩
      simp only [SPDZView.abort, Set.mem_ofPred_eq, Set.mem_preimage, ne_eq, SPDZView.mk.injEq,
        true_and]
      cases out <;> simp
    rw [hset, ← PMF.toOuterMeasure_map_apply, eval_spdzOnlineRealView_map_outcome]
    have : NeZero m := NeZero.of_pos (Fin.pos h₀)
    exact toOuterMeasure_spdzOnlineRealGame_le C x adv h₀ _ fun alpha r e h =>
      ⟨herr, (isSome_spdzOnlineOutcome_iff C _ adv e).1 h⟩

/-- `spdzOnline_closeTo_idealWithAbort` for any proper coalition `I ≠ Finset.univ`: some honest
party `h₀ ∉ I` drives a simulator whose ideal world with abort is `2 / p`-close to the real
view. -/
theorem spdzOnline_closeTo_idealWithAbort_of_ne_univ [Fact (Nat.Prime p)]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p) {I : Finset (Fin m)}
    (hI : I ≠ Finset.univ) (π : Fin m) (adv : SPDZActiveAdversary p C.size nOut) :
    ∃ h₀ : Fin m, h₀ ∉ I ∧
      CloseTo (ProbComp.eval (spdzOnlineRealView C x I adv π))
        (ProbComp.eval (spdzOnlineIdealWithAbort C x I adv h₀)) (2 / (p : ℝ≥0∞)) := by
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ ∉ I := by
    by_contra h
    exact hI (Finset.eq_univ_of_forall fun a => not_not.mp fun ha => h ⟨a, ha⟩)
  exact ⟨h₀, hh₀, spdzOnline_closeTo_idealWithAbort C x π hh₀ adv⟩

end Simulation

/-! ### Concrete non-vacuity witness -/

/-- The arithmetic circuit `(x₀ + x₁) * x₂` over `ZMod 11`. -/
private def mulAddCircuit : Circuit (arithSignature (ZMod 11)) 3 1 where
  program := (Program.empty.gate ⟨ArithOp.add, ![Wire.input 0, Wire.input 1]⟩).gate
    ⟨ArithOp.mul, ![Wire.gate 0, Wire.input 2]⟩
  outputs := ![Wire.gate 1]

/-- The adversary adding `Δd = 1` to the opening `d` of the multiplication gate. -/
private def tamperAdv : SPDZActiveAdversary 11 mulAddCircuit.size 1 :=
  ⟨fun _ => (1, 0), 0, 0⟩

/-- Three parties over `ZMod 11` with a dishonest majority `I = {0, 1}` (only party `2` honest)
evaluating `(x₀ + x₁) * x₂` on `(1, 2, 3)`: the honest execution outputs `9` with probability
`1`; the active tampering `Δd = 1` is a genuine opening error, yields a wrong output with
probability at most `2 / 11`, and the real view is `2 / 11`-close (`2 / 11 < 1`) to the ideal
world with abort. -/
example :
    mulAddCircuit.eval (arithInterpretation (ZMod 11)) ![1, 2, 3] = ![9] ∧
    ProbComp.eval (spdzOnlineRealGame mulAddCircuit ![1, 2, 3]
      (SPDZActiveAdversary.honest 11 mulAddCircuit.size 1) (2 : Fin 3)) = PMF.pure (some ![9]) ∧
    advOpeningErrors mulAddCircuit tamperAdv ≠ 0 ∧
    (ProbComp.eval
      (spdzOnlineRealGame mulAddCircuit ![1, 2, 3] tamperAdv (2 : Fin 3))).toOuterMeasure
      {o | ∃ y, o = some y ∧ y ≠ ![9]} ≤ 2 / 11 ∧
    CloseTo
      (ProbComp.eval (spdzOnlineRealView mulAddCircuit ![1, 2, 3] {0, 1} tamperAdv (0 : Fin 3)))
      (ProbComp.eval
        (spdzOnlineIdealWithAbort mulAddCircuit ![1, 2, 3] {0, 1} tamperAdv (2 : Fin 3)))
      (2 / 11) ∧
    (2 / 11 : ℝ≥0∞) < 1 := by
  have heval : mulAddCircuit.eval (arithInterpretation (ZMod 11)) ![1, 2, 3] = ![9] := by
    decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨heval, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← heval]
    exact evalCircuitOnline_honest_accepts _ _ _
  · intro h
    have h1 := ((advOpeningErrors_eq_zero_iff _ _).1 h).1 ⟨1, by decide⟩
    have hop : opIsMul (mulAddCircuit.program.lines ⟨1, by decide⟩).op = true := by decide
    simp only [effErr, hop, ↓reduceIte] at h1
    exact absurd (congrArg Prod.fst h1) (by decide)
  · have h := spdzOnline_cheat_prob_le mulAddCircuit ![1, 2, 3] tamperAdv (2 : Fin 3)
    rwa [heval, Nat.cast_ofNat] at h
  · have h := spdzOnline_closeTo_idealWithAbort mulAddCircuit ![1, 2, 3] (I := {0, 1}) 0
      (h₀ := 2) (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) tamperAdv
    rwa [Nat.cast_ofNat] at h
  · rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]
    norm_num

end PaperLib.InformationTheory.Cryptography.MultipartyComputation.SPDZOnline
