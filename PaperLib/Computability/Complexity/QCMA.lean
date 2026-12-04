module

public import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
public import CslibFrontier.Computability.Complexity.Classes.BQP.ConstantGap
public import CslibFrontier.Computability.Complexity.Classes.BQP.PhaseGates
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.QMA
public import CslibFrontier.Computability.Complexity.Classes.QMA.NP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import CslibFrontier.Foundations.Data.List.OfFnGetD
import Mathlib.Data.List.GetD

/-!
# Quantum Classical Merlin–Arthur (`QCMA`)

`QCMA` (also known as `MQA`, [Aharonov, Naveh][AharonovNaveh2002];
[Watrous][Watrous2008], Section V.3) is the classical-witness restriction of `QMA`: a
polynomial-time uniform family of quantum verifiers (`Cslib.Quantum.UniformVerifierFamily`) receives
a classical bitstring witness `|z⟩` (`z : Fin (V.witnessLength |x|) → Bool`) in addition to the
encoded instance `x` and `|0⟩`-initialized ancilla qubits, under standard Lean axioms.

## Main definitions

* `PaperLib.Complexity.thresholdVerifier`, `PaperLib.Complexity.amplifyVerifier`: witness-preserving
  threshold majority vote and strong error reduction for `UniformVerifierFamily`.
* `PaperLib.Complexity.UniformPhaseVerifierFamily`,
  `PaperLib.Complexity.UniformPhaseVerifierFamily.realify`: uniform quantum verifiers over the
  extended phase-gate set `{H, NOT, CNOT, Toffoli, S, CS}` and their exact real simulation.
* `PaperLib.Complexity.decohereVerifier`: CNOT witness-decoherence transformation turning any
  verifier into one whose acceptance probability on an arbitrary quantum state `ψ` is the
  computational-basis mixture `∑ z, ‖ψ_z‖² V.acceptProb x |z⟩`.
* `PaperLib.Complexity.IsQCMAVerifier`, `PaperLib.Complexity.PromiseQCMA`,
  `PaperLib.Complexity.QCMA`: `QCMA` verifier predicate, promise class `PromiseQCMA c s enc`, and
  decision class `QCMA enc`.
* `PaperLib.Complexity.PromiseQCMAHard`, `PaperLib.Complexity.PromiseQCMAComplete`:
  `QCMA`-hardness and `QCMA`-completeness for promise problems under polynomial-time many-one
  reductions.

## Main results

* `PaperLib.Complexity.PromiseNP_subset_PromiseQCMA`, `PaperLib.Complexity.NP_subset_QCMA`,
  `PaperLib.Complexity.BQP_subset_QCMA`: `PromiseNP ⊆ PromiseQCMA(1, 0)`, `NP ⊆ QCMA`, and
  `BQP ⊆ QCMA`.
* `PaperLib.Complexity.PromiseQCMA_subset_PromiseQMA`, `PaperLib.Complexity.QCMA_subset_QMA`:
  `PromiseQCMA(c, s) ⊆ PromiseQMA(c, s)` and `QCMA ⊆ QMA` via witness decoherence.
* `PaperLib.Complexity.PromiseQCMA_subset_errorExponent`,
  `PaperLib.Complexity.mem_QCMA_iff_forall_errorExponent`: strong error reduction to
  `(1 - 2^{-q(n)}, 2^{-q(n)})` without increasing witness length.
* `PaperLib.Complexity.PromiseQCMA_norm_eq_PromiseQCMA`: equivalence between norm thresholds
  `(2 / 3, 1 / 3)` (probability `(4 / 9, 1 / 9)`) and probability thresholds `(2 / 3, 1 / 3)`.
* `PaperLib.Complexity.mem_PromiseQCMA_of_rational_gap`: Hoeffding amplification from any
  polynomial-time rational inverse-polynomial gap `(u(n)/D(n), v(n)/D(n))` (`v(n) + 1 ≤ u(n)`).

## References

* D. Aharonov and T. Naveh, *Quantum NP — a survey*, arXiv:quant-ph/0210077, 2002.
* J. Watrous, *Quantum Computational Complexity*, Encyclopedia of Complexity and Systems Science,
  Springer, 2009, doi:10.1007/978-0-387-30440-3_428.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4.
-/

public section

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset

namespace PaperLib.Complexity

section ThresholdAndPhase

/-- **Witness-preserving threshold vote of a quantum verifier**: on inputs of length `n`, runs
`k(n)` independent copies of `V`'s circuit on the shared classical input `x` and classical basis
witness `z` (copied via CNOTs), accepting when strictly more than `t(n)` copies accept. -/
@[expose]
def thresholdVerifier (V : UniformVerifierFamily) (k t : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) : UniformVerifierFamily where
  width n := Amplify.width (V.width n) (k n) (t n)
  gates n := Amplify.codes (n + V.witnessLength n) (V.width n) (k n) (t n) (V.gates n)
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    simp only [Amplify.width, Amplify.base]
    fun_prop
  computableInPolyTime_gates := by
    have hw := V.computableInPolyTime_witnessLength
    exact Amplify.computableInPolyTime_codes (by fun_prop) V.computableInPolyTime_width hk ht
      V.computableInPolyTime_gates
  le_width n := by
    have := V.add_witnessLength_le n
    have : V.width n ≤ Amplify.base (V.width n) (k n) := Amplify.le_base
    have := Amplify.base_lt_width (w := V.width n) (k := k n) (t := t n)
    omega
  width_pos _ := Nat.lt_of_le_of_lt (Nat.zero_le _) Amplify.base_lt_width
  wellFormed n g hg := by
    have hw := V.width_pos n
    rcases List.mem_append.mp hg with hg | hg
    · exact (Amplify.isClassical_copyCodes (V.add_witnessLength_le n) hw g hg).2
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hg
      exact (V.wellFormed n g hg').shift (Amplify.block_le_width (List.mem_range.mp hj))
    · exact (Amplify.isClassical_counter_swap hw g hg).2
  witnessLength := V.witnessLength
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  add_witnessLength_le n := by
    have := V.add_witnessLength_le n
    have : V.width n ≤ Amplify.base (V.width n) (k n) := Amplify.le_base
    have := Amplify.base_lt_width (w := V.width n) (k := k n) (t := t n)
    omega

/-- Acceptance probability of `thresholdVerifier` on a classical basis witness `|z⟩`. -/
theorem acceptProb_thresholdVerifier_ket (V : UniformVerifierFamily) {k t : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) :
    (thresholdVerifier V k t hk ht).acceptProb x (ket z) =
      ∑ b : Fin (k x.length) → Bool with t x.length < (univ.filter fun j ↦ b j = true).card,
        ∏ j, if b j then V.acceptProb x (ket z) else 1 - V.acceptProb x (ket z) :=
  ((thresholdVerifier V k t hk ht).acceptProb_ket x z).trans <| by
    rw [V.acceptProb_ket]
    exact acceptProb_threshold_codes (V.width_pos x.length) (V.add_witnessLength_le x.length)
      (V.wellFormed x.length) (x ++ List.ofFn z) (by simp)

/-- Binomial-tail expansion of `thresholdVerifier` on a classical basis witness `|z⟩`. -/
theorem acceptProb_thresholdVerifier_ket_eq_sum_choose (V : UniformVerifierFamily) {k t : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) :
    (thresholdVerifier V k t hk ht).acceptProb x (ket z) =
      ∑ j ∈ range (k x.length + 1) with t x.length < j,
        ((k x.length).choose j : ℝ) * V.acceptProb x (ket z) ^ j *
          (1 - V.acceptProb x (ket z)) ^ (k x.length - j) := by
  have h := BitString.bernoulliAverage_lt_weight (ι := Fin (k x.length))
    (V.acceptProb x (ket z)) (t x.length)
  rw [Fintype.card_fin] at h
  rw [← h, acceptProb_thresholdVerifier_ket, BitString.bernoulliAverage, sum_filter]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [BitString.bernoulliWeight, BitString.weight, mul_ite, mul_one, mul_zero]

private lemma acceptProb_ket_le_one (V : UniformVerifierFamily) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) : V.acceptProb x (ket z) ≤ 1 :=
  (V.acceptProb_le x (ket z)).trans_eq (by simp [norm_ket])

/-- Hoeffding upper bound for `thresholdVerifier` on a classical basis witness `|z⟩`. -/
theorem acceptProb_thresholdVerifier_ket_le_exp (V : UniformVerifierFamily) {k t : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (hkt : (k x.length : ℝ) * (V.acceptProb x (ket z) + δ) ≤ (t x.length : ℝ) + 1) :
    (thresholdVerifier V k t hk ht).acceptProb x (ket z) ≤
      Real.exp (-2 * (k x.length : ℝ) * δ ^ 2) := by
  set K := k x.length
  set p := V.acceptProb x (ket z)
  have hp0 := V.acceptProb_nonneg x (ket z)
  have hp1 := acceptProb_ket_le_one V x z
  have h1p := sub_nonneg.mpr hp1
  rw [acceptProb_thresholdVerifier_ket_eq_sum_choose]
  refine (sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ by positivity).trans
    ((sum_filter_le_sub_choose_mul_pow_le K hp0 hp1
      (mul_nonneg (Nat.cast_nonneg K) hδ)).trans_eq ?_)
  · rw [mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have : ((t x.length : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hj.2
    nlinarith
  · by_cases hK : (K : ℝ) = 0
    · simp [hK]
    · exact congrArg Real.exp (by field_simp)

/-- Hoeffding lower bound for `thresholdVerifier` on a classical basis witness `|z⟩`. -/
theorem one_sub_exp_le_acceptProb_thresholdVerifier_ket (V : UniformVerifierFamily) {k t : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (htk : (t x.length : ℝ) ≤ (k x.length : ℝ) * (V.acceptProb x (ket z) - δ)) :
    1 - Real.exp (-2 * (k x.length : ℝ) * δ ^ 2) ≤
      (thresholdVerifier V k t hk ht).acceptProb x (ket z) := by
  set K := k x.length
  set p := V.acceptProb x (ket z)
  have hp0 := V.acceptProb_nonneg x (ket z)
  have hp1 := acceptProb_ket_le_one V x z
  have h1p := sub_nonneg.mpr hp1
  have hmono : (∑ j ∈ range (K + 1) with ¬ t x.length < j,
      (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j)) ≤ Real.exp (-2 * (K : ℝ) * δ ^ 2) := by
    refine (sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ by positivity).trans
      ((sum_filter_le_mul_sub_choose_mul_pow_le K hp0 hp1
        (mul_nonneg (Nat.cast_nonneg K) hδ)).trans_eq ?_)
    · rw [mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have : (j : ℝ) ≤ t x.length := by exact_mod_cast not_lt.mp hj.2
      nlinarith
    · by_cases hK : (K : ℝ) = 0
      · simp [hK]
      · exact congrArg Real.exp (by field_simp)
  have htotal := sum_filter_add_sum_filter_not (range (K + 1)) (fun j ↦ t x.length < j)
    fun j ↦ (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j)
  rw [sum_choose_mul_pow_eq_one] at htotal
  rw [acceptProb_thresholdVerifier_ket_eq_sum_choose]
  linarith

/-- **Strong `QCMA` amplification**: `2 r(n)` parallel runs on the same `witnessLength n` classical
witness, accepting on strict majority `> r(n)`. -/
@[expose]
def amplifyVerifier (V : UniformVerifierFamily) (r : ℕ → ℕ)
    (hr : ComputableInPolyTime r encUnary encUnary) : UniformVerifierFamily :=
  thresholdVerifier V (fun n ↦ 2 * r n) r (by fun_prop) hr

private lemma sum_bernoulli_one (p : ℝ) : ∑ c : Bool, (if c then p else 1 - p) = 1 := by
  simp

/-- Completeness of `amplifyVerifier`: `2 / 3 ≤ p` implies `1 - (8 / 9) ^ r(|x|) ≤ p_amp`. -/
theorem one_sub_le_acceptProb_amplifyVerifier_ket (V : UniformVerifierFamily) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) {x : List Bool}
    {z : Fin (V.witnessLength x.length) → Bool} (hz : 2 / 3 ≤ V.acceptProb x (ket z)) :
    1 - ((8 : ℝ) / 9) ^ r x.length ≤ (amplifyVerifier V r hr).acceptProb x (ket z) := by
  set p := V.acceptProb x (ket z)
  set R := r x.length
  have hp1 := acceptProb_ket_le_one V x z
  have hq : ∀ c : Bool, 0 ≤ if c then p else 1 - p := fun c ↦ by
    cases c <;> simp <;> linarith
  have hbad := sum_prod_le_of_card_filter_le (fun c : Bool ↦ if c then p else 1 - p) hq
    (sum_bernoulli_one p) {true} (by simpa using (by linarith : (2 : ℝ) ≤ 3 * p)) R
  simp only [mem_singleton] at hbad
  have htotal := (Fintype.sum_pow (fun c : Bool ↦ if c then p else 1 - p) (2 * R)).symm
  rw [sum_bernoulli_one, one_pow, ← sum_filter_add_sum_filter_not univ
    (fun b : Fin (2 * R) → Bool ↦ R < (univ.filter fun j ↦ b j = true).card)] at htotal
  simp only [not_lt] at htotal
  refine le_trans ?_ (acceptProb_thresholdVerifier_ket V (by fun_prop) hr x z).symm.le
  linarith

/-- Soundness of `amplifyVerifier`: `p ≤ 1 / 3` implies `p_amp ≤ (8 / 9) ^ r(|x|)`. -/
theorem acceptProb_amplifyVerifier_ket_le (V : UniformVerifierFamily) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) {x : List Bool}
    {z : Fin (V.witnessLength x.length) → Bool} (hz : V.acceptProb x (ket z) ≤ 1 / 3) :
    (amplifyVerifier V r hr).acceptProb x (ket z) ≤ ((8 : ℝ) / 9) ^ r x.length := by
  set p := V.acceptProb x (ket z)
  have hp0 := V.acceptProb_nonneg x (ket z)
  have hq : ∀ c : Bool, 0 ≤ if c then p else 1 - p := fun c ↦ by
    cases c <;> simp <;> linarith
  have hbad := sum_prod_le_of_card_filter_le (fun c : Bool ↦ if c then p else 1 - p) hq
    (sum_bernoulli_one p) {false} (by simpa using (by linarith : (2 : ℝ) ≤ 3 * (1 - p)))
    (r x.length)
  simp only [mem_singleton] at hbad
  refine (acceptProb_thresholdVerifier_ket V (by fun_prop) hr x z).le.trans ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun b hb ↦ ?_)
    fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hq _) hbad
  rw [mem_filter] at hb ⊢
  refine ⟨mem_univ _, ?_⟩
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r x.length))))
    (fun j ↦ b j = true)
  have he : (univ.filter fun j ↦ ¬b j = true) = univ.filter fun j ↦ b j = false := by
    ext j
    simp
  rw [he, card_univ, Fintype.card_fin] at hcard
  omega

/-- A polynomial-time uniform quantum verifier family over the extended phase-gate set
`{H, NOT, CNOT, Toffoli, S, CS}` (`Cslib.Quantum.PhaseGateCode`). -/
structure UniformPhaseVerifierFamily extends UniformPhaseCircuitFamily where
  /-- Number of classical witness bits on inputs of length `n`. -/
  witnessLength : ℕ → ℕ
  /-- Polynomial-time computability of `witnessLength`. -/
  computableInPolyTime_witnessLength : ComputableInPolyTime witnessLength encUnary encUnary
  /-- Input and witness fit within the circuit width. -/
  add_witnessLength_le : ∀ n, n + witnessLength n ≤ width n

namespace UniformPhaseVerifierFamily

/-- Acceptance probability of a phase-gate verifier on input `x` and classical witness `z`. -/
noncomputable def acceptProbKet (V : UniformPhaseVerifierFamily) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) : ℝ :=
  measureProb (Circuit.run (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
    (inputState (V.width x.length) (x ++ List.ofFn z))) (accepting (V.width x.length))

/-- Evaluation of `acceptProbKet` as the measurement probability of `accepting` after running
`Circuit.ofPhaseCodes`. -/
theorem acceptProbKet_eq_measureProb (V : UniformPhaseVerifierFamily) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) :
    V.acceptProbKet x z =
      measureProb (Circuit.eval (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
        (ket (inputState (V.width x.length) (x ++ List.ofFn z))))
        (accepting (V.width x.length)) := by
  unfold acceptProbKet
  rfl

/-- Exact real simulation of `UniformPhaseVerifierFamily` by a standard `UniformVerifierFamily`
over `{H, NOT, CNOT, Toffoli}` on one extra ancilla qubit. -/
@[expose]
def realify (V : UniformPhaseVerifierFamily) : UniformVerifierFamily where
  toUniformCircuitFamily := V.toUniformPhaseCircuitFamily.realify
  witnessLength := V.witnessLength
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  add_witnessLength_le n := Nat.le_succ_of_le (V.add_witnessLength_le n)

/-- `realify` preserves acceptance probabilities on every classical basis witness `|z⟩`. -/
@[simp]
theorem acceptProb_realify_ket (V : UniformPhaseVerifierFamily) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) :
    V.realify.acceptProb x (ket z) = V.acceptProbKet x z :=
  (V.realify.acceptProb_ket x z).trans <| by
    have hx : (x ++ List.ofFn z).length ≤ V.width x.length := by
      simpa using V.add_witnessLength_le x.length
    unfold Quantum.acceptProb accepting
    dsimp only [realify, UniformPhaseCircuitFamily.realify]
    rw [inputState_succ hx,
      (PhaseGateCode.realSimulates_toRealCodes (V.wellFormed x.length)).run_snoc_false,
      onesAt_succ (by simpa using V.width_pos x.length), measureProb_realEncode]
    rfl

end UniformPhaseVerifierFamily

end ThresholdAndPhase

section Decoherence

/-- CNOT gate codes copying the `p` witness qubits `n, …, n + p - 1` onto fresh ancilla qubits
`w, …, w + p - 1`, measuring the witness in the computational basis before running `V`. -/
@[expose]
def decohereCodes (n w p : ℕ) : List GateCode :=
  (List.range p).map fun j ↦ (false, w + j, [n + j])

/-- Length of `decohereCodes n w p` equals `p`. -/
@[simp]
theorem decohereCodes_length (n w p : ℕ) : (decohereCodes n w p).length = p := by
  simp [decohereCodes]

private lemma mem_decohereCodes {n w p : ℕ} {g : GateCode} :
    g ∈ decohereCodes n w p ↔ ∃ j < p, g = (false, w + j, [n + j]) := by
  simp only [decohereCodes, List.mem_map, List.mem_range, @eq_comm GateCode _ g]

private lemma isClassical_decohereCodes {n w p : ℕ} (hnw : n + p ≤ w) :
    GateCode.IsClassical (w + p) (decohereCodes n w p) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := mem_decohereCodes.mp hg
  exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

private lemma nodup_decohereCodes (n w p : ℕ) :
    ((decohereCodes n w p).map GateCode.target).Nodup := by
  rw [decohereCodes, List.map_map]
  exact (List.nodup_range).map fun i j h ↦ by dsimp at h; omega

private lemma readBit_classicalRun_decohereCodes {n w p : ℕ} (hnw : n + p ≤ w)
    (X : Fin (w + p) → Bool) (hzero : ∀ j < p, readBit X (w + j) = false) (q : ℕ) :
    readBit (GateCode.classicalRun (decohereCodes n w p) X) q =
      if q < w then readBit X q
      else if q < w + p then readBit X (n + (q - w))
      else false := by
  by_cases hqw : q < w
  · rw [ite_eq_left hqw]
    refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_) X
    obtain ⟨j, _, rfl⟩ := mem_decohereCodes.mp hg
    dsimp
    omega
  · rw [ite_eq_right hqw]
    by_cases hqwp : q < w + p
    · rw [ite_eq_left hqwp]
      have hj_lt : q - w < p := by omega
      have hmem := (mem_decohereCodes (n := n) (w := w) (p := p)).mpr ⟨q - w, hj_lt, rfl⟩
      have hrun := GateCode.readBit_classicalRun_of_mem (m := w + p)
        (fun g hg ↦ by obtain ⟨j, hj, rfl⟩ := mem_decohereCodes.mp hg; dsimp; omega)
        (nodup_decohereCodes n w p)
        (fun g hg g' hg' ↦ by
          obtain ⟨j, hj, rfl⟩ := mem_decohereCodes.mp hg
          obtain ⟨j', hj', rfl⟩ := mem_decohereCodes.mp hg'
          simp; omega)
        X hmem
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, show w + (q - w) = q by omega,
        show readBit X q = false by simpa [show w + (q - w) = q by omega] using hzero (q - w) hj_lt,
        Bool.false_xor] at hrun
      exact hrun
    · rw [ite_eq_right hqwp]
      exact readBit_of_le _ (by omega)

/-- **Witness-decohered quantum verifier**: copies the witness register onto `p(|x|)` fresh `|0⟩`
ancillas with CNOTs before executing `V`, forcing any entangled/superposed witness state `ψ` to
decohere into the classical basis distribution `‖ψ_z‖²`. -/
@[expose]
def decohereVerifier (V : UniformVerifierFamily) : UniformVerifierFamily where
  width n := V.width n + V.witnessLength n
  gates n := decohereCodes n (V.width n) (V.witnessLength n) ++ V.gates n
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    fun_prop
  computableInPolyTime_gates := by
    have hw := V.computableInPolyTime_width
    have hp := V.computableInPolyTime_witnessLength
    have hg := V.computableInPolyTime_gates
    have hdec : ComputableInPolyTime
        (fun n ↦ decohereCodes n (V.width n) (V.witnessLength n))
        encUnary (encList encGateCode) := by
      unfold decohereCodes
      fun_prop
    fun_prop
  le_width n := by have := V.le_width n; omega
  width_pos n := by have := V.width_pos n; omega
  wellFormed n g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_decohereCodes (V.add_witnessLength_le n) g hg).2
    · simpa using (V.wellFormed n g hg).shift (o := 0) (N := V.width n + V.witnessLength n)
        (by omega)
  witnessLength := V.witnessLength
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  add_witnessLength_le n := by have := V.add_witnessLength_le n; omega

/-- **Exact decoherence identity**: on ANY quantum state `ψ : Qubits (V.witnessLength |x|)`, the
acceptance probability of `decohereVerifier V` is the computational-basis mixture
`∑ z, ‖ψ.ofLp z‖ ^ 2 * V.acceptProb x (ket z)`. -/
theorem acceptProb_decohereVerifier (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    (decohereVerifier V).acceptProb x ψ =
      ∑ z : Fin (V.witnessLength x.length) → Bool, ‖ψ.ofLp z‖ ^ 2 * V.acceptProb x (ket z) := by
  let n := x.length
  let w := V.width n
  let p := V.witnessLength n
  let N := w + p
  have hnw : n + p ≤ w := V.add_witnessLength_le n
  have hw0 : 0 < w := V.width_pos n
  have hN0 : 0 < N := by omega
  have h0w : 0 + w ≤ N := by omega
  let e0 : Fin w ↪ Fin N := blockEmb 0 h0w
  let eWitN : Fin p ↪ Fin N := (decohereVerifier V).witnessQubits n
  have heWitN_val : ∀ j : Fin p, (eWitN j : ℕ) = j.val + n := fun j ↦
    blockEmb_apply_val n (by dsimp [N, w, p]; omega) j
  let C : Circuit w := Circuit.ofCodes w (V.gates n)
  have hofCodes_V : Circuit.ofCodes N (V.gates n) = C.mapWires e0 := by
    have h := Circuit.ofCodes_map_shift (N := N) h0w (V.wellFormed n)
    have hmap : (V.gates n).map (GateCode.shift 0) = V.gates n := by
      induction (V.gates n) with
      | nil => rfl
      | cons g gs ih => simp [GateCode.shift_zero, ih]
    rwa [hmap] at h
  let Xz : (Fin p → Bool) → (Fin N → Bool) := fun z ↦
    GateCode.classicalRun (decohereCodes n w p) (glue eWitN z (inputState N x))
  have hzero_glue : ∀ (z : Fin p → Bool),
      ∀ k < p, readBit (glue eWitN z (inputState N x)) (w + k) = false := fun z k hk ↦ by
    rw [readBit_of_lt _ (by omega), glue_of_not _ _ _ (fun i hi ↦ by
      have hv := congrArg Fin.val hi
      rw [heWitN_val] at hv
      dsimp only [n, w, p, N] at hv hnw hk
      omega), ← readBit_fin (inputState N x) ⟨w + k, by omega⟩]
    exact readBit_inputState_of_le (x := x) (m := N)
      (show x.length ≤ V.width x.length + k by
        have := V.add_witnessLength_le x.length; omega)
  have hXz_high : ∀ (z : Fin p → Bool) (j : Fin p), Xz z ⟨w + j.val, by omega⟩ = z j := by
    intro z j
    rw [← readBit_fin (Xz z) ⟨w + j.val, by omega⟩]
    change readBit (Xz z) (w + j.val) = z j
    rw [readBit_classicalRun_decohereCodes hnw _ (hzero_glue z),
      ite_eq_right (by omega), ite_eq_left (by omega),
      show w + j.val - w = j.val by omega, readBit_of_lt _ (by omega)]
    have hemb : (⟨n + j.val, by omega⟩ : Fin N) = eWitN j :=
      Fin.ext (by rw [heWitN_val]; dsimp; omega)
    rw [hemb, glue_apply_emb]
  have hXz_low : ∀ z : Fin p → Bool, Xz z ∘ e0 = inputState w (x ++ List.ofFn z) := by
    intro z
    funext i
    have he0_val : (e0 i : ℕ) = i.val := by simp [e0, blockEmb_apply_val]
    have hiw : (e0 i).val < w := by rw [he0_val]; exact i.isLt
    rw [Function.comp_apply, ← readBit_fin (Xz z) (e0 i),
      readBit_classicalRun_decohereCodes hnw _ (hzero_glue z), ite_eq_left hiw,
      he0_val, readBit_of_lt _ (by omega),
      ← readBit_of_lt (inputState w (x ++ List.ofFn z)) i.isLt,
      ← glue_blockEmb_inputState hnw x rfl z,
      readBit_of_lt _ i.isLt]
    by_cases hmem : n ≤ i.val ∧ i.val < n + p
    · let j : Fin p := ⟨i.val - n, by omega⟩
      have he1 : (⟨i.val, by omega⟩ : Fin N) = eWitN j :=
        Fin.ext (by rw [heWitN_val]; dsimp [j]; omega)
      have he2 : (⟨i.val, i.isLt⟩ : Fin w) = blockEmb n hnw j :=
        Fin.ext (by simp only [blockEmb_apply_val, j]; omega)
      rw [he1, glue_apply_emb, he2, glue_apply_emb]
    · rw [glue_of_not _ _ _ (fun j hj ↦ hmem (by
          have hv := congrArg Fin.val hj
          rw [heWitN_val] at hv; dsimp at hv; omega)),
        glue_of_not _ _ _ (fun j hj ↦ hmem (by
          have hv := congrArg Fin.val hj; simp only [blockEmb_apply_val] at hv; omega))]
      rfl
  change measureProb (Circuit.eval (Circuit.ofCodes N
      (decohereCodes n w p ++ V.gates n)) (embedState eWitN (inputState N x) ψ))
      (accepting N) = _
  rw [Circuit.ofCodes_append, Circuit.eval_append, embedState_eq_sum, map_sum, map_sum]
  have hstep1 : ∀ z : Fin p → Bool,
      Circuit.eval (Circuit.ofCodes N (decohereCodes n w p))
        (ψ.ofLp z • ket (glue eWitN z (inputState N x))) =
      ψ.ofLp z • ket (Xz z) := fun z ↦ by
    rw [map_smul, Circuit.eval_ofCodes_ket (isClassical_decohereCodes hnw)]
  simp_rw [hstep1, map_smul, hofCodes_V]
  rw [measureProb]
  let tailOf : (Fin N → Bool) → (Fin p → Bool) := fun Y j ↦ Y ⟨w + j.val, by omega⟩
  have hcoord : ∀ Y : Fin N → Bool,
      (∑ z : Fin p → Bool, ψ.ofLp z • (C.mapWires e0).eval (ket (Xz z))).ofLp Y =
        ψ.ofLp (tailOf Y) * ((C.mapWires e0).eval (ket (Xz (tailOf Y)))).ofLp Y := fun Y ↦ by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (tailOf Y)]
    · intro z _ hne
      have hnot : ¬ AgreeOff e0 Y (Xz z) := fun hagr ↦ hne <| funext fun j ↦ by
        have hj : ∀ i : Fin w, e0 i ≠ ⟨w + j.val, by omega⟩ := fun i h ↦ by
          have hv := congrArg Fin.val h; simp [e0, blockEmb_apply_val] at hv; omega
        exact (hXz_high z j).symm.trans (hagr ⟨w + j.val, by omega⟩ hj).symm
      rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, ite_eq_right hnot, mul_zero]
    · exact fun h ↦ absurd (mem_univ _) h
  have hnorm_sum : ∀ Y : Fin N → Bool,
      ‖(∑ z : Fin p → Bool, ψ.ofLp z • (C.mapWires e0).eval (ket (Xz z))).ofLp Y‖ ^ 2 =
        ∑ z : Fin p → Bool, ‖ψ.ofLp z‖ ^ 2 *
          ‖((C.mapWires e0).eval (ket (Xz z))).ofLp Y‖ ^ 2 := fun Y ↦ by
    rw [hcoord Y, norm_mul, mul_pow]
    symm
    rw [Finset.sum_eq_single (tailOf Y)]
    · intro z _ hne
      have hnot : ¬ AgreeOff e0 Y (Xz z) := fun hagr ↦ hne <| funext fun j ↦ by
        have hj : ∀ i : Fin w, e0 i ≠ ⟨w + j.val, by omega⟩ := fun i h ↦ by
          have hv := congrArg Fin.val h; simp [e0, blockEmb_apply_val] at hv; omega
        exact (hXz_high z j).symm.trans (hagr ⟨w + j.val, by omega⟩ hj).symm
      rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, ite_eq_right hnot, norm_zero]
      ring
    · exact fun h ↦ absurd (mem_univ _) h
  simp_rw [hnorm_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.univ_inter (accepting N), ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  have hterm : ∀ Y : Fin N → Bool,
      (if Y ∈ accepting N then ‖((C.mapWires e0).eval (ket (Xz z))).ofLp Y‖ ^ 2 else 0) =
      if AgreeOff e0 Y (Xz z) then
        (if Y ∘ e0 ∈ accepting w then
          ‖(C.eval (ket (inputState w (x ++ List.ofFn z)))).ofLp (Y ∘ e0)‖ ^ 2 else 0)
      else 0 := fun Y ↦ by
    have hacc : Y ∈ accepting N ↔ Y ∘ e0 ∈ accepting w := by
      rw [mem_accepting hN0, mem_accepting hw0]
      exact Iff.of_eq (congrArg (· =
        true) (congrArg Y (Fin.ext (by simp [e0, blockEmb_apply_val]))))
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, hXz_low z, ← Circuit.eval_ket_apply]
    by_cases hA : AgreeOff e0 Y (Xz z)
    · simp only [hA, ↓reduceIte, hacc]
    · simp [hA]
  simp_rw [hterm]
  rw [sum_agreeOff_comp e0 (Xz z) fun u ↦
      if u ∈ accepting w then ‖(C.eval (ket (inputState w (x ++ List.ofFn z)))).ofLp u‖ ^ 2 else 0,
    V.acceptProb_ket]
  unfold Quantum.acceptProb measureProb Circuit.run
  rw [← Finset.univ_inter (accepting w), ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  simp [C, w, n]

/-- On a classical basis witness `|z⟩`, `decohereVerifier V` accepts with the exact same
probability as `V`. -/
@[simp]
theorem acceptProb_decohereVerifier_ket (V : UniformVerifierFamily) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) :
    (decohereVerifier V).acceptProb x (ket z) = V.acceptProb x (ket z) :=
  (acceptProb_decohereVerifier V x (ket z)).trans <| by
    rw [Finset.sum_eq_single z]
    · simp [ket_apply]
    · intro z' _ hne
      simp [ket_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ z) h

end Decoherence

section QCMAClass

variable {α β : Type}

/-- **`QCMA` verifier predicate**: `V` decides promise problem `Q` with completeness `c` and
soundness `s` against classical basis witnesses `|z⟩`. -/
def IsQCMAVerifier (enc : α ↪ List Bool) (c s : ℕ → ℝ) (V : UniformVerifierFamily)
    (Q : PromiseProblem α) : Prop :=
  ∀ a, (a ∈ Q.yes → ∃ z : Fin (V.witnessLength (enc a).length) → Bool,
      c (enc a).length ≤ V.acceptProb (enc a) (ket z)) ∧
    (a ∈ Q.no → ∀ z : Fin (V.witnessLength (enc a).length) → Bool,
      V.acceptProb (enc a) (ket z) ≤ s (enc a).length)

/-- **`PromiseQCMA(c, s)`**: promise problems decided by a polynomial-time uniform quantum verifier
receiving a classical basis witness, with completeness `c` and soundness `s`. -/
def PromiseQCMA (c s : ℕ → ℝ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ V : UniformVerifierFamily, IsQCMAVerifier enc c s V Q}

/-- **`QCMA`**: decision problems in `PromiseQCMA(2 / 3, 1 / 3)`. -/
def QCMA (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) enc}

/-- **`PromiseQCMA`-hardness**: every promise problem in `PromiseQCMA(2 / 3, 1 / 3)` (over any
instance type and encoding) reduces in polynomial time to `Y`. -/
def PromiseQCMAHard (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  ∀ {γ : Type} (encC : γ ↪ List Bool) (Q : PromiseProblem γ),
    Q ∈ PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) encC →
      PromiseProblem.PolyTimeReducible encC encB Q Y

/-- **`PromiseQCMA`-completeness**: `Y ∈ PromiseQCMA(2 / 3, 1 / 3)` and `Y` is
`PromiseQCMA`-hard. -/
def PromiseQCMAComplete (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  Y ∈ PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) encB ∧ PromiseQCMAHard encB Y

/-- Characterization of `IsQCMAVerifier`. -/
theorem isQCMAVerifier_iff {enc : α ↪ List Bool} {c s : ℕ → ℝ} {V : UniformVerifierFamily}
    {Q : PromiseProblem α} :
    IsQCMAVerifier enc c s V Q ↔
      ∀ a, (a ∈ Q.yes → ∃ z : Fin (V.witnessLength (enc a).length) → Bool,
          c (enc a).length ≤ V.acceptProb (enc a) (ket z)) ∧
        (a ∈ Q.no → ∀ z : Fin (V.witnessLength (enc a).length) → Bool,
          V.acceptProb (enc a) (ket z) ≤ s (enc a).length) :=
  Iff.rfl

/-- Characterization of `PromiseQCMA` membership in terms of `IsQCMAVerifier`. -/
theorem mem_PromiseQCMA {enc : α ↪ List Bool} {c s : ℕ → ℝ} {Q : PromiseProblem α} :
    Q ∈ PromiseQCMA c s enc ↔ ∃ V : UniformVerifierFamily, IsQCMAVerifier enc c s V Q :=
  Iff.rfl

/-- Characterization of `PromiseQCMA` membership unfolded to classical basis witnesses. -/
theorem mem_PromiseQCMA_iff {enc : α ↪ List Bool} {c s : ℕ → ℝ} {Q : PromiseProblem α} :
    Q ∈ PromiseQCMA c s enc ↔ ∃ V : UniformVerifierFamily, ∀ a,
      (a ∈ Q.yes → ∃ z : Fin (V.witnessLength (enc a).length) → Bool,
        c (enc a).length ≤ V.acceptProb (enc a) (ket z)) ∧
      (a ∈ Q.no → ∀ z : Fin (V.witnessLength (enc a).length) → Bool,
        V.acceptProb (enc a) (ket z) ≤ s (enc a).length) :=
  Iff.rfl

/-- Relation between `QCMA` and `PromiseQCMA` via `PromiseProblem.ofSet`. -/
theorem mem_QCMA_iff_ofSet {enc : α ↪ List Bool} {A : Set α} :
    A ∈ QCMA enc ↔ PromiseProblem.ofSet A ∈ PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) enc :=
  Iff.rfl

/-- Characterization of `QCMA` membership on decision problems. -/
theorem mem_QCMA {enc : α ↪ List Bool} {A : Set α} :
    A ∈ QCMA enc ↔ ∃ V : UniformVerifierFamily, ∀ a,
      (a ∈ A → ∃ z : Fin (V.witnessLength (enc a).length) → Bool,
        2 / 3 ≤ V.acceptProb (enc a) (ket z)) ∧
      (a ∉ A → ∀ z : Fin (V.witnessLength (enc a).length) → Bool,
        V.acceptProb (enc a) (ket z) ≤ 1 / 3) :=
  Iff.rfl

/-- Characterization of `PromiseQCMAHard`. -/
theorem promiseQCMAHard_iff {encB : β ↪ List Bool} {Y : PromiseProblem β} :
    PromiseQCMAHard encB Y ↔
      ∀ {γ : Type} (encC : γ ↪ List Bool) (Q : PromiseProblem γ),
        Q ∈ PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) encC →
          PromiseProblem.PolyTimeReducible encC encB Q Y :=
  Iff.rfl

/-- Characterization of `PromiseQCMAComplete`. -/
theorem promiseQCMAComplete_iff {encB : β ↪ List Bool} {Y : PromiseProblem β} :
    PromiseQCMAComplete encB Y ↔
      Y ∈ PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) encB ∧ PromiseQCMAHard encB Y :=
  Iff.rfl

/-- Weakening completeness and soundness enlarges `PromiseQCMA`. -/
theorem PromiseQCMA_mono {enc : α ↪ List Bool} {c c' s s' : ℕ → ℝ}
    (hc : ∀ n, c' n ≤ c n) (hs : ∀ n, s n ≤ s' n) :
    PromiseQCMA c s enc ⊆ PromiseQCMA c' s' enc := by
  rintro Q ⟨V, hV⟩
  refine ⟨V, fun a ↦ ⟨fun ha ↦ ?_, fun ha z ↦ ((hV a).2 ha z).trans (hs _)⟩⟩
  obtain ⟨z, hz⟩ := (hV a).1 ha
  exact ⟨z, (hc _).trans hz⟩

/-- Any `UniformPhaseVerifierFamily` over `{H, NOT, CNOT, Toffoli, S, CS}` deciding `Q` on
classical basis witnesses `z` with completeness `c` and soundness `s` places `Q` in
`PromiseQCMA c s enc`. -/
theorem mem_PromiseQCMA_of_phaseVerifier {enc : α ↪ List Bool} {c s : ℕ → ℝ}
    {Q : PromiseProblem α} (V : UniformPhaseVerifierFamily)
    (hyes : ∀ a ∈ Q.yes, ∃ z : Fin (V.witnessLength (enc a).length) → Bool,
      c (enc a).length ≤ V.acceptProbKet (enc a) z)
    (hno : ∀ a ∈ Q.no, ∀ z : Fin (V.witnessLength (enc a).length) → Bool,
      V.acceptProbKet (enc a) z ≤ s (enc a).length) :
    Q ∈ PromiseQCMA c s enc := by
  refine ⟨V.realify, fun a ↦ ⟨fun ha ↦ ?_, fun ha z ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := hyes a ha
    exact ⟨z, hz.trans_eq (V.acceptProb_realify_ket (enc a) z).symm⟩
  · exact (V.acceptProb_realify_ket (enc a) z).le.trans (hno a ha z)

/-- **`BQP ⊆ QCMA`**: a `BQP` circuit family is a `QCMA` verifier reading `0` witness bits. -/
theorem BQP_subset_QCMA {enc : α ↪ List Bool} : BQP enc ⊆ QCMA enc := by
  rintro A ⟨F, hF⟩
  refine ⟨UniformVerifierFamily.ofCircuitFamily F, fun a ↦ ⟨fun ha ↦ ?_, fun ha z ↦ ?_⟩⟩
  · refine ⟨default, ?_⟩
    rw [UniformVerifierFamily.acceptProb_ofCircuitFamily, norm_ket, one_pow, one_mul]
    exact (hF a).1 ha
  · rw [UniformVerifierFamily.acceptProb_ofCircuitFamily, norm_ket, one_pow, one_mul]
    exact (hF a).2 ha

/-- **`PromiseNP ⊆ PromiseQCMA(1, 0)`**: classical polynomial-time verifiers embed into `QCMA` with
perfect completeness and zero soundness error. -/
theorem PromiseNP_subset_PromiseQCMA {enc : α ↪ List Bool} :
    PromiseNP enc ⊆ PromiseQCMA (fun _ ↦ 1) (fun _ ↦ 0) enc := by
  intro Q hQ
  obtain ⟨p, R, hR, hyes, hno⟩ := mem_PromiseNP_iff.mp hQ
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily hR
  have hket (a : α)
      (z : Fin ((UniformVerifierFamily.ofNP F p).witnessLength (enc a).length) → Bool) :
      (UniformVerifierFamily.ofNP F p).acceptProb (enc a) (ket z) =
        if R (a, List.ofFn z) then 1 else 0 := by
    rw [UniformVerifierFamily.acceptProb_ofNP_ket, ← hF (a, List.ofFn z)]
    rfl
  refine ⟨UniformVerifierFamily.ofNP F p, fun a ↦ ⟨fun ha ↦ ?_, fun ha z ↦ ?_⟩⟩
  · obtain ⟨w, hw, hRw⟩ := hyes a ha
    have hofFn : List.ofFn (fun i : Fin ((UniformVerifierFamily.ofNP F p).witnessLength
        (enc a).length) ↦ w.getD i false) = w := List.ofFn_getD_eq_of_length false hw
    refine ⟨fun i ↦ w.getD i false, ?_⟩
    rw [hket, hofFn, hRw]
    norm_num
  · have hlen : (List.ofFn z).length = p.eval (enc a).length := List.length_ofFn ..
    rw [hket, hno a ha _ hlen]
    norm_num

/-- **`NP ⊆ QCMA`**. -/
theorem NP_subset_QCMA {enc : α ↪ List Bool} : NP enc ⊆ QCMA enc := fun _ hA ↦
  PromiseQCMA_mono (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (PromiseNP_subset_PromiseQCMA (ofSet_mem_PromiseNP.mpr hA))

/-- **`PromiseQCMA(c, s) ⊆ PromiseQMA(c, s)`**: witness decoherence makes any `QCMA` verifier sound
against arbitrary entangled/superposed quantum witness states. -/
theorem PromiseQCMA_subset_PromiseQMA {enc : α ↪ List Bool} {c s : ℕ → ℝ} :
    PromiseQCMA c s enc ⊆ PromiseQMA c s enc := by
  rintro Q ⟨V, hV⟩
  refine ⟨decohereVerifier V, fun a ↦ ⟨fun ha ↦ ?_, fun ha ψ hψ ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := (hV a).1 ha
    refine ⟨ket z, norm_ket _, ?_⟩
    exact hz.trans_eq (acceptProb_decohereVerifier_ket V (enc a) z).symm
  · have hdec := acceptProb_decohereVerifier V (enc a) ψ
    rw [hdec]
    calc ∑ z, ‖ψ.ofLp z‖ ^ 2 * V.acceptProb (enc a) (ket z)
        ≤ ∑ z, ‖ψ.ofLp z‖ ^ 2 * s (enc a).length :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ((hV a).2 ha z) (sq_nonneg _)
      _ = (∑ z, ‖ψ.ofLp z‖ ^ 2) * s (enc a).length := (Finset.sum_mul ..).symm
      _ = s (enc a).length := by rw [← EuclideanSpace.norm_sq_eq ψ, hψ, one_pow, one_mul]

/-- **`QCMA ⊆ QMA`**. -/
theorem QCMA_subset_QMA {enc : α ↪ List Bool} : QCMA enc ⊆ QMA enc :=
  fun _ hA ↦ PromiseQCMA_subset_PromiseQMA hA

/-- **Strong error reduction for `PromiseQCMA`**: for every polynomial `q`,
`PromiseQCMA(2 / 3, 1 / 3) ⊆ PromiseQCMA(1 - 2^{-q(n)}, 2^{-q(n)})` with the same witness length. -/
theorem PromiseQCMA_subset_errorExponent {enc : α ↪ List Bool} (q : Polynomial ℕ) :
    PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) enc ⊆
      PromiseQCMA (fun n ↦ 1 - ((2 : ℝ) ^ q.eval n)⁻¹) (fun n ↦ ((2 : ℝ) ^ q.eval n)⁻¹) enc := by
  rintro Q ⟨V, hV⟩
  have hr : ComputableInPolyTime (fun n ↦ 6 * q.eval n) encUnary encUnary := by fun_prop
  refine ⟨amplifyVerifier V _ hr, fun a ↦ ⟨fun ha ↦ ?_, fun ha z ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := (hV a).1 ha
    exact ⟨z, le_trans (by linarith [eight_ninths_pow_le (q.eval (enc a).length)])
      (one_sub_le_acceptProb_amplifyVerifier_ket V hr hz)⟩
  · exact (acceptProb_amplifyVerifier_ket_le V hr ((hV a).2 ha z)).trans
      (eight_ninths_pow_le (q.eval (enc a).length))

/-- **Error reduction characterization of `QCMA`**. -/
theorem mem_QCMA_iff_forall_errorExponent {enc : α ↪ List Bool} {A : Set α} :
    A ∈ QCMA enc ↔ ∀ q : Polynomial ℕ,
      PromiseProblem.ofSet A ∈ PromiseQCMA (fun n ↦ 1 - ((2 : ℝ) ^ q.eval n)⁻¹)
        (fun n ↦ ((2 : ℝ) ^ q.eval n)⁻¹) enc := by
  refine ⟨fun h q ↦ PromiseQCMA_subset_errorExponent q h, fun h ↦ ?_⟩
  exact PromiseQCMA_mono (c := fun n ↦ 1 - ((2 : ℝ) ^ (Polynomial.C 2).eval n)⁻¹)
    (s := fun n ↦ ((2 : ℝ) ^ (Polynomial.C 2).eval n)⁻¹)
    (fun _ ↦ by simp; norm_num) (fun _ ↦ by simp; norm_num) (h (Polynomial.C 2))

/-- **Inverse-polynomial rational gap amplification for `PromiseQCMA`**: if `u, v, D : ℕ → ℕ` are
computable in unary polynomial time with `1 ≤ D n` and `v n + 1 ≤ u n`, then
`PromiseQCMA (u / D, v / D) ⊆ PromiseQCMA (2 / 3, 1 / 3)`. -/
theorem mem_PromiseQCMA_of_rational_gap {enc : α ↪ List Bool} {Q : PromiseProblem α}
    {u v D : ℕ → ℕ}
    (hu : ComputableInPolyTime u encUnary encUnary)
    (hv : ComputableInPolyTime v encUnary encUnary)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hD_pos : ∀ n, 1 ≤ D n) (hgap : ∀ n, v n + 1 ≤ u n)
    (hQ : Q ∈ PromiseQCMA (fun n ↦ (u n : ℝ) / (D n : ℝ)) (fun n ↦ (v n : ℝ) / (D n : ℝ)) enc) :
    Q ∈ PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) enc := by
  obtain ⟨V, hV⟩ := hQ
  let k : ℕ → ℕ := fun n ↦ 4 * D n * D n
  let t : ℕ → ℕ := fun n ↦ 2 * D n * (u n + v n)
  have hk : ComputableInPolyTime k encUnary encUnary := by unfold k; fun_prop
  have ht : ComputableInPolyTime t encUnary encUnary := by unfold t; fun_prop
  refine ⟨thresholdVerifier V k t hk ht, fun a ↦ ⟨fun ha ↦ ?_, fun ha z ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := (hV a).1 ha
    refine ⟨z, ?_⟩
    let n := (enc a).length
    have hDn : (0 : ℝ) < (D n : ℝ) := Nat.cast_pos.mpr (hD_pos n)
    let δ : ℝ := 1 / (2 * (D n : ℝ))
    have hδ : 0 ≤ δ := by positivity
    have htk : (t n : ℝ) ≤ (k n : ℝ) * (V.acceptProb (enc a) (ket z) - δ) := by
      have hgap_r : (v n : ℝ) + 1 ≤ (u n : ℝ) := by exact_mod_cast hgap n
      have hmul : (u n : ℝ) ≤ V.acceptProb (enc a) (ket z) * (D n : ℝ) :=
        (div_le_iff₀ hDn).mp hz
      have hcalc : (k n : ℝ) * (V.acceptProb (enc a) (ket z) - δ) =
          4 * (D n : ℝ) * (V.acceptProb (enc a) (ket z) * (D n : ℝ)) - 2 * (D n : ℝ) := by
        dsimp only [k, δ]
        push_cast
        field_simp [hDn.ne']
        ring
      have ht_eq : (t n : ℝ) = 2 * (D n : ℝ) * ((u n : ℝ) + (v n : ℝ)) := by
        dsimp only [t]; push_cast; ring
      rw [ht_eq, hcalc]
      nlinarith
    have hexp_eq : -2 * (k n : ℝ) * δ ^ 2 = -2 := by
      dsimp only [k, δ]
      push_cast
      field_simp [hDn.ne']
      ring
    have hbound := one_sub_exp_le_acceptProb_thresholdVerifier_ket V hk ht (enc a) z hδ htk
    rw [hexp_eq] at hbound
    linarith [Real.exp_neg_two_le_one_third]
  · have hz := (hV a).2 ha z
    let n := (enc a).length
    have hDn : (0 : ℝ) < (D n : ℝ) := Nat.cast_pos.mpr (hD_pos n)
    let δ : ℝ := 1 / (2 * (D n : ℝ))
    have hδ : 0 ≤ δ := by positivity
    have hkt : (k n : ℝ) * (V.acceptProb (enc a) (ket z) + δ) ≤ (t n : ℝ) + 1 := by
      have hgap_r : (v n : ℝ) + 1 ≤ (u n : ℝ) := by exact_mod_cast hgap n
      have hmul : V.acceptProb (enc a) (ket z) * (D n : ℝ) ≤ (v n : ℝ) :=
        (le_div_iff₀ hDn).mp hz
      have hcalc : (k n : ℝ) * (V.acceptProb (enc a) (ket z) + δ) =
          4 * (D n : ℝ) * (V.acceptProb (enc a) (ket z) * (D n : ℝ)) + 2 * (D n : ℝ) := by
        dsimp only [k, δ]
        push_cast
        field_simp [hDn.ne']
        ring
      have ht_eq : (t n : ℝ) = 2 * (D n : ℝ) * ((u n : ℝ) + (v n : ℝ)) := by
        dsimp only [t]; push_cast; ring
      rw [ht_eq, hcalc]
      nlinarith
    have hexp_eq : -2 * (k n : ℝ) * δ ^ 2 = -2 := by
      dsimp only [k, δ]
      push_cast
      field_simp [hDn.ne']
      ring
    have hbound := acceptProb_thresholdVerifier_ket_le_exp V hk ht (enc a) z hδ hkt
    rw [hexp_eq] at hbound
    exact hbound.trans Real.exp_neg_two_le_one_third

/-- **Equivalence of norm-threshold `(2 / 3, 1 / 3)` and probability-threshold `(2 / 3, 1 / 3)`
definitions of `PromiseQCMA`**: requiring `‖Π₁ U |y⟩‖ ≥ 2 / 3` vs `≤ 1 / 3` (i.e. acceptance
probability `≥ 4 / 9` vs `≤ 1 / 9`) defines the exact same complexity class as probability
`(2 / 3, 1 / 3)`. -/
theorem PromiseQCMA_norm_eq_PromiseQCMA {enc : α ↪ List Bool} :
    PromiseQCMA (fun _ ↦ (2 / 3 : ℝ) ^ 2) (fun _ ↦ (1 / 3 : ℝ) ^ 2) enc =
      PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) enc := by
  apply Set.Subset.antisymm
  · intro Q hQ
    have hQ' : Q ∈ PromiseQCMA (fun _ ↦ (4 : ℕ) / (9 : ℕ)) (fun _ ↦ (1 : ℕ) / (9 : ℕ)) enc := by
      refine PromiseQCMA_mono (fun _ ↦ ?_) (fun _ ↦ ?_) hQ <;> norm_num
    exact mem_PromiseQCMA_of_rational_gap (.const 4) (.const 1) (.const 9)
      (fun _ ↦ by omega) (fun _ ↦ by omega) hQ'
  · intro Q hQ
    exact PromiseQCMA_mono (c := fun n ↦ 1 - ((2 : ℝ) ^ (Polynomial.C 4).eval n)⁻¹)
      (s := fun n ↦ ((2 : ℝ) ^ (Polynomial.C 4).eval n)⁻¹)
      (fun _ ↦ by simp; norm_num) (fun _ ↦ by simp; norm_num)
      (PromiseQCMA_subset_errorExponent (Polynomial.C 4) hQ)

/-- `PromiseQCMA`-hardness transfers along polynomial-time reductions. -/
theorem PromiseQCMAHard.trans {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hX : PromiseQCMAHard encA X) (hXY : PromiseProblem.PolyTimeReducible encA encB X Y) :
    PromiseQCMAHard encB Y :=
  fun encC Q hQ ↦ (hX encC Q hQ).trans hXY

/-- Enlarging the promise preserves `PromiseQCMA`-hardness. -/
theorem PromiseQCMAHard.mono {encB : β ↪ List Bool}
    {Y Y' : PromiseProblem β} (hY : PromiseQCMAHard encB Y)
    (hyes : Y.yes ⊆ Y'.yes) (hno : Y.no ⊆ Y'.no) :
    PromiseQCMAHard encB Y' :=
  hY.trans (PromiseProblem.PolyTimeReducible.of_subset hyes hno)

private theorem exists_mem_QCMA_nonempty_and_nonempty_compl :
    ∃ A : Set Bool, A ∈ QCMA encBool ∧ A.Nonempty ∧ Aᶜ.Nonempty := by
  refine ⟨{true}, BQP_subset_QCMA (P_subset_BQP ?_), ⟨true, rfl⟩,
    ⟨false, fun h ↦ Bool.false_ne_true h⟩⟩
  rw [mem_P]
  exact ⟨id, ComputableInPolyTime.id', fun b ↦ ⟨fun h ↦ h, fun h ↦ h⟩⟩

end QCMAClass

end PaperLib.Complexity
