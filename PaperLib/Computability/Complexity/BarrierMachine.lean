module

public import CslibFrontier.Computability.Complexity.Problems.STCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.Computability.Complexity.BarrierExpansion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-Space Bit-State Subroutines for Barrier Expansion

Small-space multi-tape Turing-machine realizations of the bit-state phase encoding, covered-set
queries, frontier-reachability queries, shell-size counters, and ratio-minimizer fold used in the
Barnes–Buss–Ruzzo–Schieber (1998) sublinear-space directed reachability algorithm, proved under
standard Lean axioms.

## Main definitions

* `PaperLib.Computability.barrierSRSpace`, `PaperLib.Computability.barrierCntBound`,
  `PaperLib.Computability.barrierMemBound`: short-path and barrier-state size bounds.
* `PaperLib.Computability.encPhaseState`, `PaperLib.Computability.psPhase`,
  `PaperLib.Computability.psJBits`, `PaperLib.Computability.psU`, `PaperLib.Computability.psR`,
  `PaperLib.Computability.psF`: five-field framed bit-word layout and accessors for the two-phase
  barrier-expansion machine state.
* `PaperLib.Computability.inCoveredBits`, `PaperLib.Computability.inFrontierBits`,
  `PaperLib.Computability.inShellBits`, `PaperLib.Computability.shellSizeBits`,
  `PaperLib.Computability.bestTripleBits`, `PaperLib.Computability.bestJFrame`: bit-level
  realizations of the barrier-expansion query and ratio-minimizer subroutines.

## Main results

* `PaperLib.Computability.length_encPhaseState_traj`: uniform bit-length bound for encoded
  barrier-expansion states along every trajectory round.
* `PaperLib.Computability.computableInTimeAndSpace_inCoveredBits`,
  `PaperLib.Computability.computableInTimeAndSpace_inFrontierBits`,
  `PaperLib.Computability.computableInTimeAndSpace_shellSizeBits`: polynomial-time, small-space
  realizations of covered, frontier, and shell-size queries.
* `PaperLib.Computability.computableInTimeAndSpace_bestJFrame`,
  `PaperLib.Computability.bestTripleBits_eq`: polynomial-time, small-space ratio-minimizer fold
  using cubic-degree binary multiplication on `O(log n)`-bit triples.

## References

* G. Barnes, J. F. Buss, W. L. Ruzzo, and B. Schieber, "A sublinear space, polynomial time
  algorithm for directed s-t connectivity", *SIAM Journal on Computing* 27 (1998), no. 5,
  1273–1282, Section 3 (`doi:10.1137/S0097539793256272`).
-/

public section

noncomputable section

namespace PaperLib.Computability

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### 1. Phase-State Bit Layout, Bounds, and Encoding Helpers -/

/-- Short-path reachability space parameter `(r(n) + 1)(b(n) + q(n) + 1)`. -/
@[expose] def barrierSRSpace (n : ℕ) : ℕ :=
  (bbrsDepth n + 1) * (bbrsBlocks n + bbrsBlockSize n + 1)

/-- Uniform vertex-count bound for `histU.length + frontier.length`. -/
@[expose] def barrierCntBound (I : STCONInstance) : ℕ :=
  (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n) * 32 + 32

/-- Uniform bit-length bound for two-phase encoded barrier-expansion states. -/
@[expose] def barrierMemBound (I : STCONInstance) : ℕ :=
  (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n + 1) * (Nat.log2 I.n + 1) * 512 + 32

/-- Five-field framed bit encoding `(ph, jBits, wU, wR, wF)` of a two-phase barrier state. -/
@[expose] def encPhaseState (ph : Bool) (jBits wU wR wF : List Bool) : List Bool :=
  frame [ph] ++ (frame jBits ++ (frame wU ++ (frame wR ++ wF)))

/-- Phase bit accessor on an encoded barrier state. -/
@[expose] def psPhase (m : List Bool) : Bool := (unframe m).headD false

/-- Auxiliary radius/answer bit-word accessor on an encoded barrier state. -/
@[expose] def psJBits (m : List Bool) : List Bool := unframe (dropFrame m)

/-- History-vertex list bit-word accessor on an encoded barrier state. -/
@[expose] def psU (m : List Bool) : List Bool := unframe (dropFrame (dropFrame m))

/-- History-radius list bit-word accessor on an encoded barrier state. -/
@[expose] def psR (m : List Bool) : List Bool := unframe (dropFrame (dropFrame (dropFrame m)))

/-- Frontier list bit-word accessor on an encoded barrier state. -/
@[expose] def psF (m : List Bool) : List Bool :=
  dropFrame (dropFrame (dropFrame (dropFrame m)))

private lemma natLog2_mono_bm {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans h)

private lemma exists_log_poly_bound_bm (p : Polynomial ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ,
      (encNat (p.eval n + 1)).length ≤ C * (Nat.log2 n + 1) ∧
      Nat.log2 (p.eval n + 1) + 1 ≤ C * (Nat.log2 n + 1) := by
  have hpb : PolyBounded (fun n : ℕ ↦ n) (fun n ↦ p.eval n + 2) :=
    PolyBounded.of_polynomiallyBounded id
      ((poly_polynomiallyBounded p).add (PolynomiallyBounded.const 2))
  obtain ⟨T, hT, hle⟩ := hpb
  obtain ⟨A, D, hAD⟩ := polynomiallyBounded_iff_le.mp hT
  refine ⟨Nat.size A + 2 * D + 2, by omega, fun n ↦ ?_⟩
  have hm : p.eval n + 2 ≤ A * (n + 1) ^ D := (hle n).trans (hAD n)
  have h1 : (encNat (p.eval n + 2)).length ≤ (Nat.size A + 2 * D + 1) * (Nat.log2 n + 1) :=
    length_encNat_le_of_le_mul_pow hm
  have h2 : (Nat.size A + 2 * D + 1) * (Nat.log2 n + 1) ≤
      (Nat.size A + 2 * D + 2) * (Nat.log2 n + 1) := Nat.mul_le_mul_right _ (by omega)
  have hle1 : (encNat (p.eval n + 1)).length ≤ (encNat (p.eval n + 2)).length :=
    length_encNat_mono (by omega)
  exact ⟨(hle1.trans h1).trans h2,
    ((log2_succ_le_length_encNat (p.eval n + 1)).trans h1).trans h2⟩

private lemma log2_le_of_le_four_mul_succ {a b : ℕ} (h : a ≤ 4 * (b + 1)) :
    Nat.log2 a ≤ Nat.log2 b + 3 := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hlt : b + 1 < 2 ^ (Nat.log2 b + 2) := by
      have := Nat.lt_log2_self (n := b)
      have : 2 ^ (Nat.log2 b + 2) = 2 * 2 ^ (Nat.log2 b + 1) := by ring
      omega
    have h4 : a < 2 ^ (Nat.log2 b + 4) := by
      calc a ≤ 4 * (b + 1) := h
        _ < 4 * 2 ^ (Nat.log2 b + 2) := by omega
        _ = 2 ^ (Nat.log2 b + 4) := by ring
    exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr h4)

private lemma log2_le_of_le_succ {a b : ℕ} (h : a ≤ b + 1) : Nat.log2 a ≤ Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hlt : b + 1 < 2 ^ (Nat.log2 b + 2) := by
      have := Nat.lt_log2_self (n := b)
      have : 2 ^ (Nat.log2 b + 2) = 2 * 2 ^ (Nat.log2 b + 1) := by ring
      omega
    exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr (lt_of_le_of_lt h hlt))

/-- Lower and logarithmic upper bounds on the encoded length of an `STCONInstance`. -/
theorem length_encSTCON_bounds (I : STCONInstance) :
    I.n ≤ (encSTCON I).length ∧
      Nat.log2 (encSTCON I).length + 1 ≤ 5 * (Nat.log2 I.n + 1) := by
  rw [encSTCON_apply, STCONInstance.length_encode]
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hn := I.n_pos
  refine ⟨by omega, ?_⟩
  have hL_le : I.n + I.s.1 + I.t.1 + 3 + I.n * I.n ≤ 7 * (I.n * I.n) := by
    have : 1 ≤ I.n * I.n := Nat.mul_pos hn hn
    nlinarith
  have hn_lt : I.n < 2 ^ (Nat.log2 I.n + 1) := Nat.lt_log2_self
  have hsq_lt : I.n * I.n < 2 ^ (2 * Nat.log2 I.n + 2) := by
    have hmul : I.n * I.n < 2 ^ (Nat.log2 I.n + 1) * 2 ^ (Nat.log2 I.n + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hn_lt hn_lt
    rwa [← pow_add, show Nat.log2 I.n + 1 + (Nat.log2 I.n + 1) = 2 * Nat.log2 I.n + 2 by omega]
      at hmul
  have h7_lt : I.n + I.s.1 + I.t.1 + 3 + I.n * I.n < 2 ^ (2 * Nat.log2 I.n + 5) := by
    calc I.n + I.s.1 + I.t.1 + 3 + I.n * I.n
        ≤ 7 * (I.n * I.n) := hL_le
      _ < 8 * 2 ^ (2 * Nat.log2 I.n + 2) := by omega
      _ = 2 ^ (2 * Nat.log2 I.n + 5) := by ring
  have hlog : Nat.log2 (I.n + I.s.1 + I.t.1 + 3 + I.n * I.n) < 2 * Nat.log2 I.n + 5 :=
    (Nat.log2_lt (by omega)).mpr h7_lt
  omega

private lemma length_encList_nat_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    (encList encNat l).length ≤ l.length * (2 * Nat.log2 B + 3) := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have hx := length_encNat_le_log2 (h x (by simp))
    have hxs := ih (fun y hy ↦ h y (by simp [hy]))
    have hmul : (xs.length + 1) * (2 * Nat.log2 B + 3) =
        xs.length * (2 * Nat.log2 B + 3) + (2 * Nat.log2 B + 3) := by ring
    omega

/-- Flattening `k` copies of `frame (encNat x)` equals `encList encNat (List.replicate k x)`. -/
theorem encList_replicate_eq (k x : ℕ) :
    ((List.range k).map fun _ ↦ frame (encNat x)).flatten =
      encList encNat (List.replicate k x) := by
  have hrep : ∀ m : ℕ, List.replicate (m + 1) x = List.replicate m x ++ [x] := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ]
      conv_lhs => rw [ih]
      rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, List.map_singleton,
      List.flatten_singleton, hrep k, encList_append, encList_cons, encList_nil, List.append_nil]

/-- Encoding a nonempty list produces a nonempty bit word. -/
theorem isEmpty_encList_of_ne_nil {α : Type*} (enc : α ↪ List Bool) {l : List α}
    (hl : l ≠ []) : (encList enc l).isEmpty = false := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [encList_cons]
    cases h : frame (enc x) ++ encList enc xs with
    | nil =>
      have hlen := congrArg List.length h
      simp [length_frame] at hlen
    | cons _ _ => rfl

/-- Explicit formula for `barrierSRSpace`. -/
theorem barrierSRSpace_eq_mul (n : ℕ) :
    barrierSRSpace n = (bbrsDepth n + 1) * (bbrsBlocks n + bbrsBlockSize n + 1) := rfl

/-- Explicit formula for `barrierCntBound`. -/
theorem barrierCntBound_eq_add (I : STCONInstance) :
    barrierCntBound I = (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n) * 32 + 32 := rfl

/-- Explicit formula for `barrierMemBound`. -/
theorem barrierMemBound_eq_add (I : STCONInstance) :
    barrierMemBound I =
      (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n + 1) * (Nat.log2 I.n + 1) * 512 + 32 := rfl

/-- Explicit concatenated framed-word layout of `encPhaseState`. -/
theorem encPhaseState_eq_append (ph : Bool) (jBits wU wR wF : List Bool) :
    encPhaseState ph jBits wU wR wF =
      frame [ph] ++ (frame jBits ++ (frame wU ++ (frame wR ++ wF))) := rfl

/-- Extracting the phase bit from `encPhaseState`. -/
@[simp] theorem psPhase_encPhaseState (ph : Bool) (j wU wR wF : List Bool) :
    psPhase (encPhaseState ph j wU wR wF) = ph := by
  rw [psPhase, encPhaseState, unframe_frame_append]; rfl

/-- Extracting `jBits` from `encPhaseState`. -/
@[simp] theorem psJBits_encPhaseState (ph : Bool) (j wU wR wF : List Bool) :
    psJBits (encPhaseState ph j wU wR wF) = j := by
  rw [psJBits, encPhaseState, dropFrame_frame_append, unframe_frame_append]

/-- Extracting `wU` from `encPhaseState`. -/
@[simp] theorem psU_encPhaseState (ph : Bool) (j wU wR wF : List Bool) :
    psU (encPhaseState ph j wU wR wF) = wU := by
  rw [psU, encPhaseState, dropFrame_frame_append, dropFrame_frame_append, unframe_frame_append]

/-- Extracting `wR` from `encPhaseState`. -/
@[simp] theorem psR_encPhaseState (ph : Bool) (j wU wR wF : List Bool) :
    psR (encPhaseState ph j wU wR wF) = wR := by
  rw [psR, encPhaseState, dropFrame_frame_append, dropFrame_frame_append,
    dropFrame_frame_append, unframe_frame_append]

/-- Extracting `wF` from `encPhaseState`. -/
@[simp] theorem psF_encPhaseState (ph : Bool) (j wU wR wF : List Bool) :
    psF (encPhaseState ph j wU wR wF) = wF := by
  rw [psF, encPhaseState, dropFrame_frame_append, dropFrame_frame_append,
    dropFrame_frame_append, dropFrame_frame_append]

/-- Length bound `(psU m).length ≤ m.length`. -/
theorem length_psU_le (m : List Bool) : (psU m).length ≤ m.length :=
  (length_unframe_le _).trans ((length_dropFrame_le _).trans (length_dropFrame_le _))

/-- Length bound `(psR m).length ≤ m.length`. -/
theorem length_psR_le (m : List Bool) : (psR m).length ≤ m.length :=
  (length_unframe_le _).trans
    ((length_dropFrame_le _).trans ((length_dropFrame_le _).trans (length_dropFrame_le _)))

/-- Length bound `(psF m).length ≤ m.length`. -/
theorem length_psF_le (m : List Bool) : (psF m).length ≤ m.length :=
  (length_dropFrame_le _).trans
    ((length_dropFrame_le _).trans ((length_dropFrame_le _).trans (length_dropFrame_le _)))

/-- Logarithmic-space computability of `psPhase`. -/
theorem computableInLogSpace_psPhase : ComputableInLogSpace psPhase encBits encBool :=
  (ComputableInLogSpace.bitsHeadD false).comp ComputableInLogSpace.unframe

/-- Logarithmic-space computability of `psJBits`. -/
theorem computableInLogSpace_psJBits : ComputableInLogSpace psJBits encBits encBits :=
  ComputableInLogSpace.unframe.comp computableInLogSpace_dropFrame

/-- Logarithmic-space computability of `psU`. -/
theorem computableInLogSpace_psU : ComputableInLogSpace psU encBits encBits :=
  ComputableInLogSpace.unframe.comp
    (computableInLogSpace_dropFrame.comp computableInLogSpace_dropFrame)

/-- Logarithmic-space computability of `psR`. -/
theorem computableInLogSpace_psR : ComputableInLogSpace psR encBits encBits :=
  ComputableInLogSpace.unframe.comp
    (computableInLogSpace_dropFrame.comp
      (computableInLogSpace_dropFrame.comp computableInLogSpace_dropFrame))

/-- Logarithmic-space computability of `psF`. -/
theorem computableInLogSpace_psF : ComputableInLogSpace psF encBits encBits :=
  computableInLogSpace_dropFrame.comp
    (computableInLogSpace_dropFrame.comp
      (computableInLogSpace_dropFrame.comp computableInLogSpace_dropFrame))

/-- Logarithmic-space computability of `barrierCntBound`. -/
theorem computableInLogSpace_barrierCntBound :
    ComputableInLogSpace barrierCntBound encSTCON encUnary := by
  have hn := computableInLogSpace_stconNumVerts
  have hlog1 := ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryLog2 hn)
    (ComputableInLogSpace.const 1)
  have hdiv := ComputableInLogSpace.unaryDiv (ComputableInLogSpace.unaryMul hn hlog1)
    (computableInLogSpace_bbrsBlocks hn fun I ↦ I.n_pos)
  exact ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMulConst 32 hdiv)
    (ComputableInLogSpace.const 32)

/-- Logarithmic-space computability of `barrierMemBound`. -/
theorem computableInLogSpace_barrierMemBound :
    ComputableInLogSpace barrierMemBound encSTCON encUnary := by
  have hn := computableInLogSpace_stconNumVerts
  have hlog1 := ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryLog2 hn)
    (ComputableInLogSpace.const 1)
  have hdiv1 := ComputableInLogSpace.unaryAdd
    (ComputableInLogSpace.unaryDiv (ComputableInLogSpace.unaryMul hn hlog1)
      (computableInLogSpace_bbrsBlocks hn fun I ↦ I.n_pos))
    (ComputableInLogSpace.const 1)
  exact ComputableInLogSpace.unaryAdd
    (ComputableInLogSpace.unaryMulConst 512 (ComputableInLogSpace.unaryMul hdiv1 hlog1))
    (ComputableInLogSpace.const 32)

/-- Every encoded trajectory state and encoded frontier fit within `barrierMemBound I`. -/
theorem length_encPhaseState_traj (I : STCONInstance) (k : ℕ) (ph : Bool)
    {jBits : List Bool} (hj : jBits.length ≤ Nat.log2 I.n + 1) :
    let st := (barrierStep I)^[k] (barrierInit I)
    (encPhaseState ph jBits (encList encNat st.1) (encList encNat st.2.1)
      (encList encNat st.2.2)).length ≤ barrierMemBound I ∧
    (encList encNat st.2.2).length ≤ barrierMemBound I := by
  obtain ⟨hlen_eq, hu_lt, hr_lt, hf_lt, htot⟩ := barrier_traj_bounds I k
  set st := (barrierStep I)^[k] (barrierInit I)
  have hb_le : bbrsBlocks I.n ≤ I.n := bbrsBlocks_le_self I.n_pos
  have hwU := length_encList_nat_le (B := I.n) (fun u hu ↦ (hu_lt u hu).le)
  have hwR := length_encList_nat_le (B := I.n) (fun r hr ↦ (hr_lt r hr).le.trans hb_le)
  have hwF := length_encList_nat_le (B := I.n) (fun u hu ↦ (hf_lt u hu).le)
  set S := I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n
  set L := Nat.log2 I.n + 1
  have h2L : 2 * Nat.log2 I.n + 3 ≤ 3 * L := by dsimp [L]; omega
  have hcnt : st.1.length + st.2.2.length ≤ 32 * (S + 1) := by dsimp [S]; omega
  have hprod : (st.1.length + st.2.2.length) * (2 * Nat.log2 I.n + 3) ≤
      (32 * (S + 1)) * (3 * L) := Nat.mul_le_mul hcnt h2L
  have h1 : 4 * ((st.1.length + st.2.2.length) * (2 * Nat.log2 I.n + 3)) ≤
      384 * ((S + 1) * L) := by
    have : 4 * ((32 * (S + 1)) * (3 * L)) = 384 * ((S + 1) * L) := by ring
    omega
  have hsum : 2 * (encList encNat st.1).length + 2 * (encList encNat st.2.1).length +
      (encList encNat st.2.2).length ≤
      4 * ((st.1.length + st.2.2.length) * (2 * Nat.log2 I.n + 3)) := by
    have hmul : 4 * ((st.1.length + st.2.2.length) * (2 * Nat.log2 I.n + 3)) =
        4 * (st.1.length * (2 * Nat.log2 I.n + 3)) +
        4 * (st.2.2.length * (2 * Nat.log2 I.n + 3)) := by ring
    rw [← hlen_eq] at hwR
    omega
  have hL_le : L ≤ (S + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos S)
  have hmb : barrierMemBound I = 512 * ((S + 1) * L) + 32 := by dsimp [barrierMemBound, S, L]; ring
  have hfull : (encPhaseState ph jBits (encList encNat st.1) (encList encNat st.2.1)
      (encList encNat st.2.2)).length ≤ barrierMemBound I := by
    simp only [encPhaseState, List.length_append, length_frame, List.length_singleton]
    have hjL : jBits.length ≤ L := hj
    omega
  refine ⟨hfull, ?_⟩
  have hF_le : (encList encNat st.2.2).length ≤
      (encPhaseState ph jBits (encList encNat st.1) (encList encNat st.2.1)
        (encList encNat st.2.2)).length := by
    simp only [encPhaseState, List.length_append]; omega
  exact hF_le.trans hfull

/-! ### 2. Small-Space Covered, Frontier, Shell, and Shell-Size Subroutines -/

/-- Bit-level realization of `barrierInCovered`. -/
@[expose] def inCoveredBits (p : (List Bool × STCONInstance) × ℕ) : Bool :=
  (List.range (numFrames (psU p.1.1))).any fun idx ↦
    shortReach p.1.2
      (decodeNatLt p.1.2.n (unframe (extractFrameBits (psU p.1.1) idx)))
      p.2
      (decodeNatLt p.1.2.n (unframe (extractFrameBits (psR p.1.1) idx)))

/-- Bit-level realization of `barrierInFrontierReach`. -/
@[expose] def inFrontierBits (p : ((List Bool × STCONInstance) × ℕ) × ℕ) : Bool :=
  (List.range (numFrames (psF p.1.1.1))).any fun idx ↦
    shortReach p.1.1.2
      (decodeNatLt p.1.1.2.n (unframe (extractFrameBits (psF p.1.1.1) idx)))
      p.2
      p.1.2

/-- Bit-level realization of `barrierInShell`. -/
@[expose] def inShellBits (p : ((List Bool × STCONInstance) × ℕ) × ℕ) : Bool :=
  !(inCoveredBits (p.1.1, p.2)) && inFrontierBits p

/-- Bit-level realization of `barrierShellSize`. -/
@[expose] def shellSizeBits (p : (List Bool × STCONInstance) × ℕ) : ℕ :=
  (List.range p.1.2.n).countP fun v ↦ inShellBits (p, v)

/-- Agreement between `inCoveredBits` and `barrierInCovered` on well-formed states. -/
theorem inCoveredBits_eq (I : STCONInstance) (ph : Bool) (jBits wF : List Bool)
    {histU histR : List ℕ} (hlen : histU.length = histR.length)
    (hu : ∀ u ∈ histU, u < I.n) (hr : ∀ r ∈ histR, r < I.n) (v : ℕ) :
    inCoveredBits ((encPhaseState ph jBits (encList encNat histU)
      (encList encNat histR) wF, I), v) = barrierInCovered I histU histR v := by
  dsimp only [inCoveredBits]
  rw [barrierInCovered_eq_any, psU_encPhaseState, psR_encPhaseState, numFrames_encList]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun idx ↦ and_congr_right fun hidx ↦ ?_
  have hlt : idx < histU.length := List.mem_range.mp hidx
  have hltR : idx < histR.length := hlen ▸ hlt
  rw [extractFrameBits_encList encNat histU idx hlt, unframe_frame,
    decodeNatLt_encNat (hu _ (List.getElem_mem hlt)),
    extractFrameBits_encList encNat histR idx hltR, unframe_frame,
    decodeNatLt_encNat (hr _ (List.getElem_mem hltR)),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltR, Option.getD_some]

/-- Agreement between `inFrontierBits` and `barrierInFrontierReach` on well-formed states. -/
theorem inFrontierBits_eq (I : STCONInstance) (ph : Bool) (jBits wU wR : List Bool)
    {frontier : List ℕ} (hf : ∀ u ∈ frontier, u < I.n) (j v : ℕ) :
    inFrontierBits (((encPhaseState ph jBits wU wR (encList encNat frontier), I), j), v) =
      barrierInFrontierReach I frontier j v := by
  dsimp only [inFrontierBits]
  rw [barrierInFrontierReach_eq_any, psF_encPhaseState, numFrames_encList]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun idx ↦ and_congr_right fun hidx ↦ ?_
  have hlt : idx < frontier.length := List.mem_range.mp hidx
  rw [extractFrameBits_encList encNat frontier idx hlt, unframe_frame,
    decodeNatLt_encNat (hf _ (List.getElem_mem hlt)),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

private lemma shellSizeBits_eq (I : STCONInstance) (ph : Bool) (jBits : List Bool)
    {histU histR frontier : List ℕ} (hlen : histU.length = histR.length)
    (hu : ∀ u ∈ histU, u < I.n) (hr : ∀ r ∈ histR, r < I.n)
    (hf : ∀ u ∈ frontier, u < I.n) (j : ℕ) :
    shellSizeBits ((encPhaseState ph jBits (encList encNat histU) (encList encNat histR)
      (encList encNat frontier), I), j) = barrierShellSize I histU histR frontier j := by
  dsimp only [shellSizeBits, inShellBits]
  rw [barrierShellSize_eq_countP]
  congr 1; funext v
  rw [barrierInShell_eq_and, inCoveredBits_eq I ph jBits _ hlen hu hr v,
    inFrontierBits_eq I ph jBits _ _ hf j v]

private lemma shellSizeBits_le (p : (List Bool × STCONInstance) × ℕ) :
    shellSizeBits p ≤ p.1.2.n := (List.countP_le_length).trans (by simp)

/-- Generic small-space existential scan calling `shortReach` through a logspace argument map. -/
private lemma computableInTimeAndSpace_any_shortReach {α : Type} {encA : α ↪ List Bool}
    {r : α → ℕ} {mkArg : α × ℕ → STCONInstance × (ℕ × (ℕ × ℕ))}
    {instOf : α → STCONInstance}
    (hr : ComputableInLogSpace r encA encUnary)
    (hmk : ComputableInLogSpace mkArg (encPair encA encUnary)
      (encPair encSTCON (encPair encUnary (encPair encUnary encUnary))))
    (hinst : ∀ a i, (mkArg (a, i)).1 = instOf a) :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace
        (fun a ↦ (List.range (r a)).any fun i ↦
          shortReach (mkArg (a, i)).1 (mkArg (a, i)).2.1 (mkArg (a, i)).2.2.1 (mkArg (a, i)).2.2.2)
        encA encBool
        (fun a ↦ pTime.eval (encA a).length)
        (fun a ↦ cSpace * (barrierSRSpace (instOf a).n + Nat.log2 (encA a).length + 1)) := by
  obtain ⟨pSR, cSR, hSR⟩ := computableInTimeAndSpace_shortReach
  obtain ⟨pG, cG, hG⟩ := computableInTimeAndSpace_comp_logSpace hmk hSR
  obtain ⟨pMk, hpMk⟩ := exists_poly_length_of_logSpace hmk
  obtain ⟨C_M, _, hCM⟩ := exists_log_poly_bound_bm pMk
  obtain ⟨pR, hpR⟩ := exists_poly_length_of_logSpace hr
  obtain ⟨C_Q, _, hCQ⟩ := exists_log_poly_bound_bm
    (Polynomial.C 2 * Polynomial.X + pR + Polynomial.C 4)
  obtain ⟨pAny, cAny, hAny⟩ := computableInTimeAndSpace_any_range
    (sMax := fun a ↦ cG * (cSR * (barrierSRSpace (instOf a).n +
      C_M * C_Q * (Nat.log2 (encA a).length + 1)) + C_Q * (Nat.log2 (encA a).length + 1)))
    hr hG (fun a idx hidx ↦ by
      refine Nat.mul_le_mul_left cG ?_
      have hr_le : r a ≤ pR.eval (encA a).length := by simpa [encUnary_apply] using hpR a
      have hq_le : (encPair encA encUnary (a, idx)).length ≤
          (Polynomial.C 2 * Polynomial.X + pR + Polynomial.C 4).eval (encA a).length + 1 := by
        simp only [length_encPair, encUnary_apply, List.length_replicate,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hlogQ : Nat.log2 (encPair encA encUnary (a, idx)).length + 1 ≤
          C_Q * (Nat.log2 (encA a).length + 1) :=
        (Nat.add_le_add_right (natLog2_mono_bm hq_le) 1).trans (hCQ (encA a).length).2
      have hmk_le : (encPair encSTCON (encPair encUnary (encPair encUnary encUnary))
          (mkArg (a, idx))).length ≤ pMk.eval (encPair encA encUnary (a, idx)).length + 1 :=
        (hpMk (a, idx)).trans (Nat.le_succ _)
      have hlogMk : Nat.log2 (encPair encSTCON (encPair encUnary (encPair encUnary encUnary))
          (mkArg (a, idx))).length + 1 ≤ C_M * C_Q * (Nat.log2 (encA a).length + 1) :=
        ((Nat.add_le_add_right (natLog2_mono_bm hmk_le) 1).trans
          (hCM (encPair encA encUnary (a, idx)).length).2).trans
          ((Nat.mul_le_mul_left C_M hlogQ).trans_eq (Nat.mul_assoc _ _ _).symm)
      rw [hinst a idx]
      have hsr_le : cSR * (barrierSRSpace (instOf a).n +
          Nat.log2 (encPair encSTCON (encPair encUnary (encPair encUnary encUnary))
            (mkArg (a, idx))).length + 1) ≤
          cSR * (barrierSRSpace (instOf a).n + C_M * C_Q * (Nat.log2 (encA a).length + 1)) :=
        Nat.mul_le_mul_left cSR (by omega)
      dsimp only [barrierSRSpace] at hsr_le ⊢
      omega)
  refine ⟨pAny, cAny * (cG * (cSR * (C_M * C_Q + 1) + C_Q) + 1),
    hAny.mono (fun _ ↦ le_rfl) fun a ↦ ?_⟩
  set U := barrierSRSpace (instOf a).n + Nat.log2 (encA a).length + 1
  have hLU : Nat.log2 (encA a).length + 1 ≤ U := by dsimp [U]; omega
  have h1 : barrierSRSpace (instOf a).n + C_M * C_Q * (Nat.log2 (encA a).length + 1) ≤
      (C_M * C_Q + 1) * U := by
    have := Nat.mul_le_mul_left (C_M * C_Q) hLU
    have : (C_M * C_Q + 1) * U = (C_M * C_Q) * U + U := by ring
    dsimp [U] at *; omega
  have h2 : cSR * (barrierSRSpace (instOf a).n + C_M * C_Q * (Nat.log2 (encA a).length + 1)) +
      C_Q * (Nat.log2 (encA a).length + 1) ≤ (cSR * (C_M * C_Q + 1) + C_Q) * U := by
    have := (Nat.mul_le_mul_left cSR h1).trans_eq (Nat.mul_assoc _ _ _).symm
    have := Nat.mul_le_mul_left C_Q hLU
    have : (cSR * (C_M * C_Q + 1) + C_Q) * U = (cSR * (C_M * C_Q + 1)) * U + C_Q * U := by ring
    omega
  have h3 : cG * (cSR * (barrierSRSpace (instOf a).n +
      C_M * C_Q * (Nat.log2 (encA a).length + 1)) + C_Q * (Nat.log2 (encA a).length + 1)) +
      Nat.log2 (encA a).length + 1 ≤ (cG * (cSR * (C_M * C_Q + 1) + C_Q) + 1) * U := by
    have := (Nat.mul_le_mul_left cG h2).trans_eq (Nat.mul_assoc _ _ _).symm
    have : (cG * (cSR * (C_M * C_Q + 1) + C_Q) + 1) * U =
        (cG * (cSR * (C_M * C_Q + 1) + C_Q)) * U + U := by ring
    dsimp [U] at *; omega
  exact (Nat.mul_le_mul_left cAny h3).trans_eq (Nat.mul_assoc _ _ _).symm

/-- Polynomial-time, small-space computability of `inCoveredBits`. -/
theorem computableInTimeAndSpace_inCoveredBits :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace inCoveredBits
        (encPair (encPair encBits encSTCON) encUnary) encBool
        (fun p ↦ pTime.eval (encPair (encPair encBits encSTCON) encUnary p).length)
        (fun p ↦ cSpace * (barrierSRSpace p.1.2.n +
          Nat.log2 (encPair (encPair encBits encSTCON) encUnary p).length + 1)) := by
  have hm := (ComputableInLogSpace.fst encBits encSTCON).comp
    (ComputableInLogSpace.fst (encPair encBits encSTCON) encUnary)
  have hI := (ComputableInLogSpace.snd encBits encSTCON).comp
    (ComputableInLogSpace.fst (encPair encBits encSTCON) encUnary)
  have hr := computableInLogSpace_numFrames.comp (computableInLogSpace_psU.comp hm)
  have hq1 := ComputableInLogSpace.fst (encPair (encPair encBits encSTCON) encUnary) encUnary
  have hidx := ComputableInLogSpace.snd (encPair (encPair encBits encSTCON) encUnary) encUnary
  have hI' := hI.comp hq1
  have hn' := computableInLogSpace_stconNumVerts.comp hI'
  have hm' := hm.comp hq1
  have hv' := (ComputableInLogSpace.snd (encPair encBits encSTCON) encUnary).comp hq1
  have hu := computableInLogSpace_decodeNatLt.comp
    (ComputableInLogSpace.pair hn'
      (computableInLogSpace_unframeExtractFrameBits.comp
        (ComputableInLogSpace.pair (computableInLogSpace_psU.comp hm') hidx)))
  have hrad := computableInLogSpace_decodeNatLt.comp
    (ComputableInLogSpace.pair hn'
      (computableInLogSpace_unframeExtractFrameBits.comp
        (ComputableInLogSpace.pair (computableInLogSpace_psR.comp hm') hidx)))
  have hmk : ComputableInLogSpace
      (fun q : ((List Bool × STCONInstance) × ℕ) × ℕ ↦
        (q.1.1.2,
          (decodeNatLt q.1.1.2.n (unframe (extractFrameBits (psU q.1.1.1) q.2)),
            (q.1.2, decodeNatLt q.1.1.2.n (unframe (extractFrameBits (psR q.1.1.1) q.2))))))
      (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary)
      (encPair encSTCON (encPair encUnary (encPair encUnary encUnary))) :=
    ComputableInLogSpace.pair hI'
      (ComputableInLogSpace.pair hu (ComputableInLogSpace.pair hv' hrad))
  obtain ⟨pT, cS, h⟩ :=
    computableInTimeAndSpace_any_shortReach (instOf := fun p ↦ p.1.2) hr hmk fun _ _ ↦ rfl
  exact ⟨pT, cS, h⟩

/-- Polynomial-time, small-space computability of `inFrontierBits`. -/
theorem computableInTimeAndSpace_inFrontierBits :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace inFrontierBits
        (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary) encBool
        (fun p ↦ pTime.eval
          (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length)
        (fun p ↦ cSpace * (barrierSRSpace p.1.1.2.n +
          Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length +
            1)) := by
  have hmi := (ComputableInLogSpace.fst (encPair encBits encSTCON) encUnary).comp
    (ComputableInLogSpace.fst (encPair (encPair encBits encSTCON) encUnary) encUnary)
  have hm := (ComputableInLogSpace.fst encBits encSTCON).comp hmi
  have hI := (ComputableInLogSpace.snd encBits encSTCON).comp hmi
  have hj := (ComputableInLogSpace.snd (encPair encBits encSTCON) encUnary).comp
    (ComputableInLogSpace.fst (encPair (encPair encBits encSTCON) encUnary) encUnary)
  have hv := ComputableInLogSpace.snd (encPair (encPair encBits encSTCON) encUnary) encUnary
  have hr : ComputableInLogSpace
      (fun p : ((List Bool × STCONInstance) × ℕ) × ℕ ↦ numFrames (psF p.1.1.1))
      (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary) encUnary :=
    computableInLogSpace_numFrames.comp (computableInLogSpace_psF.comp hm)
  have hq1 := ComputableInLogSpace.fst
    (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary) encUnary
  have hidx := ComputableInLogSpace.snd
    (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary) encUnary
  have hI' := hI.comp hq1
  have hn' := computableInLogSpace_stconNumVerts.comp hI'
  have hu := computableInLogSpace_decodeNatLt.comp
    (ComputableInLogSpace.pair hn'
      (computableInLogSpace_unframeExtractFrameBits.comp
        (ComputableInLogSpace.pair (computableInLogSpace_psF.comp (hm.comp hq1)) hidx)))
  have hmk : ComputableInLogSpace
      (fun q : (((List Bool × STCONInstance) × ℕ) × ℕ) × ℕ ↦
        (q.1.1.1.2,
          (decodeNatLt q.1.1.1.2.n (unframe (extractFrameBits (psF q.1.1.1.1) q.2)),
            (q.1.2, q.1.1.2))))
      (encPair (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary) encUnary)
      (encPair encSTCON (encPair encUnary (encPair encUnary encUnary))) :=
    ComputableInLogSpace.pair hI'
      (ComputableInLogSpace.pair hu (ComputableInLogSpace.pair (hv.comp hq1) (hj.comp hq1)))
  obtain ⟨pT, cS, h⟩ :=
    computableInTimeAndSpace_any_shortReach (instOf := fun p ↦ p.1.1.2) hr hmk fun _ _ ↦ rfl
  exact ⟨pT, cS, h⟩

private lemma computableInTimeAndSpace_inShellBits :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace inShellBits
        (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary) encBool
        (fun p ↦ pTime.eval
          (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length)
        (fun p ↦ cSpace * (barrierSRSpace p.1.1.2.n +
          Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length +
            1)) := by
  obtain ⟨pCov, cCov, hCov⟩ := computableInTimeAndSpace_inCoveredBits
  obtain ⟨pFr, cFr, hFr⟩ := computableInTimeAndSpace_inFrontierBits
  have hproj : ComputableInLogSpace
      (fun p : ((List Bool × STCONInstance) × ℕ) × ℕ ↦ (p.1.1, p.2))
      (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary)
      (encPair (encPair encBits encSTCON) encUnary) :=
    ComputableInLogSpace.pair
      ((ComputableInLogSpace.fst (encPair encBits encSTCON) encUnary).comp
        (ComputableInLogSpace.fst (encPair (encPair encBits encSTCON) encUnary) encUnary))
      (ComputableInLogSpace.snd (encPair (encPair encBits encSTCON) encUnary) encUnary)
  obtain ⟨pC1, cC1, hC1⟩ := computableInTimeAndSpace_comp_logSpace hproj hCov
  have hC1_inO : ComputableInO (fun p : ((List Bool × STCONInstance) × ℕ) × ℕ ↦
      inCoveredBits (p.1.1, p.2))
      (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary) encBool
      (fun p ↦ pC1.eval (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length)
      (fun p ↦ cC1 * (cCov * (barrierSRSpace p.1.1.2.n +
          Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length + 1) +
        Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length + 1)) :=
    ComputableInO.of_bounds hC1 2 (fun _ ↦ by omega) (fun p ↦ by
      set Lp := (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length
      have hlen : (encPair (encPair encBits encSTCON) encUnary (p.1.1, p.2)).length ≤ Lp := by
        simp only [Lp, length_encPair]; omega
      have hlog := natLog2_mono_bm hlen
      have h1 := Nat.mul_le_mul_left cCov
        (show barrierSRSpace p.1.1.2.n +
            Nat.log2 (encPair (encPair encBits encSTCON) encUnary (p.1.1, p.2)).length + 1 ≤
          barrierSRSpace p.1.1.2.n + Nat.log2 Lp + 1 by omega)
      have h2 := Nat.mul_le_mul_left cC1
        (show cCov * (barrierSRSpace p.1.1.2.n +
            Nat.log2 (encPair (encPair encBits encSTCON) encUnary (p.1.1, p.2)).length + 1) +
            Nat.log2 Lp + 1 ≤
          cCov * (barrierSRSpace p.1.1.2.n + Nat.log2 Lp + 1) + Nat.log2 Lp + 1 by omega)
      dsimp only [Function.comp_apply]; omega)
      (fun _ ↦ by simp [encBool_apply]; omega)
  have hFr_inO : ComputableInO inFrontierBits
      (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary) encBool
      (fun p ↦ pFr.eval (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length)
      (fun p ↦ cFr * (barrierSRSpace p.1.1.2.n +
        Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length + 1)) :=
    ComputableInO.of_bounds hFr 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by simp [encBool_apply]; omega)
  obtain ⟨cA, htmA, _⟩ := (hC1_inO.not'.and' hFr_inO).of_enc_eq (g := inShellBits) fun _ ↦ rfl
  refine ⟨Polynomial.C (cA + 1) * (pC1 + pFr + Polynomial.C 2),
    (cA + 1) * (cC1 * (cCov + 1) + cFr + 1),
    htmA.mono (fun p ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
      exact Nat.mul_le_mul (Nat.le_succ cA) (by omega))
      fun p ↦ ?_⟩
  dsimp only
  set U := barrierSRSpace p.1.1.2.n +
    Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length + 1
  have hU : U = barrierSRSpace p.1.1.2.n +
      Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length + 1 := rfl
  have h1 : cCov * U +
      Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary p).length + 1 ≤
      (cCov + 1) * U := by
    have : (cCov + 1) * U = cCov * U + U := by ring
    omega
  have h2 := (Nat.mul_le_mul_left cC1 h1).trans_eq (Nat.mul_assoc _ _ _).symm
  have h3 : (cC1 * (cCov + 1) + cFr + 1) * U = (cC1 * (cCov + 1)) * U + cFr * U + U := by ring
  exact (Nat.mul_le_mul (Nat.le_succ cA) (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm

/-- Polynomial-time, small-space binary-output computability of `shellSizeBits`. -/
theorem computableInTimeAndSpace_shellSizeBits :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace shellSizeBits
        (encPair (encPair encBits encSTCON) encUnary) encNat
        (fun p ↦ pTime.eval (encPair (encPair encBits encSTCON) encUnary p).length)
        (fun p ↦ cSpace * (barrierSRSpace p.1.2.n +
          Nat.log2 (encPair (encPair encBits encSTCON) encUnary p).length + 1)) := by
  have hr : ComputableInLogSpace (fun p : (List Bool × STCONInstance) × ℕ ↦ p.1.2.n)
      (encPair (encPair encBits encSTCON) encUnary) encUnary :=
    computableInLogSpace_stconNumVerts.comp
      ((ComputableInLogSpace.snd encBits encSTCON).comp
        (ComputableInLogSpace.fst (encPair encBits encSTCON) encUnary))
  obtain ⟨pSh, cSh, hSh⟩ := computableInTimeAndSpace_inShellBits
  obtain ⟨pCnt, cCnt, hCnt⟩ := computableInTimeAndSpace_countP_range
    (sMax := fun a ↦ cSh * (barrierSRSpace a.1.2.n +
      Nat.log2 (encPair (encPair encBits encSTCON) encUnary a).length + 4))
    hr hSh (fun a v hv ↦ by
      refine Nat.mul_le_mul_left cSh ?_
      have hn_le : a.1.2.n ≤ (encPair (encPair encBits encSTCON) encUnary a).length := by
        have h1 := (length_encSTCON_bounds a.1.2).1
        simp only [length_encPair]; omega
      have hlen : (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary (a, v)).length ≤
          4 * ((encPair (encPair encBits encSTCON) encUnary a).length + 1) := by
        rw [length_encPair, encUnary_apply, List.length_replicate]; dsimp only; omega
      have hlog := log2_le_of_le_four_mul_succ hlen
      dsimp only
      omega)
  refine ⟨pCnt, cCnt * (4 * cSh + 1), hCnt.mono (fun _ ↦ le_rfl) fun a ↦ ?_⟩
  set U := barrierSRSpace a.1.2.n +
    Nat.log2 (encPair (encPair encBits encSTCON) encUnary a).length + 1
  have h1 : barrierSRSpace a.1.2.n +
      Nat.log2 (encPair (encPair encBits encSTCON) encUnary a).length + 4 ≤ 4 * U := by
    have hU : U = barrierSRSpace a.1.2.n +
        Nat.log2 (encPair (encPair encBits encSTCON) encUnary a).length + 1 := rfl
    omega
  have h2 := (Nat.mul_le_mul_left cSh h1).trans_eq (by ring : cSh * (4 * U) = (4 * cSh) * U)
  have h3 : (4 * cSh + 1) * U = (4 * cSh) * U + U := by ring
  have hU : U = barrierSRSpace a.1.2.n +
      Nat.log2 (encPair (encPair encBits encSTCON) encUnary a).length + 1 := rfl
  exact (Nat.mul_le_mul_left cCnt (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm

/-! ### 3. Small-Space Ratio-Minimizer Fold (`bestTripleBits` and `bestJFrame`) -/

private abbrev encTrip : (ℕ × (ℕ × ℕ)) ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

private def chooseTriple (p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) : ℕ × (ℕ × ℕ) :=
  if decide (p.1.1 = 0) then p.2
  else if decide (p.2.2.1 * p.1.2.2 ≤ p.1.2.1 * p.2.2.2) then p.2
  else p.1

private lemma chooseTriple_eq_barrierBestStep (S : ℕ → ℕ) (acc : ℕ × (ℕ × ℕ)) (t : ℕ) :
    chooseTriple (acc, (t + 1, S (t + 1), S t)) = barrierBestStep S acc t := by
  dsimp only [chooseTriple]
  rw [barrierBestStep_eq_ite]
  by_cases h1 : acc.1 = 0 <;> by_cases h2 : S (t + 1) * acc.2.2 ≤ acc.2.1 * S t <;> simp [h1, h2]

private lemma computableInDegree_chooseTriple :
    ComputableInDegree chooseTriple (encPair encTrip encTrip) encTrip 3 1 := by
  have h1 := ComputableInDegree.fst encTrip encTrip
  have h2 := ComputableInDegree.snd encTrip encTrip
  have hbj : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ p.1.1)
      (encPair encTrip encTrip) encNat 1 1 :=
    h1.comp_le (ComputableInDegree.fst encNat (encPair encNat encNat)) (by decide) (by decide)
  have h1s : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ p.1.2)
      (encPair encTrip encTrip) (encPair encNat encNat) 1 1 :=
    h1.comp_le (ComputableInDegree.snd encNat (encPair encNat encNat)) (by decide) (by decide)
  have h2s : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ p.2.2)
      (encPair encTrip encTrip) (encPair encNat encNat) 1 1 :=
    h2.comp_le (ComputableInDegree.snd encNat (encPair encNat encNat)) (by decide) (by decide)
  have hbn : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ p.1.2.1)
      (encPair encTrip encTrip) encNat 1 1 :=
    h1s.comp_le (ComputableInDegree.fst encNat encNat) (by decide) (by decide)
  have hbd : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ p.1.2.2)
      (encPair encTrip encTrip) encNat 1 1 :=
    h1s.comp_le (ComputableInDegree.snd encNat encNat) (by decide) (by decide)
  have hnum : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ p.2.2.1) (encPair encTrip encTrip) encNat 1 1 :=
    h2s.comp_le (ComputableInDegree.fst encNat encNat) (by decide) (by decide)
  have hden : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ p.2.2.2) (encPair encTrip encTrip) encNat 1 1 :=
    h2s.comp_le (ComputableInDegree.snd encNat encNat) (by decide) (by decide)
  have h0 : ComputableInDegree
      (fun _ : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ (0 : ℕ)) (encPair encTrip encTrip) encNat 1 1 :=
    (ComputableInDegree.const 0).mono (by decide) (by decide)
  have hc1 : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ decide (p.1.1 = 0))
      (encPair encTrip encTrip) encBool 1 1 :=
    (hbj.prod_le (d := 1) (e := 1) h0 (by decide) (by decide)).comp_le
      ComputableInDegree.natEq (by decide) (by decide)
  have hlhs : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ p.2.2.1 * p.1.2.2)
      (encPair encTrip encTrip) encNat 3 1 :=
    (hnum.prod_le (d := 1) (e := 1) hbd (by decide) (by decide)).comp_le
      computableInDegree_mul (by decide) (by decide)
  have hrhs : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦ p.1.2.1 * p.2.2.2)
      (encPair encTrip encTrip) encNat 3 1 :=
    (hbn.prod_le (d := 1) (e := 1) hden (by decide) (by decide)).comp_le
      computableInDegree_mul (by decide) (by decide)
  have hc2 : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦
        decide (p.2.2.1 * p.1.2.2 ≤ p.1.2.1 * p.2.2.2))
      (encPair encTrip encTrip) encBool 3 1 :=
    (hlhs.prod_le (d := 3) (e := 1) hrhs (by decide) (by decide)).comp_le
      ComputableInDegree.natLe (by decide) (by decide)
  have hinner : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) ↦
        if decide (p.2.2.1 * p.1.2.2 ≤ p.1.2.1 * p.2.2.2) then p.2 else p.1)
      (encPair encTrip encTrip) encTrip 3 1 :=
    ComputableInDegree.ite_le hc2 h2 h1 (by decide) (by decide)
  exact ComputableInDegree.ite_le hc1 h2 hinner (by decide) (by decide)

private def decTrip (I : STCONInstance) (acc : List Bool) : ℕ × (ℕ × ℕ) :=
  (min (decodeNatLt (I.n + 1) (unframe acc)) I.n,
    (min (decodeNatLt (I.n + 1) (unframe (dropFrame acc))) I.n,
      min (decodeNatLt (I.n + 1) (dropFrame (dropFrame acc))) I.n))

private lemma decTrip_encTrip {I : STCONInstance} {tr : ℕ × (ℕ × ℕ)}
    (h1 : tr.1 ≤ I.n) (h2 : tr.2.1 ≤ I.n) (h3 : tr.2.2 ≤ I.n) :
    decTrip I (encTrip tr) = tr := by
  rcases tr with ⟨a, b, c⟩
  simp only [decTrip, encTrip, encPair_apply, unframe_frame_append, dropFrame_frame_append,
    decodeNatLt_encNat (Nat.lt_succ_of_le h1), decodeNatLt_encNat (Nat.lt_succ_of_le h2),
    decodeNatLt_encNat (Nat.lt_succ_of_le h3), Nat.min_eq_left h1, Nat.min_eq_left h2,
    Nat.min_eq_left h3]

private lemma length_encTrip_le (tr : ℕ × (ℕ × ℕ)) {B : ℕ}
    (h1 : tr.1 ≤ B) (h2 : tr.2.1 ≤ B) (h3 : tr.2.2 ≤ B) :
    (encTrip tr).length ≤ (Nat.log2 B + 1) * 6 + 10 := by
  simp only [encTrip, length_encPair]
  have e1 := length_encNat_le_log2 h1
  have e2 := length_encNat_le_log2 h2
  have e3 := length_encNat_le_log2 h3
  omega

private def bestStepBits (q : (List Bool × (List Bool × STCONInstance)) × ℕ) : List Bool :=
  encTrip (chooseTriple (decTrip q.1.2.2 q.1.1,
    (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1), shellSizeBits (q.1.2, q.2))))

private lemma length_bestStepBits_le (q : (List Bool × (List Bool × STCONInstance)) × ℕ) :
    (bestStepBits q).length ≤ (Nat.log2 q.1.2.2.n + 1) * 6 + 10 := by
  dsimp only [bestStepBits, chooseTriple]
  split_ifs
  · exact length_encTrip_le _ (Nat.min_le_right _ _) (shellSizeBits_le _) (shellSizeBits_le _)
  · exact length_encTrip_le _ (Nat.min_le_right _ _) (shellSizeBits_le _) (shellSizeBits_le _)
  · exact length_encTrip_le _ (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)

/-- Bit-level realization of `barrierBestTriple` as a small-space fold over `bbrsBlocks I.n`. -/
def bestTripleBits (p : List Bool × STCONInstance) : List Bool :=
  (List.range (bbrsBlocks p.2.n)).foldl (fun acc t ↦ bestStepBits ((acc, p), t))
    (encTrip (0, 0, 0))

/-- Framed binary encoding of the ratio-minimizing radius `j*`. -/
@[expose] def bestJFrame (p : List Bool × STCONInstance) : List Bool :=
  frame (unframe (bestTripleBits p))

/-- Characterization of `bestJFrame` as the framed first field of `bestTripleBits`. -/
theorem bestJFrame_eq_frame_unframe (p : List Bool × STCONInstance) :
    bestJFrame p = frame (unframe (bestTripleBits p)) := rfl

/-- Universal bit-length bound on `bestTripleBits`. -/
theorem length_bestTripleBits_le (p : List Bool × STCONInstance) :
    (bestTripleBits p).length ≤ (Nat.log2 p.2.n + 1) * 6 + 10 := by
  dsimp only [bestTripleBits]
  have haux : ∀ k : ℕ,
      ((List.range k).foldl (fun acc t ↦ bestStepBits ((acc, p), t))
        (encTrip (0, 0, 0))).length ≤ (Nat.log2 p.2.n + 1) * 6 + 10 := by
    intro k
    cases k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      exact length_encTrip_le _ (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    | succ k' =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact length_bestStepBits_le _
  exact haux _

/-- Agreement between `bestTripleBits` and `barrierBestTriple`, plus the block-horizon bound. -/
theorem bestTripleBits_eq (I : STCONInstance) (ph : Bool) (jBits : List Bool)
    {histU histR frontier : List ℕ} (hlen : histU.length = histR.length)
    (hu : ∀ u ∈ histU, u < I.n) (hr : ∀ r ∈ histR, r < I.n)
    (hf : ∀ u ∈ frontier, u < I.n) :
    let m := encPhaseState ph jBits (encList encNat histU) (encList encNat histR)
      (encList encNat frontier)
    bestTripleBits (m, I) =
      encPair encNat (encPair encNat encNat) (barrierBestTriple I histU histR frontier) ∧
    (barrierBestTriple I histU histR frontier).1 ≤ bbrsBlocks I.n := by
  set m := encPhaseState ph jBits (encList encNat histU) (encList encNat histR)
    (encList encNat frontier)
  set S := barrierShellSize I histU histR frontier
  have hS_le : ∀ j, S j ≤ I.n := fun j ↦ (List.countP_le_length).trans (by simp)
  have haux : ∀ k ≤ bbrsBlocks I.n,
      let tr := (List.range k).foldl (barrierBestStep S) (0, 0, 0)
      (List.range k).foldl (fun acc t ↦ bestStepBits ((acc, (m, I)), t)) (encTrip (0, 0, 0)) =
        encTrip tr ∧ tr.1 ≤ k ∧ tr.2.1 ≤ I.n ∧ tr.2.2 ≤ I.n := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨rfl, le_rfl, Nat.zero_le _, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨hfold, h1, h2, h3⟩ := ih (Nat.le_of_succ_le hk)
      set tr := (List.range k).foldl (barrierBestStep S) (0, 0, 0)
      have hfold_l : (List.range (k + 1)).foldl (fun acc t ↦ bestStepBits ((acc, (m, I)), t))
          (encTrip (0, 0, 0)) = bestStepBits ((encTrip tr, (m, I)), k) := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold]
      have hfold_r : (List.range (k + 1)).foldl (barrierBestStep S) (0, 0, 0) =
          barrierBestStep S tr k := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hfold_l, hfold_r]
      have hk1_le : k + 1 ≤ I.n := hk.trans (bbrsBlocks_le_self I.n_pos)
      have htr1 : tr.1 ≤ I.n := h1.trans (Nat.le_of_succ_le hk1_le)
      have hstep_eq : bestStepBits ((encTrip tr, (m, I)), k) =
          encTrip (barrierBestStep S tr k) := by
        dsimp only [bestStepBits]
        rw [decTrip_encTrip htr1 h2 h3, Nat.min_eq_left hk1_le,
          shellSizeBits_eq I ph jBits hlen hu hr hf (k + 1),
          shellSizeBits_eq I ph jBits hlen hu hr hf k,
          chooseTriple_eq_barrierBestStep]
      refine ⟨hstep_eq, ?_⟩
      rw [barrierBestStep_eq_ite]
      split_ifs
      · exact ⟨le_rfl, hS_le (k + 1), hS_le k⟩
      · exact ⟨Nat.le_succ_of_le h1, h2, h3⟩
  obtain ⟨heq, h1, _, _⟩ := haux (bbrsBlocks I.n) le_rfl
  exact ⟨heq, h1⟩

private lemma computableInTimeAndSpace_bestStepBits :
    ∃ (pSt : Polynomial ℕ) (cSt : ℕ),
      ComputableInTimeAndSpace bestStepBits
        (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encBits
        (fun q ↦ pSt.eval
          (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
        (fun q ↦ cSt * (barrierSRSpace q.1.2.2.n + (Nat.log2 q.1.2.2.n + 1) ^ 3 +
          Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length +
            1)) := by
  have hacc := (ComputableInLogSpace.fst encBits (encPair encBits encSTCON)).comp
    (ComputableInLogSpace.fst (encPair encBits (encPair encBits encSTCON)) encUnary)
  have hmi := (ComputableInLogSpace.snd encBits (encPair encBits encSTCON)).comp
    (ComputableInLogSpace.fst (encPair encBits (encPair encBits encSTCON)) encUnary)
  have hI := (ComputableInLogSpace.snd encBits encSTCON).comp hmi
  have hn := computableInLogSpace_stconNumVerts.comp hI
  have hn1 := ComputableInLogSpace.unaryAdd hn (ComputableInLogSpace.const 1)
  have ht := ComputableInLogSpace.snd (encPair encBits (encPair encBits encSTCON)) encUnary
  have hdec_log : ComputableInLogSpace
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦ decTrip q.1.2.2 q.1.1)
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encTrip := by
    have hbj := ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryMin
        (computableInLogSpace_decodeNatLt.comp
          (ComputableInLogSpace.pair hn1 (ComputableInLogSpace.unframe.comp hacc))) hn)
    have hbn := ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryMin
        (computableInLogSpace_decodeNatLt.comp
          (ComputableInLogSpace.pair hn1
            (ComputableInLogSpace.unframe.comp (computableInLogSpace_dropFrame.comp hacc)))) hn)
    have hbd := ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryMin
        (computableInLogSpace_decodeNatLt.comp
          (ComputableInLogSpace.pair hn1
            (computableInLogSpace_dropFrame.comp (computableInLogSpace_dropFrame.comp hacc)))) hn)
    exact ComputableInLogSpace.pair hbj (ComputableInLogSpace.pair hbn hbd)
  have ht1_log : ComputableInLogSpace
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦ min (q.2 + 1) q.1.2.2.n)
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encNat :=
    ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryMin
        (ComputableInLogSpace.unaryAdd ht (ComputableInLogSpace.const 1)) hn)
  obtain ⟨pDec, cDec, hDec⟩ := computableInTimeAndSpace_of_logSpace hdec_log
  obtain ⟨pT1, cT1, hT1⟩ := computableInTimeAndSpace_of_logSpace ht1_log
  obtain ⟨pSz, cSz, hSz⟩ := computableInTimeAndSpace_shellSizeBits
  have harg1 : ComputableInLogSpace
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦ (q.1.2, q.2 + 1))
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary)
      (encPair (encPair encBits encSTCON) encUnary) :=
    ComputableInLogSpace.pair hmi (ComputableInLogSpace.unaryAdd ht (ComputableInLogSpace.const 1))
  have harg0 : ComputableInLogSpace
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦ (q.1.2, q.2))
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary)
      (encPair (encPair encBits encSTCON) encUnary) :=
    ComputableInLogSpace.pair hmi ht
  obtain ⟨pN, cN, hN⟩ := computableInTimeAndSpace_comp_logSpace harg1 hSz
  obtain ⟨pD, cD, hD⟩ := computableInTimeAndSpace_comp_logSpace harg0 hSz
  have hlog_n_le : ∀ q : (List Bool × (List Bool × STCONInstance)) × ℕ,
      Nat.log2 q.1.2.2.n ≤
        Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length := by
    intro q
    apply natLog2_mono_bm
    have h1 := (length_encSTCON_bounds q.1.2.2).1
    simp only [length_encPair]; omega
  have harg1_log : ∀ q : (List Bool × (List Bool × STCONInstance)) × ℕ,
      Nat.log2 (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2 + 1)).length ≤
        Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1 := by
    intro q
    apply log2_le_of_le_succ
    simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have harg0_log : ∀ q : (List Bool × (List Bool × STCONInstance)) × ℕ,
      Nat.log2 (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2)).length ≤
        Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length := by
    intro q
    apply natLog2_mono_bm
    simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hDec_inO : ComputableInO
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦ decTrip q.1.2.2 q.1.1)
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encTrip
      (fun q ↦ pDec.eval (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
      (fun q ↦ (cDec + 16) *
        (Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hDec 2 (fun _ ↦ by omega)
      (fun q ↦ by
        have := Nat.mul_le_mul_right
          (Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)
          (show cDec ≤ cDec + 16 by omega)
        omega)
      (fun q ↦ by
        have hlen := length_encTrip_le (decTrip q.1.2.2 q.1.1) (B := q.1.2.2.n)
          (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
        have hlog := hlog_n_le q
        have h16 := Nat.mul_le_mul_right
          (Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)
          (show 16 ≤ cDec + 16 by omega)
        omega)
  have hT1_inO : ComputableInO
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦ min (q.2 + 1) q.1.2.2.n)
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encNat
      (fun q ↦ pT1.eval (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
      (fun q ↦ (cT1 + 2) *
        (Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hT1 2 (fun _ ↦ by omega)
      (fun q ↦ by
        have := Nat.mul_le_mul_right
          (Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)
          (show cT1 ≤ cT1 + 2 by omega)
        omega)
      (fun q ↦ by
        have hlen := length_encNat_le_log2 (Nat.min_le_right (q.2 + 1) q.1.2.2.n)
        have hlog := hlog_n_le q
        have h2 := Nat.mul_le_mul_right
          (Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)
          (show 2 ≤ cT1 + 2 by omega)
        omega)
  have hN_inO : ComputableInO
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦
        shellSizeBits (q.1.2, q.2 + 1))
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encNat
      (fun q ↦ pN.eval (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
      (fun q ↦ (cN * (2 * cSz + 1) + 2) * (barrierSRSpace q.1.2.2.n +
        Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hN 2 (fun _ ↦ by omega)
      (fun q ↦ by
        set Lq := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
        set U := barrierSRSpace q.1.2.2.n + Nat.log2 Lq + 1
        have hU : U = barrierSRSpace q.1.2.2.n + Nat.log2 Lq + 1 := rfl
        have ha : Nat.log2 (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2 + 1)).length ≤
            Nat.log2 Lq + 1 := harg1_log q
        have h1 : barrierSRSpace q.1.2.2.n +
            Nat.log2 (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2 + 1)).length + 1 ≤
            2 * U := by omega
        have h2 := (Nat.mul_le_mul_left cSz h1).trans_eq (by ring : cSz * (2 * U) = (2 * cSz) * U)
        have h3 : (2 * cSz + 1) * U = (2 * cSz) * U + U := by ring
        have h4 : cSz * (barrierSRSpace q.1.2.2.n +
            Nat.log2 (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2 + 1)).length + 1) +
            Nat.log2 Lq + 1 ≤ (2 * cSz + 1) * U := by omega
        have h5 := (Nat.mul_le_mul_left cN h4).trans_eq (Nat.mul_assoc _ _ _).symm
        have h6 : (cN * (2 * cSz + 1) + 2) * U = (cN * (2 * cSz + 1)) * U + 2 * U := by ring
        dsimp only [Function.comp_apply]; omega)
      (fun q ↦ by
        have hlen : (encNat (shellSizeBits (q.1.2, q.2 + 1))).length ≤ Nat.log2 q.1.2.2.n + 1 :=
          length_encNat_le_log2 (shellSizeBits_le (q.1.2, q.2 + 1))
        have hlog := hlog_n_le q
        have h2 := Nat.mul_le_mul_right
          (barrierSRSpace q.1.2.2.n +
            Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)
          (show 2 ≤ cN * (2 * cSz + 1) + 2 by omega)
        omega)
  have hD_inO : ComputableInO
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦ shellSizeBits (q.1.2, q.2))
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encNat
      (fun q ↦ pD.eval (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
      (fun q ↦ (cD * (cSz + 1) + 2) * (barrierSRSpace q.1.2.2.n +
        Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hD 2 (fun _ ↦ by omega)
      (fun q ↦ by
        set Lq := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
        set U := barrierSRSpace q.1.2.2.n + Nat.log2 Lq + 1
        have hU : U = barrierSRSpace q.1.2.2.n + Nat.log2 Lq + 1 := rfl
        have ha : Nat.log2 (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2)).length ≤
            Nat.log2 Lq := harg0_log q
        have h1 := Nat.mul_le_mul_left cSz (show barrierSRSpace q.1.2.2.n +
          Nat.log2 (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2)).length + 1 ≤ U by
          omega)
        have h2 : (cSz + 1) * U = cSz * U + U := by ring
        have h3 : cSz * (barrierSRSpace q.1.2.2.n +
            Nat.log2 (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2)).length + 1) +
            Nat.log2 Lq + 1 ≤ (cSz + 1) * U := by omega
        have h4 := (Nat.mul_le_mul_left cD h3).trans_eq (Nat.mul_assoc _ _ _).symm
        have h5 : (cD * (cSz + 1) + 2) * U = (cD * (cSz + 1)) * U + 2 * U := by ring
        dsimp only [Function.comp_apply]; omega)
      (fun q ↦ by
        have hlen : (encNat (shellSizeBits (q.1.2, q.2))).length ≤ Nat.log2 q.1.2.2.n + 1 :=
          length_encNat_le_log2 (shellSizeBits_le (q.1.2, q.2))
        have hlog := hlog_n_le q
        have h2 := Nat.mul_le_mul_right
          (barrierSRSpace q.1.2.2.n +
            Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)
          (show 2 ≤ cD * (cSz + 1) + 2 by omega)
        omega)
  obtain ⟨cPr, hPr, _⟩ := hDec_inO.prod (hT1_inO.prod (hN_inO.prod hD_inO))
  obtain ⟨cCh, hCh, _⟩ := computableInDegree_chooseTriple.inO
  obtain ⟨cCmp, hCmp⟩ := hPr.comp_space hCh
  set K_pr := (cPr + 1) * (cDec + cT1 + cN * (2 * cSz + 1) + cD * (cSz + 1) + 24)
  let pPr : Polynomial ℕ := Polynomial.C (cPr + 1) * (pDec + pT1 + pN + pD + Polynomial.C 4)
  let pMid : Polynomial ℕ := Polynomial.C cCh *
    ((Polynomial.C 51 * (Polynomial.X + Polynomial.C 1)) ^ 3 + Polynomial.C 1)
  let pSp : Polynomial ℕ := Polynomial.C K_pr *
    (Polynomial.C 3 * (Polynomial.X + Polynomial.C 1) ^ 2 + Polynomial.X + Polynomial.C 1) +
    pMid + Polynomial.C 55 * (Polynomial.X + Polynomial.C 2)
  let pSt : Polynomial ℕ := Polynomial.C cCmp *
    ((pMid + Polynomial.C 1) * (pPr + Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) ^ 2 *
      (pSp + Polynomial.C 1) ^ 3)
  have hmid_len : ∀ q : (List Bool × (List Bool × STCONInstance)) × ℕ,
      (encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
        (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
          shellSizeBits (q.1.2, q.2)))).length ≤ 50 * (Nat.log2 q.1.2.2.n + 1) := by
    intro q
    rw [length_encPair]
    dsimp only
    have h1 := length_encTrip_le (decTrip q.1.2.2 q.1.1) (B := q.1.2.2.n)
      (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have h2 := length_encTrip_le
      (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1), shellSizeBits (q.1.2, q.2))
      (B := q.1.2.2.n) (Nat.min_le_right _ _) (shellSizeBits_le _) (shellSizeBits_le _)
    omega
  have hPr_ts : ∀ q : (List Bool × (List Bool × STCONInstance)) × ℕ,
      let L := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
      cPr * (pDec.eval L + (pT1.eval L + (pN.eval L + pD.eval L)) + 1) ≤ pPr.eval L ∧
      cPr * ((cDec + 16) * (Nat.log2 L + 1) + ((cT1 + 2) * (Nat.log2 L + 1) +
          ((cN * (2 * cSz + 1) + 2) * (barrierSRSpace q.1.2.2.n + Nat.log2 L + 1) +
            (cD * (cSz + 1) + 2) * (barrierSRSpace q.1.2.2.n + Nat.log2 L + 1))) + 1) ≤
        K_pr * (barrierSRSpace q.1.2.2.n + Nat.log2 L + 1) := by
    intro q; dsimp only
    set L := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
    refine ⟨?_, ?_⟩
    · simp only [pPr, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
      exact Nat.mul_le_mul (Nat.le_succ cPr) (by omega)
    · set U := barrierSRSpace q.1.2.2.n + Nat.log2 L + 1
      have hU : U = barrierSRSpace q.1.2.2.n + Nat.log2 L + 1 := rfl
      have hLU : Nat.log2 L + 1 ≤ U := by omega
      have h1 := Nat.mul_le_mul_left (cDec + 16) hLU
      have h2 := Nat.mul_le_mul_left (cT1 + 2) hLU
      have hdist : (cDec + cT1 + cN * (2 * cSz + 1) + cD * (cSz + 1) + 24) * U =
          (cDec + 16) * U + (cT1 + 2) * U + (cN * (2 * cSz + 1) + 2) * U +
          (cD * (cSz + 1) + 2) * U + 2 * U := by ring
      dsimp only [K_pr]
      exact (Nat.mul_le_mul (Nat.le_succ cPr) (by omega)).trans_eq
        (Nat.mul_assoc _ _ _).symm
  have hCmpMono : ComputableInTimeAndSpace
      (chooseTriple ∘ fun a : (List Bool × (List Bool × STCONInstance)) × ℕ ↦
        (decTrip a.1.2.2 a.1.1, (min (a.2 + 1) a.1.2.2.n,
          shellSizeBits (a.1.2, a.2 + 1), shellSizeBits (a.1.2, a.2))))
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encTrip
      (fun q ↦ pSt.eval (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
      (fun q ↦ (cCmp + 1) * (K_pr + cCh * 132652 + 57) *
        (barrierSRSpace q.1.2.2.n + (Nat.log2 q.1.2.2.n + 1) ^ 3 +
          Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length +
            1)) := by
    refine hCmp.mono (fun q ↦ ?_) (fun q ↦ ?_)
    · set L := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
      have hlogn : Nat.log2 q.1.2.2.n + 1 ≤ L + 1 := by
        have := (hlog_n_le q).trans (Nat.log2_le_self L); omega
      have hsr_le : barrierSRSpace q.1.2.2.n ≤ 3 * (L + 1) ^ 2 := by
        have hn_le : q.1.2.2.n ≤ L := by
          have := (length_encSTCON_bounds q.1.2.2).1
          simp only [L, length_encPair]; omega
        have hr_le := (bbrsDepth_le_log2 q.1.2.2.n).trans (Nat.log2_le_self q.1.2.2.n)
        have hb_le := bbrsBlocks_le_self q.1.2.2.n_pos
        have hq_le := bbrsBlockSize_le_self q.1.2.2.n_pos
        calc barrierSRSpace q.1.2.2.n
            ≤ (L + 1) * (3 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
          _ = 3 * (L + 1) ^ 2 := by ring
      have hmid_L : (encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
          (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
            shellSizeBits (q.1.2, q.2)))).length + 1 ≤ 51 * (L + 1) := by
        have := hmid_len q; omega
      have hCh_le : cCh * (((encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
          (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
            shellSizeBits (q.1.2, q.2)))).length + 1) ^ 3 + 1) ≤ pMid.eval L := by
        simp only [pMid, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        exact Nat.mul_le_mul_left cCh (Nat.add_le_add_right (Nat.pow_le_pow_left hmid_L 3) 1)
      have heL : (encNat (L + 1)).length ≤ L + 2 :=
        (length_encNat_le_log2 (le_refl (L + 1))).trans
          (Nat.add_le_add_right (Nat.log2_le_self _) 1)
      have heM : (encNat ((encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
          (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
            shellSizeBits (q.1.2, q.2)))).length + 1)).length ≤ 51 * (L + 1) + 1 :=
        (length_encNat_le_log2 hmid_L).trans (Nat.add_le_add_right (Nat.log2_le_self _) 1)
      have hpr_s : cPr * ((cDec + 16) * (Nat.log2 L + 1) + ((cT1 + 2) * (Nat.log2 L + 1) +
          ((cN * (2 * cSz + 1) + 2) * (barrierSRSpace q.1.2.2.n + Nat.log2 L + 1) +
            (cD * (cSz + 1) + 2) * (barrierSRSpace q.1.2.2.n + Nat.log2 L + 1))) + 1) ≤
          K_pr * (3 * (L + 1) ^ 2 + L + 1) :=
        (hPr_ts q).2.trans (Nat.mul_le_mul_left K_pr (by
          change barrierSRSpace q.1.2.2.n + Nat.log2 L + 1 ≤ 3 * (L + 1) ^ 2 + L + 1
          have := Nat.log2_le_self L; omega))
      have hpr_t : cPr * (pDec.eval L + (pT1.eval L + (pN.eval L + pD.eval L)) + 1) ≤
          pPr.eval L := (hPr_ts q).1
      have hsp_all : cPr * ((cDec + 16) * (Nat.log2 L + 1) + ((cT1 + 2) * (Nat.log2 L + 1) +
          ((cN * (2 * cSz + 1) + 2) * (barrierSRSpace q.1.2.2.n + Nat.log2 L + 1) +
            (cD * (cSz + 1) + 2) * (barrierSRSpace q.1.2.2.n + Nat.log2 L + 1))) + 1) +
          cCh * (((encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
            (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
              shellSizeBits (q.1.2, q.2)))).length + 1) ^ 3 + 1) + (encNat (L + 1)).length +
          (encNat ((encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
            (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
              shellSizeBits (q.1.2, q.2)))).length + 1)).length + 1 ≤ pSp.eval L + 1 := by
        simp only [pSp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      dsimp only [Function.comp_apply, encTrip, pSt] at hCh_le hpr_t hsp_all ⊢
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      gcongr
    · set L := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
      set N := Nat.log2 q.1.2.2.n + 1
      set U := barrierSRSpace q.1.2.2.n + N ^ 3 + Nat.log2 L + 1
      have hN : N = Nat.log2 q.1.2.2.n + 1 := rfl
      have hU : U = barrierSRSpace q.1.2.2.n + N ^ 3 + Nat.log2 L + 1 := rfl
      have hNU : N ≤ U := by
        have h1 : N ≤ N ^ 3 := by
          have : 1 ≤ N := by omega
          calc N = N * 1 * 1 := by ring
            _ ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul_left N this) this
            _ = N ^ 3 := by ring
        omega
      have hmid_N : (encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
          (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
            shellSizeBits (q.1.2, q.2)))).length + 1 ≤ 51 * N := by
        have := hmid_len q; omega
      have hCh_U : cCh * (((encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
          (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
            shellSizeBits (q.1.2, q.2)))).length + 1) ^ 3 + 1) ≤ (cCh * 132652) * U := by
        have hpow : ((encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
            (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
              shellSizeBits (q.1.2, q.2)))).length + 1) ^ 3 ≤ 132651 * N ^ 3 := by
          calc _ ≤ (51 * N) ^ 3 := Nat.pow_le_pow_left hmid_N 3
            _ = 132651 * N ^ 3 := by ring
        have h1 : ((encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
            (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
              shellSizeBits (q.1.2, q.2)))).length + 1) ^ 3 + 1 ≤ 132652 * U := by
          have : 132652 * U = 132651 * U + U := by ring
          have : 132651 * N ^ 3 ≤ 132651 * U := Nat.mul_le_mul_left 132651 (by omega)
          omega
        exact (Nat.mul_le_mul_left cCh h1).trans_eq (Nat.mul_assoc _ _ _).symm
      have hPr_U := (hPr_ts q).2.trans
        (Nat.mul_le_mul_left K_pr (show barrierSRSpace q.1.2.2.n + Nat.log2 L + 1 ≤ U by omega))
      have heL : (encNat (L + 1)).length ≤ 2 * U := by
        have := length_encNat_le_log2_add_two (j := L + 1) (N := L) (le_refl _)
        omega
      have heM : (encNat ((encPair encTrip encTrip (decTrip q.1.2.2 q.1.1,
          (min (q.2 + 1) q.1.2.2.n, shellSizeBits (q.1.2, q.2 + 1),
            shellSizeBits (q.1.2, q.2)))).length + 1)).length ≤ 52 * U := by
        have h1 := (length_encNat_le_log2 hmid_N).trans
          (Nat.add_le_add_right (Nat.log2_le_self _) 1)
        omega
      have hdist : (K_pr + cCh * 132652 + 57) * U = K_pr * U + (cCh * 132652) * U + 57 * U := by
        ring
      dsimp only [Function.comp_apply, encTrip] at hPr_U hCh_U heM ⊢
      exact (Nat.mul_le_mul (Nat.le_succ cCmp) (by omega)).trans_eq
        (Nat.mul_assoc _ _ _).symm
  obtain ⟨k_m, Q_m, hfin_m, tm_m, htm_m⟩ := hCmpMono
  exact ⟨pSt, (cCmp + 1) * (K_pr + cCh * 132652 + 57), k_m, Q_m, hfin_m, tm_m, htm_m⟩

/-- Polynomial-time, small-space computability of `bestJFrame`. -/
theorem computableInTimeAndSpace_bestJFrame :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace bestJFrame (encPair encBits encSTCON) encBits
        (fun p ↦ pTime.eval (encPair encBits encSTCON p).length)
        (fun p ↦ cSpace * (barrierSRSpace p.2.n + (Nat.log2 p.2.n + 1) ^ 3 +
          Nat.log2 (encPair encBits encSTCON p).length + 1)) := by
  obtain ⟨pSt, cSt, hSt⟩ := computableInTimeAndSpace_bestStepBits
  have hI_mi := ComputableInLogSpace.snd encBits encSTCON
  have hn_mi := computableInLogSpace_stconNumVerts.comp hI_mi
  have hr_fold : ComputableInLogSpace (fun p : List Bool × STCONInstance ↦ bbrsBlocks p.2.n)
      (encPair encBits encSTCON) encUnary :=
    computableInLogSpace_bbrsBlocks hn_mi fun p ↦ p.2.n_pos
  let accB (p : List Bool × STCONInstance) : ℕ := (Nat.log2 p.2.n + 1) * 6 + 10
  have haccB_log : ComputableInLogSpace accB (encPair encBits encSTCON) encUnary :=
    ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryMulConst 6
        (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryLog2 hn_mi)
          (ComputableInLogSpace.const 1)))
      (ComputableInLogSpace.const 10)
  obtain ⟨pR_f, hpR_f⟩ := exists_poly_length_of_logSpace hr_fold
  obtain ⟨pAcc_f, hpAcc_f⟩ := exists_poly_length_of_logSpace haccB_log
  obtain ⟨C_Q, _, hCQ⟩ := exists_log_poly_bound_bm
    (Polynomial.C 4 * pAcc_f + Polynomial.C 2 * Polynomial.X + pR_f + Polynomial.C 16)
  obtain ⟨pFold, cFold, hFold⟩ := computableInTimeAndSpace_foldRange
    (r := fun p : List Bool × STCONInstance ↦ bbrsBlocks p.2.n)
    (accBound := accB) (initAcc := encTrip (0, 0, 0)) (fStep := bestStepBits)
    (sMax := fun p ↦ cSt * (barrierSRSpace p.2.n + (Nat.log2 p.2.n + 1) ^ 3 +
      C_Q * (Nat.log2 (encPair encBits encSTCON p).length + 1)))
    hr_fold haccB_log hSt
    (fun p ↦ length_encTrip_le _ (B := p.2.n) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    (fun p k _ ↦ length_bestStepBits_le _)
    (fun p k hk ↦ by
      refine Nat.mul_le_mul_left cSt ?_
      set prev := (List.range k).foldl (fun acc t ↦ bestStepBits ((acc, p), t))
        (encTrip (0, 0, 0))
      have hacc_k : prev.length ≤ accB p := by
        cases k with
        | zero =>
          exact length_encTrip_le _ (B := p.2.n) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        | succ k' =>
          dsimp only [prev]
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact length_bestStepBits_le _
      have hr_le : bbrsBlocks p.2.n ≤ pR_f.eval (encPair encBits encSTCON p).length := by
        simpa [encUnary_apply] using hpR_f p
      have hacc_le : accB p ≤ pAcc_f.eval (encPair encBits encSTCON p).length := by
        simpa [encUnary_apply] using hpAcc_f p
      have hq_le : (encPair (encPair encBits (encPair encBits encSTCON)) encUnary
          ((prev, p), k)).length ≤
          (Polynomial.C 4 * pAcc_f + Polynomial.C 2 * Polynomial.X + pR_f +
            Polynomial.C 16).eval (encPair encBits encSTCON p).length + 1 := by
        rw [length_encPair, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hlog := (Nat.add_le_add_right (natLog2_mono_bm hq_le) 1).trans
        (hCQ (encPair encBits encSTCON p).length).2
      dsimp only
      omega)
  have hfr_log : ComputableInLogSpace (fun w : List Bool ↦ frame (unframe w)) encBits encBits :=
    ComputableInLogSpace.frame.comp ComputableInLogSpace.unframe
  obtain ⟨pFr, cFr, hFr_ts⟩ := computableInTimeAndSpace_of_logSpace hfr_log
  obtain ⟨cComp, hComp⟩ := hFold.comp_space hFr_ts
  obtain ⟨C_A, _, hCA⟩ := exists_log_poly_bound_bm pAcc_f
  let pSpF : Polynomial ℕ := Polynomial.C cFold *
    (pAcc_f + Polynomial.C cSt * (Polynomial.C 3 * (Polynomial.X + Polynomial.C 1) ^ 2 +
      (Polynomial.X + Polynomial.C 1) ^ 3 + Polynomial.C C_Q * (Polynomial.X + Polynomial.C 1)) +
      Polynomial.X + Polynomial.C 1) +
    Polynomial.C cFr * (pAcc_f + Polynomial.C 1) + Polynomial.X + pAcc_f + Polynomial.C 6
  let pFinal : Polynomial ℕ := Polynomial.C cComp *
    ((pFr.comp pAcc_f + Polynomial.C 1) * (pFold + Polynomial.C 1) *
      (Polynomial.X + Polynomial.C 1) ^ 2 * (pSpF + Polynomial.C 1) ^ 3)
  refine ⟨pFinal, (cComp + 1) * (cFold * (16 + cSt * (C_Q + 1) + 1) + cFr * C_A + C_A + 4),
    hComp.mono (fun p ↦ ?_) (fun p ↦ ?_)⟩
  · set L := (encPair encBits encSTCON p).length
    have hacc_le : accB p ≤ pAcc_f.eval L := by
      have h := hpAcc_f p; rw [encUnary_apply, List.length_replicate] at h; exact h
    have hbt_le : (bestTripleBits p).length ≤ pAcc_f.eval L :=
      (length_bestTripleBits_le p).trans hacc_le
    have hn_le : p.2.n ≤ L :=
      (length_encSTCON_bounds p.2).1.trans (by simp [L, length_encPair])
    have hsr_le : barrierSRSpace p.2.n ≤ 3 * (L + 1) ^ 2 := by
      have hr_le := (bbrsDepth_le_log2 p.2.n).trans (Nat.log2_le_self p.2.n)
      have hb_le := bbrsBlocks_le_self p.2.n_pos
      have hq_le := bbrsBlockSize_le_self p.2.n_pos
      calc barrierSRSpace p.2.n ≤ (L + 1) * (3 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3 * (L + 1) ^ 2 := by ring
    have hlogn : Nat.log2 p.2.n + 1 ≤ L + 1 := by
      have := (natLog2_mono_bm hn_le).trans (Nat.log2_le_self L); omega
    have hcube : (Nat.log2 p.2.n + 1) ^ 3 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_left hlogn 3
    have hlogL : Nat.log2 L + 1 ≤ L + 1 := Nat.add_le_add_right (Nat.log2_le_self L) 1
    have hlog_bt : Nat.log2 (bestTripleBits p).length + 1 ≤ pAcc_f.eval L + 1 := by
      have := Nat.log2_le_self (bestTripleBits p).length; omega
    have heL : (encNat (L + 1)).length ≤ L + 2 :=
      (length_encNat_le_log2 (le_refl (L + 1))).trans (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have heB : (encNat ((bestTripleBits p).length + 1)).length ≤ pAcc_f.eval L + 2 :=
      (length_encNat_le_log2 (Nat.add_le_add_right hbt_le 1)).trans
        (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have hfp := poly_eval_mono hbt_le pFr
    have hst_le : cSt * (barrierSRSpace p.2.n + (Nat.log2 p.2.n + 1) ^ 3 +
        C_Q * (Nat.log2 L + 1)) ≤ cSt * (3 * (L + 1) ^ 2 + (L + 1) ^ 3 + C_Q * (L + 1)) :=
      Nat.mul_le_mul_left cSt (by have := Nat.mul_le_mul_left C_Q hlogL; omega)
    have hfold_s : cFold * (accB p + cSt * (barrierSRSpace p.2.n + (Nat.log2 p.2.n + 1) ^ 3 +
        C_Q * (Nat.log2 L + 1)) + Nat.log2 L + 1) ≤
        cFold * (pAcc_f.eval L + cSt * (3 * (L + 1) ^ 2 + (L + 1) ^ 3 + C_Q * (L + 1)) + L + 1) :=
      Nat.mul_le_mul_left cFold (by omega)
    have hfr_s : cFr * (Nat.log2 (bestTripleBits p).length + 1) ≤ cFr * (pAcc_f.eval L + 1) :=
      Nat.mul_le_mul_left cFr hlog_bt
    have hsp_le : cFold * (accB p + cSt * (barrierSRSpace p.2.n + (Nat.log2 p.2.n + 1) ^ 3 +
        C_Q * (Nat.log2 L + 1)) + Nat.log2 L + 1) + cFr * (Nat.log2 (bestTripleBits p).length + 1) +
        (encNat (L + 1)).length + (encNat ((bestTripleBits p).length + 1)).length + 1 ≤
        pSpF.eval L + 1 := by
      simp only [pSpF, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    dsimp only [Function.comp_apply, encBits_apply, bestTripleBits, pFinal] at hfp hsp_le ⊢
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_X]
    gcongr
  · set L := (encPair encBits encSTCON p).length
    set N := Nat.log2 p.2.n + 1
    set U := barrierSRSpace p.2.n + N ^ 3 + Nat.log2 L + 1
    have hN : N = Nat.log2 p.2.n + 1 := rfl
    have hU : U = barrierSRSpace p.2.n + N ^ 3 + Nat.log2 L + 1 := rfl
    have hLU : Nat.log2 L + 1 ≤ U := by omega
    have hNU : N ≤ U := by
      have h1 : N ≤ N ^ 3 := by
        have : 1 ≤ N := by omega
        calc N = N * 1 * 1 := by ring
          _ ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul_left N this) this
          _ = N ^ 3 := by ring
      omega
    have hacc_U : accB p ≤ 16 * U := by
      have hacc : accB p = N * 6 + 10 := rfl
      omega
    have hacc_le : accB p ≤ pAcc_f.eval L := by
      have h := hpAcc_f p; rw [encUnary_apply, List.length_replicate] at h; exact h
    have hbt_le : (bestTripleBits p).length ≤ pAcc_f.eval L :=
      (length_bestTripleBits_le p).trans hacc_le
    have heB : (encNat ((bestTripleBits p).length + 1)).length ≤ C_A * U :=
      ((length_encNat_mono (Nat.add_le_add_right hbt_le 1)).trans (hCA L).1).trans
        (Nat.mul_le_mul_left C_A hLU)
    have hlogB : Nat.log2 (bestTripleBits p).length + 1 ≤ C_A * U :=
      (log2_succ_le_length_encNat _).trans heB
    have heL : (encNat (L + 1)).length ≤ 2 * U := by
      have h1 := length_encNat_le_log2_add_two (j := L + 1) (N := L) (le_refl _)
      omega
    have hst_U : cSt * (barrierSRSpace p.2.n + N ^ 3 + C_Q * (Nat.log2 L + 1)) ≤
        (cSt * (C_Q + 1)) * U := by
      have := Nat.mul_le_mul_left C_Q hLU
      have : (C_Q + 1) * U = C_Q * U + U := by ring
      exact (Nat.mul_le_mul_left cSt (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm
    have hfold_U : cFold * (accB p + cSt * (barrierSRSpace p.2.n + N ^ 3 +
        C_Q * (Nat.log2 L + 1)) + Nat.log2 L + 1) ≤
        (cFold * (16 + cSt * (C_Q + 1) + 1)) * U := by
      have : (16 + cSt * (C_Q + 1) + 1) * U = 16 * U + (cSt * (C_Q + 1)) * U + U := by ring
      exact (Nat.mul_le_mul_left cFold (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm
    have hfr_U : cFr * (Nat.log2 (bestTripleBits p).length + 1) ≤ (cFr * C_A) * U :=
      (Nat.mul_le_mul_left cFr hlogB).trans_eq (Nat.mul_assoc _ _ _).symm
    have hdist : (cFold * (16 + cSt * (C_Q + 1) + 1) + cFr * C_A + C_A + 4) * U =
        (cFold * (16 + cSt * (C_Q + 1) + 1)) * U + (cFr * C_A) * U + C_A * U + 4 * U := by ring
    dsimp only [Function.comp_apply, encBits_apply, bestTripleBits] at hlogB heB hfr_U ⊢
    exact (Nat.mul_le_mul (Nat.le_succ cComp) (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm

end PaperLib.Computability
