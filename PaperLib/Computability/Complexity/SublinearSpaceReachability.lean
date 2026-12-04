module

public import CslibFrontier.Computability.Complexity.Problems.STCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Computability.Machines.Turing.MultiTape.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BarrierMachine

/-!
# Sublinear-Space Polynomial-Time Directed Reachability

Simultaneous polynomial-time, sublinear-space deterministic decision procedures for directed
`s`–`t` connectivity (`Cslib.Complexity.STCON`) on multi-tape Turing machines, together with
algebraic growth-rate identities, bounded-vertex zero-space decidability, and work-tape space
floor sharpness, all proved unconditionally under standard Lean axioms.

## Main definitions

This module introduces no new carrier types; all statements are formulated directly on
`Cslib.Complexity.STCONInstance`, `Cslib.Complexity.STCON`, `Cslib.Complexity.encSTCON`, and
`Turing.MultiTapeTM.DecidableInTimeAndSpace`.

## Main results

* `PaperLib.Computability.barnes_buss_ruzzo_schieber_stcon`: the theorem of Barnes, Buss, Ruzzo,
  and Schieber (1998) establishing that directed `s`–`t` connectivity on `n`-vertex graphs is
  decidable simultaneously in polynomial time and `O(n / 2^{c √(log₂ n)})` work-tape space for
  an absolute constant `c > 0`, proved unconditionally under standard Lean axioms.
* `PaperLib.Computability.rpow_one_sub_div_sqrt_logb_eq`: exact identity
  `n ^ (1 - c / √(log₂ n)) = n / 2 ^ (c * √(log₂ n))` for all `n ≥ 1`.
* `PaperLib.Computability.two_rpow_neg_sq_le_div_two_rpow_mul_sqrt_logb`: uniform positive lower
  bound `2 ^ (-c ^ 2) ≤ n / 2 ^ (c * √(log₂ n))` for all `n ≥ 1` and `c > 0`.
* `PaperLib.Computability.stcon_decidable_in_polyTime_rpow_sub_inv_sqrt_log`: equivalent
  `O(n ^ (1 - c / √(log₂ n)))` space corollary of `barnes_buss_ruzzo_schieber_stcon`.
* `PaperLib.Computability.stcon_bounded_vertices_decidable_in_zero_space`: base-case theorem
  showing that `STCON` restricted to graphs with at most `B` vertices is decidable in constant
  time and `0` work-tape space.
* `PaperLib.Computability.not_runsInSpace_of_lt_numTapes`: sharpness theorem showing that no
  `k`-work-tape Turing machine can run within space `s < k` on any input.

## References

* G. Barnes, J. F. Buss, W. L. Ruzzo, and B. Schieber, "A sublinear space, polynomial time
  algorithm for directed s-t connectivity", *SIAM Journal on Computing* 27 (1998), no. 5,
  1273–1282, Theorem 1.1 and Theorem 3.3 (`doi:10.1137/S0097539793256272`).
-/

public section

noncomputable section

namespace PaperLib.Computability

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### 1. Algebraic Identities for Sublinear Space Bounds -/

/-- For every positive natural number `n ≥ 1` and real parameter `c`, the exponent form
`n ^ (1 - c / √(log₂ n))` agrees identically with the quotient `n / 2 ^ (c * √(log₂ n))`. -/
theorem rpow_one_sub_div_sqrt_logb_eq {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    (n : ℝ) ^ (1 - c / Real.sqrt (Real.logb 2 (n : ℝ))) =
      (n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt (Real.logb 2 (n : ℝ))) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [Real.logb]
  · have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set L : ℝ := Real.logb 2 (n : ℝ)
    have hL_pos : 0 < L := Real.logb_pos (by norm_num) hn_gt
    have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have h2L : (2 : ℝ) ^ L = (n : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    calc (n : ℝ) ^ (1 - c / Real.sqrt L)
        = ((2 : ℝ) ^ L) ^ (1 - c / Real.sqrt L) := by rw [h2L]
      _ = (2 : ℝ) ^ (L * (1 - c / Real.sqrt L)) := by
            rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (L - c * Real.sqrt L) := by
            congr 1
            have hmul : L * (c / Real.sqrt L) = c * Real.sqrt L := by
              apply mul_right_cancel₀ hsqrt_pos.ne'
              calc (L * (c / Real.sqrt L)) * Real.sqrt L
                  = L * ((c / Real.sqrt L) * Real.sqrt L) := mul_assoc _ _ _
                _ = L * c := by rw [div_mul_cancel₀ c hsqrt_pos.ne']
                _ = c * (Real.sqrt L * Real.sqrt L) := by rw [hsq, mul_comm]
                _ = (c * Real.sqrt L) * Real.sqrt L := (mul_assoc _ _ _).symm
            rw [mul_sub, mul_one, hmul]
      _ = (2 : ℝ) ^ L / (2 : ℝ) ^ (c * Real.sqrt L) :=
            Real.rpow_sub (by norm_num) L (c * Real.sqrt L)
      _ = (n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt L) := by rw [h2L]

/-- Uniform positive lower bound `2 ^ (-c ^ 2) ≤ n / 2 ^ (c * √(log₂ n))` valid for all `n ≥ 1`
and `c > 0`, absorbing additive constants into multiplicative factors on vertex counts. -/
theorem two_rpow_neg_sq_le_div_two_rpow_mul_sqrt_logb {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : 0 < c) :
    (2 : ℝ) ^ (-c ^ 2) ≤ (n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt (Real.logb 2 (n : ℝ))) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL_nonneg : 0 ≤ L := by
    rw [show L = Real.log (n : ℝ) / Real.log 2 from rfl]
    exact div_nonneg (Real.log_nonneg hn1) (Real.log_pos (by norm_num)).le
  have h2L : (2 : ℝ) ^ L = (n : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  have hexp : -c ^ 2 ≤ L - c * Real.sqrt L := by
    have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_nonneg
    have hcs : 0 ≤ c * Real.sqrt L := mul_nonneg hc.le (Real.sqrt_nonneg L)
    nlinarith [sq_nonneg (Real.sqrt L - c)]
  calc (2 : ℝ) ^ (-c ^ 2)
      ≤ (2 : ℝ) ^ (L - c * Real.sqrt L) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ℝ) ^ L / (2 : ℝ) ^ (c * Real.sqrt L) :=
        Real.rpow_sub (by norm_num) L (c * Real.sqrt L)
    _ = (n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt L) := by rw [h2L]

/-! ### 2. Base Case and Work-Tape Space Sharpness Under Standard Lean Axioms -/

private lemma finite_listBool_length_lt (M : ℕ) :
    ({w : List Bool | w.length < M} : Set (List Bool)).Finite := by
  let toTuple : {w : List Bool | w.length < M} → Fin M × (Fin M → Bool) :=
    fun ⟨w, hw⟩ ↦ (⟨w.length, hw⟩, fun i ↦ (w[i.1]?).getD false)
  have hinj : Function.Injective toTuple := by
    rintro ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ heq
    have hlen : w₁.length = w₂.length := congrArg (fun p ↦ p.1.1) heq
    have hfun : (fun i : Fin M ↦ (w₁[i.1]?).getD false) =
        (fun i : Fin M ↦ (w₂[i.1]?).getD false) := congrArg Prod.snd heq
    apply Subtype.ext
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    have hval := congrFun hfun ⟨i, lt_trans hi₁ h₁⟩
    simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using hval
  have _ : Finite {w : List Bool | w.length < M} := Finite.of_injective toTuple hinj
  exact Set.toFinite _

/-- **Bounded-vertex `STCON` in constant time and zero work-tape space**: for every vertex bound
`B : ℕ`, directed `s`–`t` connectivity restricted to graphs on at most `B` vertices is decidable
on a deterministic multi-tape Turing machine in constant time and `0` work-tape space. -/
theorem stcon_bounded_vertices_decidable_in_zero_space (B : ℕ) :
    ∃ c : ℕ, Turing.MultiTapeTM.DecidableInTimeAndSpace
      {I : Cslib.Complexity.STCONInstance | I.n ≤ B ∧ I ∈ Cslib.Complexity.STCON}
      Cslib.Complexity.encSTCON (fun _ ↦ c) (fun _ ↦ 0) := by
  classical
  set S : Set Cslib.Complexity.STCONInstance :=
    {I | I.n ≤ B ∧ I ∈ Cslib.Complexity.STCON}
  set M : ℕ := 3 * B + 4 + B * B
  have hsub : Cslib.Complexity.encSTCON '' {I : Cslib.Complexity.STCONInstance | I.n ≤ B} ⊆
      {w : List Bool | w.length < M} := by
    rintro _ ⟨I, hI, rfl⟩
    change I.n ≤ B at hI
    change (Cslib.Complexity.encSTCON I).length < M
    rw [Cslib.Complexity.encSTCON_apply, Cslib.Complexity.STCONInstance.length_encode]
    have hs : (I.s : ℕ) < I.n := I.s.isLt
    have ht : (I.t : ℕ) < I.n := I.t.isLt
    have hmul : I.n * I.n ≤ B * B := Nat.mul_le_mul hI hI
    omega
  have hfinB : ({I : Cslib.Complexity.STCONInstance | I.n ≤ B} : Set _).Finite :=
    ((finite_listBool_length_lt M).subset hsub).of_finite_image
      Cslib.Complexity.encSTCON.injective.injOn
  let f : Cslib.Complexity.STCONInstance → Bool := fun I ↦ decide (I ∈ S)
  have hf_fin : {I : Cslib.Complexity.STCONInstance | f I ≠ false}.Finite := by
    refine hfinB.subset fun I hI ↦ ?_
    change f I ≠ false at hI
    change I.n ≤ B
    exact (of_decide_eq_true (Bool.eq_true_of_not_eq_false hI)).1
  obtain ⟨c, hc⟩ := Turing.MultiTapeTM.computableInTimeAndSpace_of_exists_finite_ne
    (encIn := Cslib.Complexity.encSTCON) (encOut := Turing.MultiTapeTM.encBool) ⟨false, hf_fin⟩
  exact ⟨c, Turing.MultiTapeTM.decidableInTimeAndSpace_iff.mpr
    ⟨f, hc, fun I ↦ by simp [f]⟩⟩

/-- **Work-tape space floor sharpness**: because every work-tape head visits its initial cell `0`
at step `0`, no `k`-work-tape nondeterministic (or deterministic) Turing machine can run within
work-tape space `s < k` on any input. -/
theorem not_runsInSpace_of_lt_numTapes {k s : ℕ} {Symbol State : Type*}
    (ntm : Turing.MultiTapeNTM k Symbol State) (input : List Symbol) (h : s < k) :
    ¬ntm.RunsInSpace input s :=
  fun hs ↦ Nat.not_le_of_gt h hs.numTapes_le

/-! ### 3. Two-Phase Bit-State Machine and Unconditional Proof of BBRS (1998) -/

private lemma natLog2_mono_ssr {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans h)

private lemma exists_log_poly_bound_ssr (p : Polynomial ℕ) :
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

private def jStarOf (p : List Bool × STCONInstance) : ℕ :=
  min (decodeNatLt (p.2.n + 1) (psJBits p.1)) p.2.n

private def inNextFrontierBits (q : (List Bool × STCONInstance) × ℕ) : Bool :=
  !(inCoveredBits q) && inFrontierBits ((q.1, jStarOf q.1), q.2) &&
    !(inFrontierBits ((q.1, jStarOf q.1 - 1), q.2))

private def nfStep (q : (List Bool × (List Bool × STCONInstance)) × ℕ) : List Bool :=
  if inNextFrontierBits (q.1.2, q.2) &&
      decide (q.1.1.length + (frame (encNat q.2)).length ≤ barrierMemBound q.1.2.2) then
    q.1.1 ++ frame (encNat q.2)
  else q.1.1

private def nextFrontierBits (p : List Bool × STCONInstance) : List Bool :=
  (List.range p.2.n).foldl (fun acc v ↦ nfStep ((acc, p), v)) []

private lemma length_nextFrontier_fold_le (p : List Bool × STCONInstance) (k : ℕ) :
    ((List.range k).foldl (fun acc v ↦ nfStep ((acc, p), v)) []).length ≤
      barrierMemBound p.2 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [nfStep]
    split_ifs with hcond
    · rw [List.length_append]
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
    · exact ih

private lemma length_nextFrontierBits_le (p : List Bool × STCONInstance) :
    (nextFrontierBits p).length ≤ barrierMemBound p.2 :=
  length_nextFrontier_fold_le p p.2.n

private lemma nextFrontierBits_eq_of_le (p : List Bool × STCONInstance)
    (hlen : (encList encNat ((List.range p.2.n).filter fun v ↦
      inNextFrontierBits (p, v))).length ≤ barrierMemBound p.2) :
    nextFrontierBits p =
      encList encNat ((List.range p.2.n).filter fun v ↦ inNextFrontierBits (p, v)) := by
  have haux : ∀ k ≤ p.2.n,
      (List.range k).foldl (fun acc v ↦ nfStep ((acc, p), v)) [] =
        encList encNat ((List.range k).filter fun v ↦ inNextFrontierBits (p, v)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk), List.filter_append, List.filter_cons, List.filter_nil]
      dsimp only [nfStep]
      cases hpred : inNextFrontierBits (p, k)
      · simp
      · have hpref : (encList encNat ((List.range (k + 1)).filter fun v ↦
            inNextFrontierBits (p, v))).length ≤ barrierMemBound p.2 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
          rw [hd, List.range_add, List.filter_append, encList_append, List.length_append] at hlen
          omega
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hpred] at hpref
        simp only [↓reduceIte, encList_append, encList_cons, encList_nil, List.append_nil,
          List.length_append] at hpref
        simp only [Bool.true_and, decide_eq_true hpref, ↓reduceIte, encList_append, encList_cons,
          encList_nil, List.append_nil]
  exact haux p.2.n le_rfl

private lemma computableInLogSpace_jStarOf :
    ComputableInLogSpace jStarOf (encPair encBits encSTCON) encUnary := by
  have hm := ComputableInLogSpace.fst encBits encSTCON
  have hI := ComputableInLogSpace.snd encBits encSTCON
  have hn := computableInLogSpace_stconNumVerts.comp hI
  exact ComputableInLogSpace.unaryMin
    (computableInLogSpace_decodeNatLt.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.unaryAdd hn (ComputableInLogSpace.const 1))
        (computableInLogSpace_psJBits.comp hm))) hn

private lemma computableInTimeAndSpace_nextFrontierBits :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace nextFrontierBits (encPair encBits encSTCON) encBits
        (fun p ↦ pTime.eval (encPair encBits encSTCON p).length)
        (fun p ↦ cSpace * (barrierMemBound p.2 + barrierSRSpace p.2.n +
          Nat.log2 (encPair encBits encSTCON p).length + 1)) := by
  obtain ⟨pCov, cCov, hCov⟩ := computableInTimeAndSpace_inCoveredBits
  obtain ⟨pFr, cFr, hFr⟩ := computableInTimeAndSpace_inFrontierBits
  have hmi_a := ComputableInLogSpace.fst (encPair encBits encSTCON) encUnary
  have hv_a := ComputableInLogSpace.snd (encPair encBits encSTCON) encUnary
  have hj_a := computableInLogSpace_jStarOf.comp hmi_a
  have hmap1 : ComputableInLogSpace
      (fun q : (List Bool × STCONInstance) × ℕ ↦ ((q.1, jStarOf q.1), q.2))
      (encPair (encPair encBits encSTCON) encUnary)
      (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary) :=
    ComputableInLogSpace.pair (ComputableInLogSpace.pair hmi_a hj_a) hv_a
  have hmap2 : ComputableInLogSpace
      (fun q : (List Bool × STCONInstance) × ℕ ↦ ((q.1, jStarOf q.1 - 1), q.2))
      (encPair (encPair encBits encSTCON) encUnary)
      (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary) :=
    ComputableInLogSpace.pair
      (ComputableInLogSpace.pair hmi_a
        (ComputableInLogSpace.unarySub hj_a (ComputableInLogSpace.const 1))) hv_a
  obtain ⟨pF1, cF1, hF1⟩ := computableInTimeAndSpace_comp_logSpace hmap1 hFr
  obtain ⟨pF2, cF2, hF2⟩ := computableInTimeAndSpace_comp_logSpace hmap2 hFr
  obtain ⟨pM1, hpM1⟩ := exists_poly_length_of_logSpace hmap1
  obtain ⟨C_1, _, hC1⟩ := exists_log_poly_bound_ssr pM1
  obtain ⟨pM2, hpM2⟩ := exists_poly_length_of_logSpace hmap2
  obtain ⟨C_2, _, hC2⟩ := exists_log_poly_bound_ssr pM2
  have hCov_inO : ComputableInO inCoveredBits (encPair (encPair encBits encSTCON) encUnary) encBool
      (fun q ↦ pCov.eval (encPair (encPair encBits encSTCON) encUnary q).length)
      (fun q ↦ cCov * (barrierSRSpace q.1.2.n +
        Nat.log2 (encPair (encPair encBits encSTCON) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hCov 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by simp [encBool_apply]; omega)
  have hF1_inO : ComputableInO
      (fun q : (List Bool × STCONInstance) × ℕ ↦ inFrontierBits ((q.1, jStarOf q.1), q.2))
      (encPair (encPair encBits encSTCON) encUnary) encBool
      (fun q ↦ pF1.eval (encPair (encPair encBits encSTCON) encUnary q).length)
      (fun q ↦ (cF1 * (cFr * C_1 + 1)) * (barrierSRSpace q.1.2.n +
        Nat.log2 (encPair (encPair encBits encSTCON) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hF1 2 (fun _ ↦ by omega)
      (fun q ↦ by
        set Lq := (encPair (encPair encBits encSTCON) encUnary q).length
        set U := barrierSRSpace q.1.2.n + Nat.log2 Lq + 1
        have hU : U = barrierSRSpace q.1.2.n + Nat.log2 Lq + 1 := rfl
        have hm1 := (hpM1 q).trans (Nat.le_succ _)
        have hlog1 := (Nat.add_le_add_right (natLog2_mono_ssr hm1) 1).trans (hC1 Lq).2
        have h1 : barrierSRSpace q.1.2.n +
            Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary
              ((q.1, jStarOf q.1), q.2)).length + 1 ≤ C_1 * U := by
          have : 1 * barrierSRSpace q.1.2.n ≤ C_1 * barrierSRSpace q.1.2.n :=
            Nat.mul_le_mul_right _ (by omega)
          have : C_1 * U = C_1 * barrierSRSpace q.1.2.n + C_1 * (Nat.log2 Lq + 1) := by
            rw [hU]; ring
          omega
        have h2 := (Nat.mul_le_mul_left cFr h1).trans_eq (Nat.mul_assoc _ _ _).symm
        have h3 : (cFr * C_1 + 1) * U = (cFr * C_1) * U + U := by ring
        have h4 : cFr * (barrierSRSpace q.1.2.n +
            Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary
              ((q.1, jStarOf q.1), q.2)).length + 1) + Nat.log2 Lq + 1 ≤ (cFr * C_1 + 1) * U := by
          omega
        have h5 := (Nat.mul_le_mul_left cF1 h4).trans_eq (Nat.mul_assoc _ _ _).symm
        dsimp only [Function.comp_apply]; omega)
      (fun _ ↦ by simp [encBool_apply]; omega)
  have hF2_inO : ComputableInO
      (fun q : (List Bool × STCONInstance) × ℕ ↦ inFrontierBits ((q.1, jStarOf q.1 - 1), q.2))
      (encPair (encPair encBits encSTCON) encUnary) encBool
      (fun q ↦ pF2.eval (encPair (encPair encBits encSTCON) encUnary q).length)
      (fun q ↦ (cF2 * (cFr * C_2 + 1)) * (barrierSRSpace q.1.2.n +
        Nat.log2 (encPair (encPair encBits encSTCON) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hF2 2 (fun _ ↦ by omega)
      (fun q ↦ by
        set Lq := (encPair (encPair encBits encSTCON) encUnary q).length
        set U := barrierSRSpace q.1.2.n + Nat.log2 Lq + 1
        have hU : U = barrierSRSpace q.1.2.n + Nat.log2 Lq + 1 := rfl
        have hm2 := (hpM2 q).trans (Nat.le_succ _)
        have hlog2 := (Nat.add_le_add_right (natLog2_mono_ssr hm2) 1).trans (hC2 Lq).2
        have h1 : barrierSRSpace q.1.2.n +
            Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary
              ((q.1, jStarOf q.1 - 1), q.2)).length + 1 ≤ C_2 * U := by
          have : 1 * barrierSRSpace q.1.2.n ≤ C_2 * barrierSRSpace q.1.2.n :=
            Nat.mul_le_mul_right _ (by omega)
          have : C_2 * U = C_2 * barrierSRSpace q.1.2.n + C_2 * (Nat.log2 Lq + 1) := by
            rw [hU]; ring
          omega
        have h2 := (Nat.mul_le_mul_left cFr h1).trans_eq (Nat.mul_assoc _ _ _).symm
        have h3 : (cFr * C_2 + 1) * U = (cFr * C_2) * U + U := by ring
        have h4 : cFr * (barrierSRSpace q.1.2.n +
            Nat.log2 (encPair (encPair (encPair encBits encSTCON) encUnary) encUnary
              ((q.1, jStarOf q.1 - 1), q.2)).length + 1) + Nat.log2 Lq + 1 ≤
            (cFr * C_2 + 1) * U := by omega
        have h5 := (Nat.mul_le_mul_left cF2 h4).trans_eq (Nat.mul_assoc _ _ _).symm
        dsimp only [Function.comp_apply]; omega)
      (fun _ ↦ by simp [encBool_apply]; omega)
  obtain ⟨cINF, hINF_tm, _⟩ := ((hCov_inO.not'.and' hF1_inO).and' hF2_inO.not').of_enc_eq
    (g := inNextFrontierBits) fun _ ↦ rfl
  set cINF_s := (cINF + 1) * (cCov + cF1 * (cFr * C_1 + 1) + cF2 * (cFr * C_2 + 1) + 1)
  have hINF_ts : ComputableInTimeAndSpace inNextFrontierBits
      (encPair (encPair encBits encSTCON) encUnary) encBool
      (fun q ↦ (Polynomial.C (cINF + 1) * (pCov + pF1 + pF2 + Polynomial.C 2)).eval
        (encPair (encPair encBits encSTCON) encUnary q).length)
      (fun q ↦ cINF_s * (barrierSRSpace q.1.2.n +
        Nat.log2 (encPair (encPair encBits encSTCON) encUnary q).length + 1)) :=
    hINF_tm.mono
      (fun q ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
        exact Nat.mul_le_mul (Nat.le_succ cINF) (by omega))
      (fun q ↦ by
        dsimp only [cINF_s]
        set U := barrierSRSpace q.1.2.n +
          Nat.log2 (encPair (encPair encBits encSTCON) encUnary q).length + 1
        have hU : U = barrierSRSpace q.1.2.n +
          Nat.log2 (encPair (encPair encBits encSTCON) encUnary q).length + 1 := rfl
        have hdist : (cCov + cF1 * (cFr * C_1 + 1) + cF2 * (cFr * C_2 + 1) + 1) * U =
            cCov * U + (cF1 * (cFr * C_1 + 1)) * U + (cF2 * (cFr * C_2 + 1)) * U + U := by ring
        exact (Nat.mul_le_mul (Nat.le_succ cINF) (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm)
  have hq_acc := (ComputableInLogSpace.fst encBits (encPair encBits encSTCON)).comp
    (ComputableInLogSpace.fst (encPair encBits (encPair encBits encSTCON)) encUnary)
  have hq_mi := (ComputableInLogSpace.snd encBits (encPair encBits encSTCON)).comp
    (ComputableInLogSpace.fst (encPair encBits (encPair encBits encSTCON)) encUnary)
  have hq_v := ComputableInLogSpace.snd (encPair encBits (encPair encBits encSTCON)) encUnary
  have hq_proj := ComputableInLogSpace.pair hq_mi hq_v
  obtain ⟨pIC, cIC, hIC⟩ := computableInTimeAndSpace_comp_logSpace hq_proj hINF_ts
  have hguard_log : ComputableInLogSpace
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦
        decide (q.1.1.length + (frame (encNat q.2)).length ≤ barrierMemBound q.1.2.2))
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encBool :=
    ComputableInLogSpace.unaryLe
      (ComputableInLogSpace.unaryAdd
        (ComputableInLogSpace.bitsLength.comp hq_acc)
        (ComputableInLogSpace.bitsLength.comp
          (ComputableInLogSpace.frame.comp
            (ComputableInLogSpace.unaryToBinary hq_v).encoding_comp)))
      (computableInLogSpace_barrierMemBound.comp
        ((ComputableInLogSpace.snd encBits encSTCON).comp hq_mi))
  have happ_log : ComputableInLogSpace
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦ q.1.1 ++ frame (encNat q.2))
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encBits :=
    ComputableInLogSpace.bitsAppend hq_acc
      (ComputableInLogSpace.frame.comp (ComputableInLogSpace.unaryToBinary hq_v).encoding_comp)
  obtain ⟨pGd, cGd, hGd⟩ := computableInTimeAndSpace_of_logSpace hguard_log
  obtain ⟨pAp, cAp, hAp⟩ := computableInTimeAndSpace_of_logSpace happ_log
  obtain ⟨pKp, cKp, hKp⟩ := computableInTimeAndSpace_of_logSpace hq_acc
  have hIC_inO : ComputableInO
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦
        inNextFrontierBits (q.1.2, q.2))
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encBool
      (fun q ↦ pIC.eval (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
      (fun q ↦ cIC * (cINF_s * (barrierSRSpace q.1.2.2.n +
          Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1) +
        Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hIC 2 (fun _ ↦ by omega)
      (fun q ↦ by
        set Lq := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
        have hle : (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2)).length ≤ Lq := by
          simp only [Lq, length_encPair]; omega
        have hlog := natLog2_mono_ssr hle
        have h1 := Nat.mul_le_mul_left cINF_s
          (show barrierSRSpace q.1.2.2.n +
              Nat.log2 (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2)).length + 1 ≤
            barrierSRSpace q.1.2.2.n + Nat.log2 Lq + 1 by omega)
        have h2 := Nat.mul_le_mul_left cIC
          (show cINF_s * (barrierSRSpace q.1.2.2.n +
              Nat.log2 (encPair (encPair encBits encSTCON) encUnary (q.1.2, q.2)).length + 1) +
              Nat.log2 Lq + 1 ≤
            cINF_s * (barrierSRSpace q.1.2.2.n + Nat.log2 Lq + 1) + Nat.log2 Lq + 1 by omega)
        dsimp only [Function.comp_apply]; omega)
      (fun _ ↦ by simp [encBool_apply]; omega)
  have hGd_inO : ComputableInO
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦
        decide (q.1.1.length + (frame (encNat q.2)).length ≤ barrierMemBound q.1.2.2))
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encBool
      (fun q ↦ pGd.eval (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
      (fun q ↦ cGd *
        (Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hGd 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by simp [encBool_apply]; omega)
  have hAp_inO : ComputableInO
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦ q.1.1 ++ frame (encNat q.2))
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encBits
      (fun q ↦ pAp.eval (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
      (fun q ↦ (cAp + 4) * (q.1.1.length +
        Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hAp 2 (fun _ ↦ by omega)
      (fun q ↦ by
        set Lq := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
        have := Nat.mul_le_mul (show cAp ≤ cAp + 4 by omega)
          (show Nat.log2 Lq + 1 ≤ q.1.1.length + Nat.log2 Lq + 1 by omega)
        omega)
      (fun q ↦ by
        set Lq := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
        have hv_le : q.2 ≤ Lq := by
          simp only [Lq, length_encPair, encUnary_apply, List.length_replicate]; omega
        have hev := length_encNat_le_log2 hv_le
        simp only [encBits_apply, List.length_append, length_frame]
        have h4 := Nat.mul_le_mul_right (q.1.1.length + Nat.log2 Lq + 1)
          (show 4 ≤ cAp + 4 by omega)
        omega)
  have hKp_inO : ComputableInO
      (fun q : (List Bool × (List Bool × STCONInstance)) × ℕ ↦ q.1.1)
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encBits
      (fun q ↦ pKp.eval (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
      (fun q ↦ (cKp + 1) * (q.1.1.length +
        Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)) :=
    ComputableInO.of_bounds hKp 2 (fun _ ↦ by omega)
      (fun q ↦ by
        set Lq := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
        have := Nat.mul_le_mul (show cKp ≤ cKp + 1 by omega)
          (show Nat.log2 Lq + 1 ≤ q.1.1.length + Nat.log2 Lq + 1 by omega)
        omega)
      (fun q ↦ by
        simp only [encBits_apply]
        have h1 := Nat.mul_le_mul_right (q.1.1.length +
          Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)
          (show 1 ≤ cKp + 1 by omega)
        omega)
  obtain ⟨cIf, hIf_tm, _⟩ := ((hIC_inO.and' hGd_inO).ite hAp_inO hKp_inO).of_enc_eq
    (g := nfStep) fun _ ↦ rfl
  set cSt := (cIf + 1) * (cIC * (cINF_s + 1) + cGd + cAp + cKp + 6)
  have hSt : ComputableInTimeAndSpace nfStep
      (encPair (encPair encBits (encPair encBits encSTCON)) encUnary) encBits
      (fun q ↦ (Polynomial.C (cIf + 1) * (pIC + pGd + pAp + pKp + Polynomial.C 4)).eval
        (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length)
      (fun q ↦ cSt * (barrierSRSpace q.1.2.2.n + q.1.1.length +
        Nat.log2 (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length + 1)) :=
    hIf_tm.mono
      (fun q ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
        split_ifs <;> exact Nat.mul_le_mul (Nat.le_succ cIf) (by omega))
      (fun q ↦ by
        dsimp only
        set L := (encPair (encPair encBits (encPair encBits encSTCON)) encUnary q).length
        set U := barrierSRSpace q.1.2.2.n + q.1.1.length + Nat.log2 L + 1
        have hU : U = barrierSRSpace q.1.2.2.n + q.1.1.length + Nat.log2 L + 1 := rfl
        have h1 : cIC * (cINF_s * (barrierSRSpace q.1.2.2.n + Nat.log2 L + 1) + Nat.log2 L + 1) ≤
            (cIC * (cINF_s + 1)) * U := by
          have := Nat.mul_le_mul_left cINF_s
            (show barrierSRSpace q.1.2.2.n + Nat.log2 L + 1 ≤ U by omega)
          have : (cINF_s + 1) * U = cINF_s * U + U := by ring
          exact (Nat.mul_le_mul_left cIC (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm
        have h2 := Nat.mul_le_mul_left cGd (show Nat.log2 L + 1 ≤ U by omega)
        have h3 := Nat.mul_le_mul_left (cAp + 4) (show q.1.1.length + Nat.log2 L + 1 ≤ U by omega)
        have h4 := Nat.mul_le_mul_left (cKp + 1) (show q.1.1.length + Nat.log2 L + 1 ≤ U by omega)
        have hdist : (cIC * (cINF_s + 1) + cGd + cAp + cKp + 6) * U =
            (cIC * (cINF_s + 1)) * U + cGd * U + (cAp + 4) * U + (cKp + 1) * U + U := by ring
        have hcSt_eq : cSt * U =
            (cIf + 1) * ((cIC * (cINF_s + 1) + cGd + cAp + cKp + 6) * U) := Nat.mul_assoc _ _ _
        change _ ≤ cSt * U
        rw [hcSt_eq]
        exact Nat.mul_le_mul (Nat.le_succ cIf) (by split_ifs <;> omega))
  have hI_mi := ComputableInLogSpace.snd encBits encSTCON
  have hr_nf : ComputableInLogSpace (fun p : List Bool × STCONInstance ↦ p.2.n)
      (encPair encBits encSTCON) encUnary :=
    computableInLogSpace_stconNumVerts.comp hI_mi
  have hmb_mi : ComputableInLogSpace (fun p : List Bool × STCONInstance ↦ barrierMemBound p.2)
      (encPair encBits encSTCON) encUnary :=
    computableInLogSpace_barrierMemBound.comp hI_mi
  obtain ⟨pR_n, hpR_n⟩ := exists_poly_length_of_logSpace hr_nf
  obtain ⟨pM_n, hpM_n⟩ := exists_poly_length_of_logSpace hmb_mi
  obtain ⟨C_Q, _, hCQ⟩ := exists_log_poly_bound_ssr
    (Polynomial.C 4 * pM_n + Polynomial.C 2 * Polynomial.X + pR_n + Polynomial.C 16)
  obtain ⟨pFold, cFold, hFold⟩ := computableInTimeAndSpace_foldRange
    (r := fun p : List Bool × STCONInstance ↦ p.2.n)
    (accBound := fun p : List Bool × STCONInstance ↦ barrierMemBound p.2)
    (initAcc := []) (fStep := nfStep)
    (sMax := fun p ↦ cSt * (barrierSRSpace p.2.n + barrierMemBound p.2 +
      C_Q * (Nat.log2 (encPair encBits encSTCON p).length + 1)))
    hr_nf hmb_mi hSt (fun _ ↦ Nat.zero_le _)
    (fun p k _ ↦ by
      have h := length_nextFrontier_fold_le p (k + 1)
      rwa [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h)
    (fun p k hk ↦ by
      refine Nat.mul_le_mul_left cSt ?_
      set prev := (List.range k).foldl (fun acc v ↦ nfStep ((acc, p), v)) []
      have hlen_k : prev.length ≤ barrierMemBound p.2 := length_nextFrontier_fold_le p k
      have hr_le : p.2.n ≤ pR_n.eval (encPair encBits encSTCON p).length := by
        simpa [encUnary_apply] using hpR_n p
      have hm_le : barrierMemBound p.2 ≤ pM_n.eval (encPair encBits encSTCON p).length := by
        simpa [encUnary_apply] using hpM_n p
      have hq_le : (encPair (encPair encBits (encPair encBits encSTCON)) encUnary
          ((prev, p), k)).length ≤
          (Polynomial.C 4 * pM_n + Polynomial.C 2 * Polynomial.X + pR_n +
            Polynomial.C 16).eval (encPair encBits encSTCON p).length + 1 := by
        rw [length_encPair, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hlog := (Nat.add_le_add_right (natLog2_mono_ssr hq_le) 1).trans
        (hCQ (encPair encBits encSTCON p).length).2
      dsimp only
      omega)
  refine ⟨pFold, cFold * (cSt * (C_Q + 1) + 2), hFold.mono (fun _ ↦ le_rfl) fun p ↦ ?_⟩
  set U := barrierMemBound p.2 + barrierSRSpace p.2.n +
    Nat.log2 (encPair encBits encSTCON p).length + 1
  have hU : U = barrierMemBound p.2 + barrierSRSpace p.2.n +
    Nat.log2 (encPair encBits encSTCON p).length + 1 := rfl
  have h1 : barrierSRSpace p.2.n + barrierMemBound p.2 +
      C_Q * (Nat.log2 (encPair encBits encSTCON p).length + 1) ≤ (C_Q + 1) * U := by
    have := Nat.mul_le_mul_left C_Q
      (show Nat.log2 (encPair encBits encSTCON p).length + 1 ≤ U by omega)
    have : (C_Q + 1) * U = C_Q * U + U := by ring
    omega
  have h2 := (Nat.mul_le_mul_left cSt h1).trans_eq (Nat.mul_assoc _ _ _).symm
  have h3 : (cSt * (C_Q + 1) + 2) * U = (cSt * (C_Q + 1)) * U + 2 * U := by ring
  exact (Nat.mul_le_mul_left cFold (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm

private def nextRBits (p : List Bool × STCONInstance) : List Bool :=
  psR p.1 ++ ((List.range (min (numFrames (psF p.1)) (barrierCntBound p.2))).map fun _ ↦
    frame (encNat (jStarOf p - 1))).flatten

private def stepDone (p : List Bool × STCONInstance) : List Bool :=
  frame [false] ++ (frame (if inCoveredBits (p, (p.2.t : ℕ)) then [true] else []) ++
    (frame (psU p.1) ++ (frame (psR p.1) ++ psF p.1)))

private def stepPick (p : List Bool × STCONInstance) : List Bool :=
  frame [true] ++ (bestJFrame p ++ (frame (psU p.1) ++ (frame (psR p.1) ++ psF p.1)))

private def stepExpand (p : List Bool × STCONInstance) : List Bool :=
  (frame [false] ++ (frame [] ++ (frame (psU p.1 ++ psF p.1) ++ frame (nextRBits p)))) ++
    nextFrontierBits p

private def phaseStep (p : List Bool × STCONInstance) : List Bool :=
  if psPhase p.1 then stepExpand p
  else if (psF p.1).isEmpty then stepDone p
  else stepPick p

private def initMem (I : STCONInstance) : List Bool :=
  encPhaseState false [] [] [] (frame (encNat (I.s : ℕ)))

private def extractAns (w : List Bool) : Bool :=
  (psJBits w).headD false

private lemma computableInTimeAndSpace_phaseStep :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace phaseStep (encPair encBits encSTCON) encBits
        (fun p ↦ pTime.eval (encPair encBits encSTCON p).length)
        (fun p ↦ cSpace * (p.1.length + barrierMemBound p.2 + barrierSRSpace p.2.n +
          (Nat.log2 p.2.n + 1) ^ 3 + Nat.log2 (encPair encBits encSTCON p).length + 1)) := by
  have hm := ComputableInLogSpace.fst encBits encSTCON
  have hI := ComputableInLogSpace.snd encBits encSTCON
  have hU_log := computableInLogSpace_psU.comp hm
  have hR_log := computableInLogSpace_psR.comp hm
  have hF_log := computableInLogSpace_psF.comp hm
  let tailURF (p : List Bool × STCONInstance) : List Bool :=
    frame (psU p.1) ++ (frame (psR p.1) ++ psF p.1)
  have htail_log : ComputableInLogSpace tailURF (encPair encBits encSTCON) encBits :=
    ComputableInLogSpace.bitsAppend (ComputableInLogSpace.frame.comp hU_log)
      (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.frame.comp hR_log) hF_log)
  have htail_len : ∀ p : List Bool × STCONInstance,
      (tailURF p).length ≤ 5 * p.1.length + 2 := by
    intro p
    simp only [tailURF, List.length_append, length_frame]
    have := length_psU_le p.1; have := length_psR_le p.1; have := length_psF_le p.1; omega
  have hnextR_log : ComputableInLogSpace nextRBits (encPair encBits encSTCON) encBits := by
    have hcnt := ComputableInLogSpace.unaryMin
      (computableInLogSpace_numFrames.comp hF_log)
      (computableInLogSpace_barrierCntBound.comp hI)
    have hjm1 : ComputableInLogSpace
        (fun q : (List Bool × STCONInstance) × ℕ ↦ frame (encNat (jStarOf q.1 - 1)))
        (encPair (encPair encBits encSTCON) encUnary) encBits :=
      ComputableInLogSpace.frame.comp
        ((ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.unarySub
            (computableInLogSpace_jStarOf.comp
              (ComputableInLogSpace.fst (encPair encBits encSTCON) encUnary))
            (ComputableInLogSpace.const 1))).encoding_comp)
    exact ComputableInLogSpace.bitsAppend hR_log (computableInLogSpace_flatMapBits_range hcnt hjm1)
  have hnextR_len : ∀ p : List Bool × STCONInstance,
      (nextRBits p).length ≤ p.1.length + barrierMemBound p.2 := by
    intro p
    dsimp only [nextRBits]
    rw [List.length_append, List.length_flatten, List.map_map]
    have hmap : (((List.range (min (numFrames (psF p.1)) (barrierCntBound p.2))).map
        (List.length ∘ fun _ ↦ frame (encNat (jStarOf p - 1)))).sum) =
        min (numFrames (psF p.1)) (barrierCntBound p.2) *
          (frame (encNat (jStarOf p - 1))).length := by
      simp [Function.comp_def, List.sum_replicate]
    rw [hmap]
    have hj_le : jStarOf p - 1 ≤ p.2.n := (Nat.sub_le _ 1).trans (Nat.min_le_right _ _)
    have hfr_le : (frame (encNat (jStarOf p - 1))).length ≤ 3 * (Nat.log2 p.2.n + 1) := by
      rw [length_frame]; have := length_encNat_le_log2 hj_le; omega
    set S := p.2.n * (Nat.log2 p.2.n + 1) / bbrsBlocks p.2.n
    set L := Nat.log2 p.2.n + 1
    have hcnt_le : min (numFrames (psF p.1)) (barrierCntBound p.2) ≤ 32 * (S + 1) :=
      (Nat.min_le_right _ _).trans (by rw [barrierCntBound_eq_add]; dsimp only [S]; omega)
    have hmul : min (numFrames (psF p.1)) (barrierCntBound p.2) *
        (frame (encNat (jStarOf p - 1))).length ≤ (32 * (S + 1)) * (3 * L) :=
      Nat.mul_le_mul hcnt_le hfr_le
    have h96 : (32 * (S + 1)) * (3 * L) = 96 * ((S + 1) * L) := by ring
    have hmb : barrierMemBound p.2 = 512 * ((S + 1) * L) + 32 := by
      rw [barrierMemBound_eq_add]; dsimp only [S, L]; ring
    have hR := length_psR_le p.1
    omega
  let prefExp (p : List Bool × STCONInstance) : List Bool :=
    frame [false] ++ (frame [] ++ (frame (psU p.1 ++ psF p.1) ++ frame (nextRBits p)))
  have hpref_log : ComputableInLogSpace prefExp (encPair encBits encSTCON) encBits :=
    ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const (frame [false]))
      (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const (frame []))
        (ComputableInLogSpace.bitsAppend
          (ComputableInLogSpace.frame.comp (ComputableInLogSpace.bitsAppend hU_log hF_log))
          (ComputableInLogSpace.frame.comp hnextR_log)))
  have hpref_len : ∀ p : List Bool × STCONInstance,
      (prefExp p).length ≤ 6 * p.1.length + 2 * barrierMemBound p.2 + 6 := by
    intro p
    simp only [prefExp, List.length_append, length_frame, List.length_singleton, List.length_nil]
    have := length_psU_le p.1; have := length_psF_le p.1; have := hnextR_len p; omega
  obtain ⟨pPh, cPh, hPh⟩ :=
    computableInTimeAndSpace_of_logSpace (computableInLogSpace_psPhase.comp hm)
  obtain ⟨pEmp, cEmp, hEmp⟩ := computableInTimeAndSpace_of_logSpace
    (computableInLogSpace_isEmptyBits.comp hF_log)
  obtain ⟨pTl, cTl, hTl⟩ := computableInTimeAndSpace_of_logSpace htail_log
  obtain ⟨pPf, cPf, hPf⟩ := computableInTimeAndSpace_of_logSpace hpref_log
  obtain ⟨pCov, cCov, hCov⟩ := computableInTimeAndSpace_inCoveredBits
  have hcovT_arg : ComputableInLogSpace (fun p : List Bool × STCONInstance ↦ (p, (p.2.t : ℕ)))
      (encPair encBits encSTCON) (encPair (encPair encBits encSTCON) encUnary) :=
    ComputableInLogSpace.pair ComputableInLogSpace.id (computableInLogSpace_stconTgt.comp hI)
  obtain ⟨pCt, cCt, hCt⟩ := computableInTimeAndSpace_comp_logSpace hcovT_arg hCov
  obtain ⟨pMt, hpMt⟩ := exists_poly_length_of_logSpace hcovT_arg
  obtain ⟨C_t, _, hCt_log⟩ := exists_log_poly_bound_ssr pMt
  obtain ⟨pBJ, cBJ, hBJ⟩ := computableInTimeAndSpace_bestJFrame
  obtain ⟨pNF, cNF, hNF⟩ := computableInTimeAndSpace_nextFrontierBits
  let U (p : List Bool × STCONInstance) : ℕ :=
    p.1.length + barrierMemBound p.2 + barrierSRSpace p.2.n + (Nat.log2 p.2.n + 1) ^ 3 +
      Nat.log2 (encPair encBits encSTCON p).length + 1
  have hlogU : ∀ p, Nat.log2 (encPair encBits encSTCON p).length + 1 ≤ U p := fun p ↦ by
    dsimp [U]; omega
  have hPh_inO : ComputableInO (fun p : List Bool × STCONInstance ↦ psPhase p.1)
      (encPair encBits encSTCON) encBool
      (fun p ↦ pPh.eval (encPair encBits encSTCON p).length) (fun p ↦ (cPh + 1) * U p) :=
    ComputableInO.of_bounds hPh 2 (fun _ ↦ by omega)
      (fun p ↦ by have := Nat.mul_le_mul (show cPh ≤ cPh + 1 by omega) (hlogU p); omega)
      (fun p ↦ by
        simp [encBool_apply]
        have := Nat.mul_le_mul_right (U p) (show 1 ≤ cPh + 1 by omega)
        dsimp [U] at this ⊢; omega)
  have hEmp_inO : ComputableInO (fun p : List Bool × STCONInstance ↦ (psF p.1).isEmpty)
      (encPair encBits encSTCON) encBool
      (fun p ↦ pEmp.eval (encPair encBits encSTCON p).length) (fun p ↦ (cEmp + 1) * U p) :=
    ComputableInO.of_bounds hEmp 2 (fun _ ↦ by omega)
      (fun p ↦ by have := Nat.mul_le_mul (show cEmp ≤ cEmp + 1 by omega) (hlogU p); omega)
      (fun p ↦ by
        simp [encBool_apply]
        have := Nat.mul_le_mul_right (U p) (show 1 ≤ cEmp + 1 by omega)
        dsimp [U] at this ⊢; omega)
  have hTl_inO : ComputableInO tailURF (encPair encBits encSTCON) encBits
      (fun p ↦ pTl.eval (encPair encBits encSTCON p).length) (fun p ↦ (cTl + 6) * U p) :=
    ComputableInO.of_bounds hTl 2 (fun _ ↦ by omega)
      (fun p ↦ by have := Nat.mul_le_mul (show cTl ≤ cTl + 6 by omega) (hlogU p); omega)
      (fun p ↦ by
        simp only [encBits_apply]
        have h1 := htail_len p
        have h2 : 6 * U p ≤ (cTl + 6) * U p := Nat.mul_le_mul_right _ (by omega)
        dsimp [U] at h2 ⊢; omega)
  have hPf_inO : ComputableInO prefExp (encPair encBits encSTCON) encBits
      (fun p ↦ pPf.eval (encPair encBits encSTCON p).length) (fun p ↦ (cPf + 8) * U p) :=
    ComputableInO.of_bounds hPf 2 (fun _ ↦ by omega)
      (fun p ↦ by have := Nat.mul_le_mul (show cPf ≤ cPf + 8 by omega) (hlogU p); omega)
      (fun p ↦ by
        simp only [encBits_apply]
        have h1 := hpref_len p
        have h2 : 8 * U p ≤ (cPf + 8) * U p := Nat.mul_le_mul_right _ (by omega)
        dsimp [U] at h2 ⊢; omega)
  have hCt_inO : ComputableInO
      (fun p : List Bool × STCONInstance ↦ inCoveredBits (p, (p.2.t : ℕ)))
      (encPair encBits encSTCON) encBool
      (fun p ↦ pCt.eval (encPair encBits encSTCON p).length)
      (fun p ↦ (cCt * (cCov * C_t + 1) + 1) * U p) :=
    ComputableInO.of_bounds hCt 2 (fun _ ↦ by omega)
      (fun p ↦ by
        have hm1 := (hpMt p).trans (Nat.le_succ _)
        have hlog1 := (Nat.add_le_add_right (natLog2_mono_ssr hm1) 1).trans
          (hCt_log (encPair encBits encSTCON p).length).2
        have h1 : barrierSRSpace p.2.n +
            Nat.log2 (encPair (encPair encBits encSTCON) encUnary (p, (p.2.t : ℕ))).length + 1 ≤
            C_t * U p := by
          have : 1 * barrierSRSpace p.2.n ≤ C_t * barrierSRSpace p.2.n :=
            Nat.mul_le_mul_right _ (by omega)
          have : C_t * U p = C_t * barrierSRSpace p.2.n +
              C_t * (Nat.log2 (encPair encBits encSTCON p).length + 1) +
              C_t * (p.1.length + barrierMemBound p.2 + (Nat.log2 p.2.n + 1) ^ 3) := by
            dsimp only [U]; ring
          omega
        have h2 := (Nat.mul_le_mul_left cCov h1).trans_eq (Nat.mul_assoc _ _ _).symm
        have h3 : (cCov * C_t + 1) * U p = (cCov * C_t) * U p + U p := by ring
        have h4 : cCov * (barrierSRSpace p.2.n +
            Nat.log2 (encPair (encPair encBits encSTCON) encUnary (p, (p.2.t : ℕ))).length + 1) +
            Nat.log2 (encPair encBits encSTCON p).length + 1 ≤ (cCov * C_t + 1) * U p := by
          dsimp [U] at h2 h3 ⊢; omega
        have h5 := (Nat.mul_le_mul_left cCt h4).trans_eq (Nat.mul_assoc _ _ _).symm
        have h6 : (cCt * (cCov * C_t + 1) + 1) * U p = (cCt * (cCov * C_t + 1)) * U p + U p := by
          ring
        dsimp only [Function.comp_apply]; omega)
      (fun p ↦ by simp [encBool_apply]; omega)
  have hBJ_inO : ComputableInO bestJFrame (encPair encBits encSTCON) encBits
      (fun p ↦ pBJ.eval (encPair encBits encSTCON p).length) (fun p ↦ (cBJ + 34) * U p) :=
    ComputableInO.of_bounds hBJ 2 (fun _ ↦ by omega)
      (fun p ↦ by
        have h1 : barrierSRSpace p.2.n + (Nat.log2 p.2.n + 1) ^ 3 +
            Nat.log2 (encPair encBits encSTCON p).length + 1 ≤ U p := by dsimp [U]; omega
        have := Nat.mul_le_mul (show cBJ ≤ cBJ + 34 by omega) h1; omega)
      (fun p ↦ by
        rw [encBits_apply, bestJFrame_eq_frame_unframe, length_frame]
        have h1 := (length_unframe_le _).trans (length_bestTripleBits_le p)
        have hN : Nat.log2 p.2.n + 1 ≤ (Nat.log2 p.2.n + 1) ^ 3 := by
          set N := Nat.log2 p.2.n + 1
          have : 1 ≤ N := by dsimp [N]; omega
          calc N = N * 1 * 1 := by ring
            _ ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul_left N this) this
            _ = N ^ 3 := by ring
        have h2 : 34 * U p ≤ (cBJ + 34) * U p := Nat.mul_le_mul_right _ (by omega)
        dsimp [U] at h2 ⊢; omega)
  have hNF_inO : ComputableInO nextFrontierBits (encPair encBits encSTCON) encBits
      (fun p ↦ pNF.eval (encPair encBits encSTCON p).length) (fun p ↦ (cNF + 1) * U p) :=
    ComputableInO.of_bounds hNF 2 (fun _ ↦ by omega)
      (fun p ↦ by
        have h1 : barrierMemBound p.2 + barrierSRSpace p.2.n +
            Nat.log2 (encPair encBits encSTCON p).length + 1 ≤ U p := by dsimp [U]; omega
        have := Nat.mul_le_mul (show cNF ≤ cNF + 1 by omega) h1; omega)
      (fun p ↦ by
        simp only [encBits_apply]
        have h1 := length_nextFrontierBits_le p
        have h2 : U p ≤ (cNF + 1) * U p := Nat.le_mul_of_pos_left _ (Nat.succ_pos cNF)
        dsimp [U] at h2 ⊢; omega)
  have hConst (w : List Bool) : ComputableInO (fun _ : List Bool × STCONInstance ↦ w)
      (encPair encBits encSTCON) encBits
      (fun p ↦ (encPair encBits encSTCON p).length) (fun _ ↦ w.length) :=
    (ComputableInO.constZero w).mono_le (fun _ ↦ le_rfl) (fun _ ↦ Nat.zero_le _)
  have hDone_inO := (hConst (frame [false])).bitsAppend'
    (((hCt_inO.ite (hConst (frame [true])) (hConst (frame []))).of_enc_eq
      (g := fun p : List Bool × STCONInstance ↦
        frame (if inCoveredBits (p, (p.2.t : ℕ)) then [true] else []))
      fun p ↦ by cases inCoveredBits (p, (p.2.t : ℕ)) <;> rfl).bitsAppend' hTl_inO)
  have hPick_inO := (hConst (frame [true])).bitsAppend' (hBJ_inO.bitsAppend' hTl_inO)
  have hExp_inO := hPf_inO.bitsAppend' hNF_inO
  obtain ⟨cAll, hAll_tm, _⟩ :=
    (hPh_inO.ite hExp_inO (hEmp_inO.ite hDone_inO hPick_inO)).of_enc_eq
      (g := phaseStep) fun _ ↦ rfl
  let pTot : Polynomial ℕ := Polynomial.C (cAll + 1) *
    (pPh + pEmp + pPf + pNF + pCt + pBJ + pTl + Polynomial.C 4 * Polynomial.X + Polynomial.C 8)
  set K_s := (cAll + 1) *
    (cPh + cEmp + cPf + cNF + cCt * (cCov * C_t + 1) + cBJ + cTl + 64)
  refine ⟨pTot, K_s, hAll_tm.mono (fun p ↦ ?_) (fun p ↦ ?_)⟩
  · simp only [pTot, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    split_ifs <;> exact Nat.mul_le_mul (Nat.le_succ cAll) (by omega)
  · have hdist : (cPh + cEmp + cPf + cNF + cCt * (cCov * C_t + 1) + cBJ + cTl + 64) * U p =
        (cPh + 1) * U p + (cEmp + 1) * U p + (cPf + 8) * U p + (cNF + 1) * U p +
        (cCt * (cCov * C_t + 1) + 1) * U p + (cBJ + 34) * U p + (cTl + 6) * U p + 12 * U p := by
      ring
    have hUpos : 1 ≤ U p := by dsimp [U]; omega
    have hK_eq : K_s * U p =
        (cAll + 1) * ((cPh + cEmp + cPf + cNF + cCt * (cCov * C_t + 1) + cBJ + cTl + 64) * U p) :=
      Nat.mul_assoc _ _ _
    dsimp only
    change _ ≤ K_s * U p
    rw [hK_eq]
    exact Nat.mul_le_mul (Nat.le_succ cAll)
      (by simp only [length_frame, List.length_singleton, List.length_nil]; split_ifs <;> omega)

private lemma phaseStep_traj_invariant (I : STCONInstance) (k : ℕ) :
    let st := (barrierStep I)^[k] (barrierInit I)
    let m0 := (fun m ↦ phaseStep (m, I))^[2 * k] (initMem I)
    let m1 := (fun m ↦ phaseStep (m, I))^[2 * k + 1] (initMem I)
    (∃ bBits : List Bool, bBits.length ≤ 1 ∧
      m0 = encPhaseState false bBits (encList encNat st.1) (encList encNat st.2.1)
        (encList encNat st.2.2)) ∧
    m0.length ≤ barrierMemBound I ∧
    m1.length ≤ barrierMemBound I ∧
    (st.2.2 = [] →
      m1 = encPhaseState false (if barrierInCovered I st.1 st.2.1 (I.t : ℕ) then [true] else [])
        (encList encNat st.1) (encList encNat st.2.1) []) := by
  induction k with
  | zero =>
    have hinit : initMem I = encPhaseState false [] (encList encNat []) (encList encNat [])
        (encList encNat [(I.s : ℕ)]) := by
      simp [initMem, encList_nil, encList_cons]
    have hm0_le : (initMem I).length ≤ barrierMemBound I := by
      rw [hinit]
      exact (length_encPhaseState_traj I 0 false (by simp)).1
    have hst_ne : ([(I.s : ℕ)] : List ℕ) ≠ [] := List.cons_ne_nil _ _
    have hnil_lt : ∀ x ∈ ([] : List ℕ), x < I.n := fun _ h ↦ by cases h
    have hs_lt : ∀ u ∈ ([(I.s : ℕ)] : List ℕ), u < I.n := fun u hu ↦ by
      rcases List.mem_singleton.mp hu with rfl; exact I.s.isLt
    obtain ⟨hbt, hbj_le⟩ := bestTripleBits_eq I false [] rfl hnil_lt hnil_lt hs_lt
    have hm1_eq : phaseStep (initMem I, I) =
        encPhaseState true (encNat (barrierBestJ I [] [] [(I.s : ℕ)]))
          (encList encNat []) (encList encNat []) (encList encNat [(I.s : ℕ)]) := by
      rw [hinit]
      dsimp only [phaseStep]
      rw [psPhase_encPhaseState, psF_encPhaseState, isEmpty_encList_of_ne_nil encNat hst_ne]
      simp only [Bool.false_eq_true, ↓reduceIte, stepPick, psU_encPhaseState,
        psR_encPhaseState, psF_encPhaseState]
      rw [bestJFrame_eq_frame_unframe, hbt, encPair_apply, unframe_frame_append]
      rfl
    have hj_len : (encNat (barrierBestJ I [] [] [(I.s : ℕ)])).length ≤ Nat.log2 I.n + 1 :=
      length_encNat_le_log2 (hbj_le.trans (bbrsBlocks_le_self I.n_pos))
    refine ⟨⟨[], by simp, hinit⟩, hm0_le, ?_, fun h ↦ absurd h hst_ne⟩
    have hm1_le : (encPhaseState true (encNat (barrierBestJ I [] [] [(I.s : ℕ)]))
        (encList encNat []) (encList encNat []) (encList encNat [(I.s : ℕ)])).length ≤
        barrierMemBound I := (length_encPhaseState_traj I 0 true hj_len).1
    change (phaseStep (initMem I, I)).length ≤ barrierMemBound I
    rw [hm1_eq]; exact hm1_le
  | succ k ih =>
    obtain ⟨⟨bBits, hbLen, hm0_eq⟩, _, _, hm1_nil⟩ := ih
    set st := (barrierStep I)^[k] (barrierInit I)
    set st' := (barrierStep I)^[k + 1] (barrierInit I)
    have hst'_eq : st' = barrierStep I st := Function.iterate_succ_apply' (barrierStep I) k _
    have hbounds := barrier_traj_bounds I k
    have hlen : st.1.length = st.2.1.length := hbounds.1
    have hu_lt : ∀ u ∈ st.1, u < I.n := hbounds.2.1
    have hr_lt : ∀ r ∈ st.2.1, r < bbrsBlocks I.n := hbounds.2.2.1
    have hf_lt : ∀ u ∈ st.2.2, u < I.n := hbounds.2.2.2.1
    have htot : st.1.length + st.2.2.length ≤
        32 * (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n) + 32 := hbounds.2.2.2.2
    have hr_lt_n : ∀ r ∈ st.2.1, r < I.n := fun r hr ↦
      lt_of_lt_of_le (hr_lt r hr) (bbrsBlocks_le_self I.n_pos)
    have hm2k2_eq : (fun m ↦ phaseStep (m, I))^[2 * (k + 1)] (initMem I) =
        phaseStep (phaseStep ((fun m ↦ phaseStep (m, I))^[2 * k] (initMem I), I), I) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have hm2k3_eq : (fun m ↦ phaseStep (m, I))^[2 * (k + 1) + 1] (initMem I) =
        phaseStep ((fun m ↦ phaseStep (m, I))^[2 * (k + 1)] (initMem I), I) :=
      Function.iterate_succ_apply' _ _ _
    by_cases hf_nil : st.2.2 = []
    · have hst'_id : st' = st := by
        rw [hst'_eq, show st = (st.1, st.2.1, []) from Prod.ext rfl (Prod.ext rfl hf_nil),
          barrierStep_nil_frontier]
      have hm1 : (fun m ↦ phaseStep (m, I))^[2 * k + 1] (initMem I) =
          encPhaseState false (if barrierInCovered I st.1 st.2.1 (I.t : ℕ) then [true] else [])
            (encList encNat st.1) (encList encNat st.2.1) [] := hm1_nil hf_nil
      have hstep_done : phaseStep (encPhaseState false
          (if barrierInCovered I st.1 st.2.1 (I.t : ℕ) then [true] else [])
          (encList encNat st.1) (encList encNat st.2.1) [], I) =
          encPhaseState false (if barrierInCovered I st.1 st.2.1 (I.t : ℕ) then [true] else [])
            (encList encNat st.1) (encList encNat st.2.1) [] := by
        dsimp only [phaseStep]
        rw [psPhase_encPhaseState, psF_encPhaseState]
        simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, stepDone,
          psU_encPhaseState, psR_encPhaseState, psF_encPhaseState]
        rw [inCoveredBits_eq I false _ [] hlen hu_lt hr_lt_n]
        rfl
      have hm0' : (fun m ↦ phaseStep (m, I))^[2 * (k + 1)] (initMem I) =
          encPhaseState false (if barrierInCovered I st.1 st.2.1 (I.t : ℕ) then [true] else [])
            (encList encNat st'.1) (encList encNat st'.2.1) (encList encNat st'.2.2) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply', hm1,
          hstep_done, hst'_id, hf_nil, encList_nil]
      have hm1' : (fun m ↦ phaseStep (m, I))^[2 * (k + 1) + 1] (initMem I) =
          encPhaseState false (if barrierInCovered I st'.1 st'.2.1 (I.t : ℕ) then [true] else [])
            (encList encNat st'.1) (encList encNat st'.2.1) [] := by
        rw [hm2k3_eq, hm0', hst'_id, hf_nil, encList_nil, hstep_done]
      have hblen :
          (if barrierInCovered I st.1 st.2.1 (I.t : ℕ) then [true] else []).length ≤ 1 := by
        split_ifs <;> simp
      have hlen_m0' : ((fun m ↦ phaseStep (m, I))^[2 * (k + 1)] (initMem I)).length ≤
          barrierMemBound I := by
        rw [hm0']
        exact (length_encPhaseState_traj I (k + 1) false (hblen.trans (by omega))).1
      have hblen' : (if barrierInCovered I st'.1 st'.2.1 (I.t : ℕ) then [true] else []).length ≤
          Nat.log2 I.n + 1 := by split_ifs <;> simp
      refine ⟨⟨_, hblen, hm0'⟩, hlen_m0', ?_, fun _ ↦ hm1'⟩
      have hst'_f : encList encNat st'.2.2 = [] := by rw [hst'_id, hf_nil, encList_nil]
      have h := (length_encPhaseState_traj I (k + 1) false hblen').1
      rw [hm1']
      rwa [hst'_f] at h
    · obtain ⟨hbt, hbj_le⟩ := bestTripleBits_eq I false bBits hlen hu_lt hr_lt_n hf_lt
      have hm1_eq : phaseStep ((fun m ↦ phaseStep (m, I))^[2 * k] (initMem I), I) =
          encPhaseState true (encNat (barrierBestJ I st.1 st.2.1 st.2.2))
            (encList encNat st.1) (encList encNat st.2.1) (encList encNat st.2.2) := by
        rw [hm0_eq]
        dsimp only [phaseStep]
        rw [psPhase_encPhaseState, psF_encPhaseState, isEmpty_encList_of_ne_nil encNat hf_nil]
        simp only [Bool.false_eq_true, ↓reduceIte, stepPick,
          psU_encPhaseState, psR_encPhaseState, psF_encPhaseState]
        rw [bestJFrame_eq_frame_unframe, hbt, encPair_apply, unframe_frame_append]
        rfl
      set jStar := barrierBestJ I st.1 st.2.1 st.2.2
      have hj_le_n : jStar ≤ I.n := hbj_le.trans (bbrsBlocks_le_self I.n_pos)
      have hst'_parts : st' = (st.1 ++ st.2.2, st.2.1 ++ List.replicate st.2.2.length (jStar - 1),
          (List.range I.n).filter fun v ↦
            !(barrierInCovered I st.1 st.2.1 v) &&
            barrierInFrontierReach I st.2.2 jStar v &&
            !(barrierInFrontierReach I st.2.2 (jStar - 1) v)) := by
        rw [hst'_eq]
        exact barrierStep_of_ne_nil I st.1 st.2.1 st.2.2 hf_nil
      set mMid := encPhaseState true (encNat jStar) (encList encNat st.1)
        (encList encNat st.2.1) (encList encNat st.2.2)
      have hjStar_eq : jStarOf (mMid, I) = jStar := by
        dsimp only [jStarOf, mMid]
        rw [psJBits_encPhaseState, decodeNatLt_encNat (Nat.lt_succ_of_le hj_le_n),
          Nat.min_eq_left hj_le_n]
      have hnextR_eq : nextRBits (mMid, I) = encList encNat st'.2.1 := by
        dsimp only [nextRBits, mMid]
        rw [psR_encPhaseState, psF_encPhaseState, numFrames_encList,
          Nat.min_eq_left (by rw [barrierCntBound_eq_add]; omega), hjStar_eq, encList_replicate_eq,
          ← encList_append, hst'_parts]
      have hpred_eq : ∀ v, inNextFrontierBits ((mMid, I), v) =
          (!(barrierInCovered I st.1 st.2.1 v) &&
            barrierInFrontierReach I st.2.2 jStar v &&
            !(barrierInFrontierReach I st.2.2 (jStar - 1) v)) := by
        intro v
        dsimp only [inNextFrontierBits]
        rw [hjStar_eq, inCoveredBits_eq I true _ _ hlen hu_lt hr_lt_n v,
          inFrontierBits_eq I true _ _ _ hf_lt jStar v,
          inFrontierBits_eq I true _ _ _ hf_lt (jStar - 1) v]
      have hnf_le : (encList encNat ((List.range I.n).filter fun v ↦
          inNextFrontierBits ((mMid, I), v))).length ≤ barrierMemBound I := by
        have hf_eq : ((List.range I.n).filter fun v ↦ inNextFrontierBits ((mMid, I), v)) =
            st'.2.2 := by rw [hst'_parts]; congr 1; funext v; exact hpred_eq v
        rw [hf_eq]
        exact (length_encPhaseState_traj I (k + 1) false (jBits := []) (by simp)).2
      have hnf_eq : nextFrontierBits (mMid, I) = encList encNat st'.2.2 := by
        rw [nextFrontierBits_eq_of_le (mMid, I) hnf_le, hst'_parts]
        congr 2; funext v; exact hpred_eq v
      have hm0' : (fun m ↦ phaseStep (m, I))^[2 * (k + 1)] (initMem I) =
          encPhaseState false [] (encList encNat st'.1) (encList encNat st'.2.1)
            (encList encNat st'.2.2) := by
        rw [hm2k2_eq, hm1_eq]
        dsimp only [phaseStep]
        rw [show psPhase mMid = true from psPhase_encPhaseState _ _ _ _ _]
        simp only [↓reduceIte, stepExpand, hnextR_eq, hnf_eq]
        rw [encPhaseState_eq_append]
        have hu_eq : psU mMid ++ psF mMid = encList encNat st'.1 := by
          dsimp only [mMid]
          rw [psU_encPhaseState, psF_encPhaseState, ← encList_append, hst'_parts]
        rw [hu_eq]
        simp [List.append_assoc]
      have hlen_m0' : ((fun m ↦ phaseStep (m, I))^[2 * (k + 1)] (initMem I)).length ≤
          barrierMemBound I := by
        rw [hm0']
        exact (length_encPhaseState_traj I (k + 1) false (by simp)).1
      have hbounds' := barrier_traj_bounds I (k + 1)
      have hlen' : st'.1.length = st'.2.1.length := hbounds'.1
      have hu_lt' : ∀ u ∈ st'.1, u < I.n := hbounds'.2.1
      have hr_lt' : ∀ r ∈ st'.2.1, r < bbrsBlocks I.n := hbounds'.2.2.1
      have hf_lt' : ∀ u ∈ st'.2.2, u < I.n := hbounds'.2.2.2.1
      have hr_lt_n' : ∀ r ∈ st'.2.1, r < I.n := fun r hr ↦
        lt_of_lt_of_le (hr_lt' r hr) (bbrsBlocks_le_self I.n_pos)
      by_cases hf'_nil : st'.2.2 = []
      · have hm1' : (fun m ↦ phaseStep (m, I))^[2 * (k + 1) + 1] (initMem I) =
            encPhaseState false
              (if barrierInCovered I st'.1 st'.2.1 (I.t : ℕ) then [true] else [])
              (encList encNat st'.1) (encList encNat st'.2.1) [] := by
          rw [hm2k3_eq, hm0', hf'_nil, encList_nil]
          dsimp only [phaseStep]
          rw [psPhase_encPhaseState, psF_encPhaseState]
          simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, stepDone,
            psU_encPhaseState, psR_encPhaseState, psF_encPhaseState]
          rw [inCoveredBits_eq I false [] [] hlen' hu_lt' hr_lt_n']
          rfl
        have hblen' :
            (if barrierInCovered I st'.1 st'.2.1 (I.t : ℕ) then [true] else []).length ≤
              Nat.log2 I.n + 1 := by split_ifs <;> simp
        refine ⟨⟨[], by simp, hm0'⟩, hlen_m0', ?_, fun _ ↦ hm1'⟩
        have hst'_f : encList encNat st'.2.2 = [] := by rw [hf'_nil, encList_nil]
        have h := (length_encPhaseState_traj I (k + 1) false hblen').1
        rw [hm1']
        rwa [hst'_f] at h
      · obtain ⟨hbt', hbj'_le⟩ := bestTripleBits_eq I false [] hlen' hu_lt' hr_lt_n' hf_lt'
        have hm1' : (fun m ↦ phaseStep (m, I))^[2 * (k + 1) + 1] (initMem I) =
            encPhaseState true (encNat (barrierBestJ I st'.1 st'.2.1 st'.2.2))
              (encList encNat st'.1) (encList encNat st'.2.1) (encList encNat st'.2.2) := by
          rw [hm2k3_eq, hm0']
          dsimp only [phaseStep]
          rw [psPhase_encPhaseState, psF_encPhaseState, isEmpty_encList_of_ne_nil encNat hf'_nil]
          simp only [Bool.false_eq_true, ↓reduceIte, stepPick,
            psU_encPhaseState, psR_encPhaseState, psF_encPhaseState]
          rw [bestJFrame_eq_frame_unframe, hbt', encPair_apply, unframe_frame_append]
          rfl
        have hj'_len :
            (encNat (barrierBestJ I st'.1 st'.2.1 st'.2.2)).length ≤ Nat.log2 I.n + 1 :=
          length_encNat_le_log2 (hbj'_le.trans (bbrsBlocks_le_self I.n_pos))
        refine ⟨⟨[], by simp, hm0'⟩, hlen_m0', ?_, fun h ↦ absurd h hf'_nil⟩
        rw [hm1']
        exact (length_encPhaseState_traj I (k + 1) true hj'_len).1

private lemma computableInTimeAndSpace_barrierSolve :
    ∃ (pTime : Polynomial ℕ) (C : ℕ),
      ComputableInTimeAndSpace barrierSolve encSTCON encBool
        (fun I ↦ pTime.eval (encSTCON I).length)
        (fun I ↦ C * (barrierSRSpace I.n +
          (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n) * (Nat.log2 I.n + 1) +
          (Nat.log2 I.n + 1) ^ 3 + 1)) := by
  have hrounds : ComputableInLogSpace (fun I : STCONInstance ↦ I.n * 2 + 1) encSTCON encUnary :=
    ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryMulConst 2 computableInLogSpace_stconNumVerts)
      (ComputableInLogSpace.const 1)
  have hinit : ComputableInLogSpace initMem encSTCON encBits :=
    ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const (frame [false]))
      (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const (frame []))
        (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const (frame []))
          (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const (frame []))
            (ComputableInLogSpace.frame.comp
              (ComputableInLogSpace.unaryToBinary
                computableInLogSpace_stconSrc).encoding_comp))))
  obtain ⟨pStep, cStep, hStep⟩ := computableInTimeAndSpace_phaseStep
  obtain ⟨pM, hpM⟩ := exists_poly_length_of_logSpace computableInLogSpace_barrierMemBound
  obtain ⟨C_In, _, hCIn⟩ := exists_log_poly_bound_ssr
    (Polynomial.C 2 * pM + Polynomial.X + Polynomial.C 4)
  have htraj_all : ∀ (I : STCONInstance) (k : ℕ),
      ((fun m ↦ phaseStep (m, I))^[k] (initMem I)).length ≤ barrierMemBound I := by
    intro I k
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by omega]; exact (phaseStep_traj_invariant I j).2.1
    · exact (phaseStep_traj_invariant I j).2.2.1
  obtain ⟨pIter, cIter, hIter⟩ := computableInTimeAndSpace_iterate_bits
    (rounds := fun I : STCONInstance ↦ I.n * 2 + 1) (memBound := barrierMemBound)
    (initMem := initMem) (step := phaseStep)
    (sMax := fun I ↦ cStep * (2 * barrierMemBound I + barrierSRSpace I.n +
      (Nat.log2 I.n + 1) ^ 3 + C_In * (Nat.log2 (encSTCON I).length + 1)))
    hrounds computableInLogSpace_barrierMemBound hinit hStep
    (fun I ↦ htraj_all I 0)
    (fun I k _ ↦ by
      have h := htraj_all I (k + 1)
      rwa [Function.iterate_succ_apply'] at h)
    (fun I k _ ↦ by
      refine Nat.mul_le_mul_left cStep ?_
      have hlen_k := htraj_all I k
      have hm_le : barrierMemBound I ≤ pM.eval (encSTCON I).length := by
        simpa [encUnary_apply] using hpM I
      have hpair_le : (encPair encBits encSTCON
          (((fun m ↦ phaseStep (m, I))^[k] (initMem I)), I)).length ≤
          (Polynomial.C 2 * pM + Polynomial.X + Polynomial.C 4).eval (encSTCON I).length + 1 := by
        rw [length_encPair, encBits_apply]
        dsimp only
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hlog := (Nat.add_le_add_right (natLog2_mono_ssr hpair_le) 1).trans
        (hCIn (encSTCON I).length).2
      dsimp only
      omega)
  have hext_log : ComputableInLogSpace extractAns encBits encBool :=
    (ComputableInLogSpace.bitsHeadD false).comp computableInLogSpace_psJBits
  obtain ⟨pExt, cExt, hExt⟩ := computableInTimeAndSpace_of_logSpace hext_log
  obtain ⟨cComp, hComp⟩ := hIter.comp_space hExt
  have hfn_eq : extractAns ∘ (fun I ↦ (fun m ↦ phaseStep (m, I))^[I.n * 2 + 1] (initMem I)) =
      barrierSolve := by
    funext I
    dsimp only [Function.comp_apply, extractAns]
    rw [barrierSolve_eq_inCovered, show I.n * 2 + 1 = 2 * I.n + 1 by omega]
    have hfin := (phaseStep_traj_invariant I I.n).2.2.2 (barrier_frontier_nil I)
    rw [hfin, psJBits_encPhaseState]
    cases barrierInCovered I ((barrierStep I)^[I.n] (barrierInit I)).1
      ((barrierStep I)^[I.n] (barrierInit I)).2.1 (I.t : ℕ) <;> rfl
  rw [hfn_eq] at hComp
  obtain ⟨C_M, _, hCM⟩ := exists_log_poly_bound_ssr pM
  let pSpI : Polynomial ℕ := Polynomial.C cIter *
    (pM + Polynomial.C cStep * (Polynomial.C 2 * pM +
      Polynomial.C 3 * (Polynomial.X + Polynomial.C 1) ^ 2 + (Polynomial.X + Polynomial.C 1) ^ 3 +
      Polynomial.C C_In * (Polynomial.X + Polynomial.C 1)) + Polynomial.X + Polynomial.C 1) +
    Polynomial.C cExt * (pM + Polynomial.C 1) + Polynomial.X + pM + Polynomial.C 6
  let pFinal : Polynomial ℕ := Polynomial.C cComp *
    ((pExt.comp pM + Polynomial.C 1) * (pIter + Polynomial.C 1) *
      (Polynomial.X + Polynomial.C 1) ^ 2 * (pSpI + Polynomial.C 1) ^ 3)
  set K_sp := (cComp + 1) *
    (cIter * (544 + cStep * (1088 + 5 * C_In + 2) + 5) + cExt * (5 * C_M) + 5 * C_M + 12)
  refine ⟨pFinal, K_sp, hComp.mono (fun I ↦ ?_) (fun I ↦ ?_)⟩
  · set L := (encSTCON I).length
    set finMem := (fun m ↦ phaseStep (m, I))^[I.n * 2 + 1] (initMem I)
    have hm_le : barrierMemBound I ≤ pM.eval L := by
      have h := hpM I; rw [encUnary_apply, List.length_replicate] at h; exact h
    have hfin_le : finMem.length ≤ pM.eval L := (htraj_all I _).trans hm_le
    have hn_le : I.n ≤ L := (length_encSTCON_bounds I).1
    have hsr_le : barrierSRSpace I.n ≤ 3 * (L + 1) ^ 2 := by
      have hr_le := (bbrsDepth_le_log2 I.n).trans (Nat.log2_le_self I.n)
      have hb_le := bbrsBlocks_le_self I.n_pos
      have hq_le := bbrsBlockSize_le_self I.n_pos
      calc barrierSRSpace I.n ≤ (L + 1) * (3 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3 * (L + 1) ^ 2 := by ring
    have hlogn : Nat.log2 I.n + 1 ≤ L + 1 := by
      have := (natLog2_mono_ssr hn_le).trans (Nat.log2_le_self L); omega
    have hcube : (Nat.log2 I.n + 1) ^ 3 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_left hlogn 3
    have hlogL : Nat.log2 L + 1 ≤ L + 1 := Nat.add_le_add_right (Nat.log2_le_self L) 1
    have hlog_fin : Nat.log2 finMem.length + 1 ≤ pM.eval L + 1 := by
      have := Nat.log2_le_self finMem.length; omega
    have heL : (encNat (L + 1)).length ≤ L + 2 :=
      (length_encNat_le_log2 (le_refl (L + 1))).trans (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have heF : (encNat (finMem.length + 1)).length ≤ pM.eval L + 2 :=
      (length_encNat_le_log2 (Nat.add_le_add_right hfin_le 1)).trans
        (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have hpE := poly_eval_mono hfin_le pExt
    have hst_le : cStep * (2 * barrierMemBound I + barrierSRSpace I.n + (Nat.log2 I.n + 1) ^ 3 +
        C_In * (Nat.log2 L + 1)) ≤
        cStep * (2 * pM.eval L + 3 * (L + 1) ^ 2 + (L + 1) ^ 3 + C_In * (L + 1)) :=
      Nat.mul_le_mul_left cStep (by have := Nat.mul_le_mul_left C_In hlogL; omega)
    have hit_le : cIter * (barrierMemBound I + cStep * (2 * barrierMemBound I +
        barrierSRSpace I.n + (Nat.log2 I.n + 1) ^ 3 + C_In * (Nat.log2 L + 1)) +
        Nat.log2 L + 1) ≤
        cIter * (pM.eval L + cStep * (2 * pM.eval L + 3 * (L + 1) ^ 2 + (L + 1) ^ 3 +
          C_In * (L + 1)) + L + 1) := Nat.mul_le_mul_left cIter (by omega)
    have hext_le : cExt * (Nat.log2 finMem.length + 1) ≤ cExt * (pM.eval L + 1) :=
      Nat.mul_le_mul_left cExt hlog_fin
    have hsp_le : cIter * (barrierMemBound I + cStep * (2 * barrierMemBound I +
        barrierSRSpace I.n + (Nat.log2 I.n + 1) ^ 3 + C_In * (Nat.log2 L + 1)) +
        Nat.log2 L + 1) + cExt * (Nat.log2 finMem.length + 1) + (encNat (L + 1)).length +
        (encNat (finMem.length + 1)).length + 1 ≤ pSpI.eval L + 1 := by
      simp only [pSpI, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    dsimp only [encBits_apply, pFinal]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_X]
    gcongr
  · set L := (encSTCON I).length
    set finMem := (fun m ↦ phaseStep (m, I))^[I.n * 2 + 1] (initMem I)
    set N := Nat.log2 I.n + 1
    set U := barrierSRSpace I.n + (I.n * N / bbrsBlocks I.n) * N + N ^ 3 + 1
    have hN : N = Nat.log2 I.n + 1 := rfl
    have hU : U = barrierSRSpace I.n + (I.n * N / bbrsBlocks I.n) * N + N ^ 3 + 1 := rfl
    have hN_le_N3 : N ≤ N ^ 3 := by
      have : 1 ≤ N := by omega
      calc N = N * 1 * 1 := by ring
        _ ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul_left N this) this
        _ = N ^ 3 := by ring
    have hlogL_le : Nat.log2 L + 1 ≤ 5 * U := by
      have h1 := (length_encSTCON_bounds I).2
      have hL_eq : (encSTCON I).length = L := rfl
      rw [hL_eq] at h1
      omega
    have hmb_le : barrierMemBound I ≤ 544 * U := by
      have h1 : barrierMemBound I = 512 * ((I.n * N / bbrsBlocks I.n) * N) + 512 * N + 32 := by
        rw [barrierMemBound_eq_add]; dsimp only [N]; ring
      omega
    have hm_poly : barrierMemBound I ≤ pM.eval L := by
      have h := hpM I; rw [encUnary_apply, List.length_replicate] at h; exact h
    have hfin_le : finMem.length ≤ pM.eval L := (htraj_all I _).trans hm_poly
    have heF : (encNat (finMem.length + 1)).length ≤ (5 * C_M) * U := by
      have h1 := (length_encNat_mono (Nat.add_le_add_right hfin_le 1)).trans (hCM L).1
      have h2 := (Nat.mul_le_mul_left C_M hlogL_le).trans_eq
        (by ring : C_M * (5 * U) = (5 * C_M) * U)
      exact h1.trans h2
    have hlogF : Nat.log2 finMem.length + 1 ≤ (5 * C_M) * U :=
      (log2_succ_le_length_encNat _).trans heF
    have heL : (encNat (L + 1)).length ≤ 11 * U := by
      have := length_encNat_le_log2_add_two (j := L + 1) (N := L) (le_refl _)
      omega
    have hstep_U : cStep * (2 * barrierMemBound I + barrierSRSpace I.n + N ^ 3 +
        C_In * (Nat.log2 L + 1)) ≤ (cStep * (1088 + 5 * C_In + 2)) * U := by
      have h1 := (Nat.mul_le_mul_left C_In hlogL_le).trans_eq
        (by ring : C_In * (5 * U) = (5 * C_In) * U)
      have h2 : (1088 + 5 * C_In + 2) * U = 1088 * U + (5 * C_In) * U + 2 * U := by ring
      exact (Nat.mul_le_mul_left cStep (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm
    have hiter_U : cIter * (barrierMemBound I + cStep * (2 * barrierMemBound I +
        barrierSRSpace I.n + N ^ 3 + C_In * (Nat.log2 L + 1)) + Nat.log2 L + 1) ≤
        (cIter * (544 + cStep * (1088 + 5 * C_In + 2) + 5)) * U := by
      have h1 : (544 + cStep * (1088 + 5 * C_In + 2) + 5) * U =
          544 * U + (cStep * (1088 + 5 * C_In + 2)) * U + 5 * U := by ring
      exact (Nat.mul_le_mul_left cIter (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm
    have hext_U : cExt * (Nat.log2 finMem.length + 1) ≤ (cExt * (5 * C_M)) * U :=
      (Nat.mul_le_mul_left cExt hlogF).trans_eq (Nat.mul_assoc _ _ _).symm
    have hdist : (cIter * (544 + cStep * (1088 + 5 * C_In + 2) + 5) +
        cExt * (5 * C_M) + 5 * C_M + 12) * U =
        (cIter * (544 + cStep * (1088 + 5 * C_In + 2) + 5)) * U +
        (cExt * (5 * C_M)) * U + (5 * C_M) * U + 12 * U := by ring
    dsimp only [encBits_apply, K_sp]
    exact (Nat.mul_le_mul (Nat.le_succ cComp) (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm

/-- **Sublinear-Space, Polynomial-Time Directed `s`–`t` Connectivity**
(G. Barnes, J. F. Buss, W. L. Ruzzo, and B. Schieber, "A sublinear space, polynomial time
algorithm for directed s-t connectivity", *SIAM Journal on Computing* 27 (1998), no. 5,
1273–1282, Theorem 1.1 and Theorem 3.3, `doi:10.1137/S0097539793256272`):
there exist a real constant `c > 0`, a constant factor `C : ℕ`, and a polynomial `pTime` with
natural-number coefficients such that directed `s`–`t` connectivity (`Cslib.Complexity.STCON`) on
`n`-vertex directed graphs (`I : Cslib.Complexity.STCONInstance`, encoded by `encSTCON`) is
decidable deterministically in time `pTime(|encSTCON I|)` and work-tape space at most
`⌈C * (n / 2 ^ (c * √(log₂ n))) + C⌉₊`. -/
theorem barnes_buss_ruzzo_schieber_stcon :
    ∃ (c : ℝ) (C : ℕ) (pTime : Polynomial ℕ),
      0 < c ∧
      Turing.MultiTapeTM.DecidableInTimeAndSpace Cslib.Complexity.STCON
        Cslib.Complexity.encSTCON
        (fun I ↦ pTime.eval (Cslib.Complexity.encSTCON I).length)
        (fun I ↦ Nat.ceil ((C : ℝ) * ((I.n : ℝ) /
          (2 : ℝ) ^ (c * Real.sqrt (Real.logb 2 (I.n : ℝ)))) + (C : ℝ))) := by
  obtain ⟨pTime, C_tm, htm⟩ := computableInTimeAndSpace_barrierSolve
  obtain ⟨K, hK⟩ := bbrs_space_terms_le_sublinear
  refine ⟨1 / 2, C_tm * (K + 1), pTime, by norm_num, ?_⟩
  rw [decidableInTimeAndSpace_iff]
  refine ⟨barrierSolve, htm.mono (fun _ ↦ le_rfl) fun I ↦ ?_,
    fun I ↦ (barrierSolve_eq_true_iff I).symm⟩
  have hreal : ((C_tm * (barrierSRSpace I.n +
      (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n) * (Nat.log2 I.n + 1) +
      (Nat.log2 I.n + 1) ^ 3 + 1) : ℕ) : ℝ) ≤
      ((C_tm * (K + 1) : ℕ) : ℝ) * ((I.n : ℝ) /
        (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 (I.n : ℝ)))) +
      ((C_tm * (K + 1) : ℕ) : ℝ) := by
    have hK_I := hK I.n_pos
    set Q : ℝ := (I.n : ℝ) / (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 (I.n : ℝ)))
    have hQ_nonneg : 0 ≤ Q := by
      have : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n_pos
      positivity
    have hsum : ((barrierSRSpace I.n +
        (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n) * (Nat.log2 I.n + 1) +
        (Nat.log2 I.n + 1) ^ 3 + 1 : ℕ) : ℝ) ≤
        ((K + 1 : ℕ) : ℝ) * Q + ((K + 1 : ℕ) : ℝ) := by
      rw [barrierSRSpace_eq_mul]
      push_cast at hK_I ⊢
      linarith
    push_cast
    have hC : (0 : ℝ) ≤ (C_tm : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hsum hC
    push_cast at hmul
    linarith
  have hceil := Nat.ceil_mono hreal
  rwa [Nat.ceil_natCast] at hceil

/-- **Exponent-form corollary of Barnes–Buss–Ruzzo–Schieber**: directed `s`–`t` connectivity
on `n`-vertex graphs is decidable deterministically in polynomial time and work-tape space at most
`⌈C * n ^ (1 - c / √(log₂ n))⌉₊` for some constants `c > 0` and `C : ℕ`. -/
theorem stcon_decidable_in_polyTime_rpow_sub_inv_sqrt_log :
    ∃ (c : ℝ) (C : ℕ) (pTime : Polynomial ℕ),
      0 < c ∧
      Turing.MultiTapeTM.DecidableInTimeAndSpace Cslib.Complexity.STCON
        Cslib.Complexity.encSTCON
        (fun I ↦ pTime.eval (Cslib.Complexity.encSTCON I).length)
        (fun I ↦ Nat.ceil ((C : ℝ) *
          (I.n : ℝ) ^ (1 - c / Real.sqrt (Real.logb 2 (I.n : ℝ))))) := by
  obtain ⟨c, C, pTime, hc, hdec⟩ := barnes_buss_ruzzo_schieber_stcon
  set K : ℕ := Nat.ceil ((2 : ℝ) ^ (c ^ 2)) + 1
  refine ⟨c, C * K, pTime, hc, hdec.mono (fun _ ↦ le_rfl) fun I ↦ ?_⟩
  apply Nat.ceil_mono
  have hn : 1 ≤ I.n := I.n_pos
  rw [rpow_one_sub_div_sqrt_logb_eq hn c]
  set q : ℝ := (I.n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt (Real.logb 2 (I.n : ℝ)))
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < I.n := by exact_mod_cast I.n_pos
    positivity
  have hlow : (2 : ℝ) ^ (-c ^ 2) ≤ q :=
    two_rpow_neg_sq_le_div_two_rpow_mul_sqrt_logb hn hc
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c ^ 2) * q := by
    have hprod : (2 : ℝ) ^ (c ^ 2) * (2 : ℝ) ^ (-c ^ 2) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (c ^ 2)]
  have hK : (2 : ℝ) ^ (c ^ 2) + 1 ≤ (K : ℝ) := by
    push_cast [K]
    linarith [Nat.le_ceil ((2 : ℝ) ^ (c ^ 2))]
  push_cast
  calc (C : ℝ) * q + (C : ℝ)
      = (C : ℝ) * (q + 1) := by ring
    _ ≤ (C : ℝ) * (q + (2 : ℝ) ^ (c ^ 2) * q) := by
          gcongr
    _ = (C : ℝ) * (((2 : ℝ) ^ (c ^ 2) + 1) * q) := by ring
    _ ≤ (C : ℝ) * ((K : ℝ) * q) := by
          gcongr
    _ = (C : ℝ) * (K : ℝ) * q := by ring

end PaperLib.Computability
