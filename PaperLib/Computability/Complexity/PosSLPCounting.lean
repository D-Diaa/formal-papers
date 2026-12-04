/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy
public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.ResidueSign
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import PaperLib.Computability.Complexity.PosSLP

import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Arithmetic
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.BoundedSearch
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.DyadicFirstFlag
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.DyadicSummation
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.FirstEventSign
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Primality
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.PrimeCofactor
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Range
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.SignParameters
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight Counting-Hierarchy Upper Bound for Residue Sign Recovery and `PosSLP`

This module proves unconditionally under standard Lean axioms that `PosSLP` belongs to
$\mathsf{P}^{\mathsf{PP}^{\mathsf{PP}^{\mathsf{PP}}}}$ (`∃ A ∈ CountingLevel 3 encBits,
PosSLP ∈ PWithOracle A encIntSLP`) and hence to `CountingLevel 4 encIntSLP`.

The proof sharpens the general modular-residue sign recovery pipeline in three steps:
1. **Polynomial-time primality (`P`)**: `Cslib.Complexity.primes_mem_P` (AKS) places `primeTest`
   and `primeWindowTest` at level `0` (`ComputableInPolyTime`).
2. **Level-1 prime cofactors (`CountingFunction 1`)**: using AKS, a primitive root modulo a prime
   `p` is certified in `P` by a flat prime-factorization list of `p - 1` of bit-length
   `(p.size + 1) * p.size`. Monotone binary search over an existential `CountingFunction 1` oracle
   computes a primitive root `g` in `CountingFunction 1`, and a single `CountingFunction.sum_range`
   over `(q, e)` sums the discrete logarithms modulo `p` in `CountingFunction 1`, placing
   `primeCofactor` and `primeWindowCoefficient` in `CountingFunction 1` and `residueWindowNumerator`
   in `CountingFunction 2`.
3. **One-level first-event binary search (`a + 1`)**: monotone binary search over a single
   `CountingFunction.exists_range` predicate computes `firstEventTest`, `firstEventSign`, and
   `dyadicFirstFlagSign` in `CountingFunction (a + 1)` rather than `CountingFunction (a + 2)`,
   placing `IntegerResidueAccess.primeWindowSign` (for `P`-time residues) and `PosSLP` in
   `CountingFunction 3`, i.e., $\mathsf{P}^{\mathsf{PP}^{\mathsf{PP}^{\mathsf{PP}}}}$.

## Main results

* `PaperLib.Computability.computableInPolyTime_primeTest`: `Cslib.Complexity.primeTest` is
  computable in deterministic polynomial time (from AKS).
* `PaperLib.Computability.binarySearch_mem_CountingFunction`: monotone binary search over a
  polynomial-bit binary range preserves `CountingFunction a`.
* `PaperLib.Computability.firstEventTest_mem_CountingFunction_succ`,
  `PaperLib.Computability.dyadicFirstFlagSign_mem_succ`: one-level first-event search and dyadic
  flag classification in `CountingFunction (a + 1)`.
* `PaperLib.Computability.primeCofactor_mem_countingFunction_one`,
  `PaperLib.Computability.sign_mem_CountingFunction_tight`: tight `CountingFunction 1` cofactor
  evaluation and `CountingFunction (max a 1 + 2)` modular sign recovery.
* `PaperLib.Computability.posSLP_mem_P_countingLevel_three`,
  `PaperLib.Computability.posSLP_mem_countingLevel_four`: Allender–Bürgisser–Kjeldgaard-Pedersen–
  Miltersen upper bound $\mathrm{PosSLP} \in \mathsf{P}^{\mathsf{PP}^{\mathsf{PP}^{\mathsf{PP}}}}
  \subseteq \mathsf{C}_4\mathsf{P}$ proved unconditionally under standard Lean axioms.

## References

* E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), *On the complexity
  of numerical analysis*, SIAM Journal on Computing 38(5):1987–2006, Theorem 2.2,
  `doi:10.1137/070697926`.
* M. Agrawal, N. Kayal, and N. Saxena (2004), *PRIMES is in P*, Annals of Mathematics
  160(2):781–793, `doi:10.4007/annals.2004.160.781`.
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Circuits Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators

/-! ### Polynomial-Time Primality from AKS -/

/-- `Cslib.Complexity.primeTest` is computable in deterministic polynomial time (via AKS,
`Cslib.Complexity.primes_mem_P`). -/
@[fun_prop]
theorem computableInPolyTime_primeTest : ComputableInPolyTime primeTest encNat encBool := by
  obtain ⟨f, hf, hspec⟩ := Cslib.Complexity.primes_mem_P
  have hfeq : f = primeTest := funext fun n ↦ by
    rw [Bool.eq_iff_iff]
    simpa [primeTest] using (hspec n).symm
  exact hfeq ▸ hf

/-- Prime-window membership `primeWindowTest` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_primeWindowTest {α : Type} {enc : α ↪ List Bool}
    {Y L p : α → ℕ}
    (hY : ComputableInPolyTime Y enc encNat)
    (hL : ComputableInPolyTime L enc encNat)
    (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun x ↦ primeWindowTest (Y x) (L x) (p x)) enc encBool := by
  open ComputableInPolyTime in
  refine (bool_and' (computableInPolyTime_primeTest.comp hp)
    (decide_and (binary_lt' hL hp) (binary_le' hp hY))).of_enc_eq fun x ↦ congrArg encBool rfl

/-! ### Monotone Binary Search Preserving `CountingFunction a` -/

private def binarySearchStep {α : Type} (pred : α × ℕ → Bool) (x : α) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.1 < st.2 then
    let mid := (st.1 + st.2) / 2
    if pred (x, mid) then (st.1, mid) else (mid + 1, st.2)
  else st

/-- Binary search for the smallest index `k < hi x` satisfying a monotone predicate `pred (x, ·)`
(returning `hi x` if no such index exists). -/
def binarySearch {α : Type} (pred : α × ℕ → Bool) (hi : α → ℕ) (x : α) : ℕ :=
  ((binarySearchStep pred x)^[(hi x).size + 1] (0, hi x)).1

/-- Correctness of `binarySearch` for any predicate monotone in its second argument. -/
theorem binarySearch_spec {α : Type} {pred : α × ℕ → Bool} {hi : α → ℕ} {x : α}
    (hmono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → pred (x, m₁) = true → pred (x, m₂) = true) :
    let k := binarySearch pred hi x
    k ≤ hi x ∧ (∀ j < k, pred (x, j) = false) ∧ (k < hi x → pred (x, k) = true) := by
  have hinv : ∀ t : ℕ,
      let st := (binarySearchStep pred x)^[t] (0, hi x)
      st.1 ≤ st.2 ∧ st.2 ≤ hi x ∧
      (∀ j < st.1, pred (x, j) = false) ∧
      (st.2 < hi x → pred (x, st.2) = true) ∧
      st.2 - st.1 ≤ hi x / 2 ^ t := by
    intro t
    induction t with
    | zero =>
      refine ⟨Nat.zero_le _, le_rfl, fun j hj ↦ (Nat.not_lt_zero j hj).elim,
        fun h ↦ (lt_irrefl _ h).elim, by simp⟩
    | succ t ih =>
      set st := (binarySearchStep pred x)^[t] (0, hi x) with hst
      obtain ⟨h12, h2hi, hlo, hhi, hgap⟩ :
          st.1 ≤ st.2 ∧ st.2 ≤ hi x ∧ (∀ j < st.1, pred (x, j) = false) ∧
          (st.2 < hi x → pred (x, st.2) = true) ∧ st.2 - st.1 ≤ hi x / 2 ^ t := ih
      rw [Function.iterate_succ_apply', ← hst]
      dsimp only [binarySearchStep]
      split_ifs with hlt hmid
      · set mid := (st.1 + st.2) / 2
        have h1m : st.1 ≤ mid := by omega
        have hm2 : mid < st.2 := by omega
        refine ⟨h1m, hm2.le.trans h2hi, hlo, fun _ ↦ hmid, ?_⟩
        have hhalf : mid - st.1 ≤ (st.2 - st.1) / 2 := by omega
        exact hhalf.trans ((Nat.div_le_div_right hgap).trans
          (by rw [Nat.div_div_eq_div_mul, ← pow_succ]))
      · set mid := (st.1 + st.2) / 2
        have hmid_f : pred (x, mid) = false := Bool.eq_false_iff.mpr hmid
        refine ⟨by omega, h2hi, fun j hj ↦ ?_, hhi, ?_⟩
        · by_contra hnt
          have htrue : pred (x, j) = true := Bool.eq_true_of_not_eq_false hnt
          have hmtrue : pred (x, mid) = true := hmono j mid (by omega) htrue
          rw [hmid_f] at hmtrue
          cases hmtrue
        · have hhalf : st.2 - (mid + 1) ≤ (st.2 - st.1) / 2 := by omega
          exact hhalf.trans ((Nat.div_le_div_right hgap).trans
            (by rw [Nat.div_div_eq_div_mul, ← pow_succ]))
      · have heq : st.1 = st.2 := by omega
        refine ⟨h12, h2hi, hlo, hhi, by rw [heq, Nat.sub_self]; exact Nat.zero_le _⟩
  obtain ⟨h12, h2hi, hlo, hhi, hgap⟩ := hinv ((hi x).size + 1)
  have hlt_pow : hi x < 2 ^ ((hi x).size + 1) :=
    (Nat.lt_size_self (hi x)).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hzero : hi x / 2 ^ ((hi x).size + 1) = 0 := Nat.div_eq_of_lt hlt_pow
  have heq : ((binarySearchStep pred x)^[(hi x).size + 1] (0, hi x)).1 =
      ((binarySearchStep pred x)^[(hi x).size + 1] (0, hi x)).2 := by omega
  change ((binarySearchStep pred x)^[(hi x).size + 1] (0, hi x)).1 ≤ hi x ∧ _
  refine ⟨heq ▸ h2hi, hlo, fun hk ↦ ?_⟩
  change pred (x, ((binarySearchStep pred x)^[(hi x).size + 1] (0, hi x)).1) = true
  rw [heq]
  exact hhi (heq ▸ hk)

/-- Binary search over `[0, hi x)` preserves `CountingFunction a` (no extra counting level). -/
theorem binarySearch_mem_CountingFunction {α : Type} {enc : α ↪ List Bool} {a : ℕ}
    {pred : α × ℕ → Bool} {hi : α → ℕ}
    (hpred : pred ∈ CountingFunction a (encPair enc encNat) encBool)
    (hhi : ComputableInPolyTime hi enc encNat) :
    binarySearch pred hi ∈ CountingFunction a enc encNat := by
  obtain ⟨A, hA, prog, hprog_ppt, hprog_eq⟩ := hpred
  let stepQ (x : α) (st : ℕ × ℕ) : WordQueryComp Unit (ℕ × ℕ) :=
    if st.1 < st.2 then
      (fun b ↦ if b then (st.1, (st.1 + st.2) / 2) else ((st.1 + st.2) / 2 + 1, st.2)) <$>
        prog (x, (st.1 + st.2) / 2)
    else pure st
  have hmid_poly : ComputableInPolyTime
      (fun p : α × (ℕ × ℕ) ↦ (p.2.1 + p.2.2) / 2)
      (encPair enc (encPair encNat encNat)) encNat := by
    open ComputableInPolyTime in
    have hs := snd enc (encPair encNat encNat)
    exact binary_div.comp ((binary_add' hs.fst' hs.snd').prod (const 2))
  have hstep_ppt : IsOraclePPTOn (encPair enc (encPair encNat encNat)) (encPair encNat encNat)
      (fun p ↦ OracleComp.interpret ProbOracleComp.query (stepQ p.1 p.2)) := by
    open ComputableInPolyTime in
    have hcond : ComputableInPolyTime (fun p : α × (ℕ × ℕ) ↦ decide (p.2.1 < p.2.2))
        (encPair enc (encPair encNat encNat)) encBool :=
      binary_lt' (snd enc (encPair encNat encNat)).fst' (snd enc (encPair encNat encNat)).snd'
    have hyes : IsOraclePPTOn (encPair enc (encPair encNat encNat)) (encPair encNat encNat)
        (fun p ↦ (fun b ↦ if b then (p.2.1, (p.2.1 + p.2.2) / 2)
          else ((p.2.1 + p.2.2) / 2 + 1, p.2.2)) <$>
          OracleComp.interpret ProbOracleComp.query (prog (p.1, (p.2.1 + p.2.2) / 2))) := by
      have hcall := hprog_ppt.preprocess ((fst enc (encPair encNat encNat)).prod hmid_poly)
      have hpost : ComputableInPolyTime
          (fun pb : (α × (ℕ × ℕ)) × Bool ↦
            if pb.2 then (pb.1.2.1, (pb.1.2.1 + pb.1.2.2) / 2)
            else ((pb.1.2.1 + pb.1.2.2) / 2 + 1, pb.1.2.2))
          (encPair (encPair enc (encPair encNat encNat)) encBool) (encPair encNat encNat) := by
        have hst := (fst (encPair enc (encPair encNat encNat)) encBool).snd'
        have hm := hmid_poly.comp (fst (encPair enc (encPair encNat encNat)) encBool)
        exact (snd _ encBool).ite' (hst.fst'.prod hm) ((binary_add' hm (const 1)).prod hst.snd')
      exact hcall.map_with hpost
    have hno : IsOraclePPTOn (Operation := Unit) (encPair enc (encPair encNat encNat))
        (encPair encNat encNat) (fun p ↦ pure p.2) :=
      (snd enc (encPair encNat encNat)).isOraclePPTOn
    have hite := IsOraclePPTOn.ite hcond hyes hno
    convert hite using 1
    funext p
    dsimp only [stepQ]
    split_ifs <;> simp
  have hcount : ComputableInPolyTime (fun x ↦ (hi x).size + 1) enc encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hhi) (.const 1)
  have hinit : ComputableInPolyTime (fun x ↦ (0, hi x)) enc (encPair encNat encNat) :=
    (ComputableInPolyTime.const 0).prod hhi
  let inv (x : α) (_ : ℕ) (st : ℕ × ℕ) : Prop := st.1 ≤ st.2 ∧ st.2 ≤ hi x
  have hiter_ppt := (IsOraclePPTOn.iterateWith_spec
    (step := fun x st ↦ OracleComp.interpret ProbOracleComp.query (stepQ x st))
    hcount hinit hstep_ppt inv
    (fun x ↦ ⟨Nat.zero_le _, le_rfl⟩)
    (fun x _ st _ ⟨h12, h2hi⟩ next hnext ↦ by
      change next ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (stepQ x st))
        at hnext
      dsimp only [stepQ] at hnext
      split_ifs at hnext with hlt
      · rw [OracleComp.interpret_map] at hnext
        obtain ⟨b, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        cases b <;> dsimp only [inv] <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      · rw [OracleComp.interpret_pure] at hnext
        rw [OracleComp.eq_of_mem_supportWith_pure hnext]; exact ⟨h12, h2hi⟩)
    (size := fun x ↦ 4 * (encNat (hi x)).length + 4)
    (((PolyBounded.const 4).mul hhi.polyBounded_length).add (.const 4))
    (fun x _ st _ ⟨h12, h2hi⟩ ↦ by
      have hs1 : (encNat st.1).length ≤ (encNat (hi x)).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (h12.trans h2hi)
      have hs2 : (encNat st.2).length ≤ (encNat (hi x)).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size h2hi
      rw [length_encPair]; omega)).1
  refine ⟨A, hA, fun x ↦ Prod.fst <$> OracleComp.iterate ((hi x).size + 1) (stepQ x) (0, hi x),
    ?_, fun x ↦ ?_⟩
  · have hmap := hiter_ppt.map (ComputableInPolyTime.fst encNat encNat)
    convert hmap using 1
    funext x
    rw [OracleComp.interpret_map, OracleComp.interpret_iterate]
  · rw [OracleComp.interpret_map]
    change (OracleComp.interpret (m := Id) (languageOracle A)
      (OracleComp.iterate ((hi x).size + 1) (stepQ x) (0, hi x))).1 = binarySearch pred hi x
    have hiter_eq : ∀ t : ℕ, OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate t (stepQ x) (0, hi x)) = (binarySearchStep pred x)^[t] (0, hi x) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [OracleComp.iterate_succ, OracleComp.interpret_bind, Function.iterate_succ_apply']
        change OracleComp.interpret (m := Id) (languageOracle A)
          (stepQ x (OracleComp.interpret (m := Id) (languageOracle A)
            (OracleComp.iterate t (stepQ x) (0, hi x)))) = _
        rw [ih]
        set st := (binarySearchStep pred x)^[t] (0, hi x)
        dsimp only [stepQ, binarySearchStep]
        by_cases hlt : st.1 < st.2
        · rw [ite_eq_left hlt, ite_eq_left hlt, OracleComp.interpret_map]
          have hp := hprog_eq (x, (st.1 + st.2) / 2)
          set b : Bool := OracleComp.interpret (m := Id) (languageOracle A)
            (prog (x, (st.1 + st.2) / 2))
          change (if b = true then (st.1, (st.1 + st.2) / 2)
            else ((st.1 + st.2) / 2 + 1, st.2)) = _
          rw [hp]
        · rw [ite_eq_right hlt, ite_eq_right hlt]
          rfl
    rw [hiter_eq]; rfl

/-! ### One-Level First-Event Search (`CountingFunction (a + 1)`) -/

/-- Testing a property at the first event below a binary endpoint costs only **one** counting
level (`a + 1`) via monotone binary search over `CountingFunction.exists_range`. -/
theorem firstEventTest_mem_CountingFunction_succ {α : Type} {enc : α ↪ List Bool} {a : ℕ}
    (D : Decoder enc) {event test : α × ℕ → Bool} {r : α → ℕ}
    (hevent : event ∈ CountingFunction a (encPair enc encNat) encBool)
    (htest : test ∈ CountingFunction a (encPair enc encNat) encBool)
    (hr : ComputableInPolyTime r enc encNat) :
    firstEventTest event test r ∈ CountingFunction (a + 1) enc encBool := by
  classical
  let hasEventLe (xm : α × ℕ) : Bool := decide (∃ i < xm.2 + 1, event (xm.1, i) = true)
  have hhas : hasEventLe ∈ CountingFunction (a + 1) (encPair enc encNat) encBool := by
    have hev' : (fun p : (α × ℕ) × ℕ ↦ event (p.1.1, p.2)) ∈
        CountingFunction a (encPair (encPair enc encNat) encNat) encBool :=
      CountingFunction.preprocess hevent
        ((ComputableInPolyTime.fst enc encNat).comp (ComputableInPolyTime.fst _ _) |>.prod
          (ComputableInPolyTime.snd _ _))
    have hbound : ComputableInPolyTime (fun xm : α × ℕ ↦ xm.2 + 1) (encPair enc encNat) encNat :=
      ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd enc encNat) (.const 1)
    exact CountingFunction.exists_range (Decoder.pair D Decoder.nat) hev' hbound
  have hfirst_idx : binarySearch hasEventLe r ∈ CountingFunction (a + 1) enc encNat :=
    binarySearch_mem_CountingFunction hhas hr
  have hlt : (fun x ↦ decide (binarySearch hasEventLe r x < r x)) ∈
      CountingFunction (a + 1) enc encBool :=
    CountingFunction.nat_lt hfirst_idx (CountingFunction.of_polyTime hr)
  have htest_at : (fun x ↦ test (x, binarySearch hasEventLe r x)) ∈
      CountingFunction (a + 1) enc encBool :=
    CountingFunction.comp_with (CountingFunction.mono (Nat.le_succ a) htest) hfirst_idx
  have hcomb : (fun x ↦ decide (binarySearch hasEventLe r x < r x) &&
      test (x, binarySearch hasEventLe r x)) ∈ CountingFunction (a + 1) enc encBool :=
    CountingFunction.map (CountingFunction.prod hlt htest_at)
      (ComputableInPolyTime.of_finite fun p : Bool × Bool ↦ p.1 && p.2)
  convert hcomb using 1
  funext x
  rw [Bool.eq_iff_iff, firstEventTest_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq]
  have hmono : ∀ m₁ m₂, m₁ ≤ m₂ → hasEventLe (x, m₁) = true → hasEventLe (x, m₂) = true := by
    intro m₁ m₂ hle h1
    simp only [hasEventLe, decide_eq_true_eq] at h1 ⊢
    obtain ⟨i, hi, hev⟩ := h1
    exact ⟨i, by omega, hev⟩
  obtain ⟨hk_le, hk_lo, hk_hi⟩ := binarySearch_spec (hi := r) hmono
  set k := binarySearch hasEventLe r x
  constructor
  · rintro ⟨i, hir, hevi, hti, hprev⟩
    have hki : k = i := by
      have hle1 : k ≤ i := by
        by_contra hgt
        have hf := hk_lo i (by omega)
        simp only [hasEventLe, decide_eq_false_iff_not, not_exists, not_and] at hf
        exact hf i (Nat.lt_succ_self i) hevi
      have hle2 : i ≤ k := by
        by_contra hgt
        have ht := hk_hi (by omega)
        simp only [hasEventLe, decide_eq_true_eq] at ht
        obtain ⟨j, hj, hevj⟩ := ht
        have hjf := hprev j (by omega)
        rw [hjf] at hevj; cases hevj
      omega
    exact ⟨hki ▸ hir, hki ▸ hti⟩
  · rintro ⟨hkr, htk⟩
    have hprev : ∀ j < k, event (x, j) = false := by
      intro j hjk
      have hf := hk_lo j hjk
      simp only [hasEventLe, decide_eq_false_iff_not, not_exists, not_and] at hf
      exact Bool.eq_false_iff.mpr (hf j (Nat.lt_succ_self j))
    have ht := hk_hi hkr
    simp only [hasEventLe, decide_eq_true_eq] at ht
    obtain ⟨i, hik1, hevi⟩ := ht
    have hik : i = k := by
      by_contra hne
      have hf := hprev i (by omega)
      rw [hf] at hevi; cases hevi
    exact ⟨k, hkr, hik ▸ hevi, htk, hprev⟩

/-- Three-way first-event selection costs only **one** counting level (`a + 1`). -/
theorem firstEventSign_mem_CountingFunction_succ {α : Type} {enc : α ↪ List Bool} {a : ℕ}
    (D : Decoder enc) {event positive negative : α × ℕ → Bool} {r : α → ℕ}
    (hevent : event ∈ CountingFunction a (encPair enc encNat) encBool)
    (hpositive : positive ∈ CountingFunction a (encPair enc encNat) encBool)
    (hnegative : negative ∈ CountingFunction a (encPair enc encNat) encBool)
    (hr : ComputableInPolyTime r enc encNat) :
    firstEventSign event positive negative r ∈ CountingFunction (a + 1) enc encIntBin :=
  CountingFunction.ite (firstEventTest_mem_CountingFunction_succ D hevent hpositive hr)
    (CountingFunction.of_polyTime (ComputableInPolyTime.const 1))
    (CountingFunction.ite (firstEventTest_mem_CountingFunction_succ D hevent hnegative hr)
      (CountingFunction.of_polyTime (ComputableInPolyTime.const (-1)))
      (CountingFunction.of_polyTime (ComputableInPolyTime.const 0)))

/-- Classifying the first dyadic flag costs only **one** counting level (`a + 1`) beyond its
numerator evaluator. -/
theorem dyadicFirstFlagSign_mem_succ {α : Type} {enc : α ↪ List Bool} {a : ℕ}
    (D : Decoder enc) {N : α × ℕ → ℕ} {d B r : α → ℕ}
    (hN : N ∈ CountingFunction a (encPair enc encNat) encNat)
    (hd : ComputableInPolyTime d enc encNat) (hB : ComputableInPolyTime B enc encUnary)
    (hr : ComputableInPolyTime r enc encNat) :
    (fun x ↦ dyadicFirstFlagSign (d x) (B x) (r x) (fun k ↦ N (x, k))) ∈
      CountingFunction (a + 1) enc encIntBin := by
  have hd' : ComputableInPolyTime (fun p : α × ℕ ↦ d p.1) (encPair enc encNat) encNat :=
    hd.comp (ComputableInPolyTime.fst _ _)
  have hs : ComputableInPolyTime (fun p : α × ℕ ↦ 2 ^ B p.1) (encPair enc encNat) encNat :=
    (ComputableInPolyTime.binary_two_pow.comp hB).comp (ComputableInPolyTime.fst _ _)
  have hu : ComputableInPolyTime (fun p : α × ℕ ↦ (d p.1 - 1) * 2 ^ B p.1)
      (encPair enc encNat) encNat := by fun_prop
  have hmul := CountingFunction.nat_mul (CountingFunction.of_polyTime hd') hN
  have hlo := CountingFunction.map (CountingFunction.prod (CountingFunction.of_polyTime hs) hmul)
    ComputableInPolyTime.binary_le
  have hhi := CountingFunction.map (CountingFunction.prod hmul (CountingFunction.of_polyTime hu))
    ComputableInPolyTime.binary_le
  have hevent := CountingFunction.map (output := encBool) (CountingFunction.prod hlo hhi)
    (ComputableInPolyTime.of_finite (fun p : Bool × Bool ↦ p.1 && p.2))
  have htwice := CountingFunction.nat_mul (CountingFunction.of_polyTime (.const 2)) hN
  have hleft := CountingFunction.nat_lt htwice (CountingFunction.of_polyTime hs)
  have hright := CountingFunction.nat_lt (CountingFunction.of_polyTime hs) htwice
  have h := firstEventSign_mem_CountingFunction_succ D hevent hleft hright hr
  convert h using 1
  funext x
  dsimp only [dyadicFirstFlagSign, firstEventSign]
  simp only [Bool.decide_and]
  have htest (test : α × ℕ → Bool) :
      firstEventTest
        (fun p : Unit × ℕ ↦ decide (2 ^ B x ≤ d x * N (x, p.2)) &&
          decide (d x * N (x, p.2) ≤ (d x - 1) * 2 ^ B x))
        (fun p ↦ test (x, p.2)) (fun _ ↦ r x) () =
      firstEventTest
        (fun p : α × ℕ ↦ decide (2 ^ B p.1 ≤ d p.1 * N p) &&
          decide (d p.1 * N p ≤ (d p.1 - 1) * 2 ^ B p.1))
        test r x := by
    rw [Bool.eq_iff_iff, firstEventTest_eq_true_iff, firstEventTest_eq_true_iff]
  rw [htest (fun w ↦ decide (2 * N w < 2 ^ B w.1)),
    htest (fun w ↦ decide (2 ^ B w.1 < 2 * N w))]

/-! ### Level-1 Primitive Roots and Prime-Window Cofactors (`CountingFunction 1`) -/

/-- Padded primitive-root certificate verifier using AKS (`primeTest`): checks that a bitstring `w`
encodes `(g, [q_1, ..., q_B])` in `B = p.size`-bit blocks such that `p` is prime, `0 < g < p`,
`g ≤ bound`, `∏ q_i = p - 1`, `g^(p-1) ≡ 1 (mod p)`, and every `q_i ≠ 1` is prime with
`g^((p-1)/q_i) ≢ 1 (mod p)`. -/
private def paddedGenCert (pbw : (ℕ × ℕ) × List Bool) : Bool :=
  let p := pbw.1.1
  let bound := pbw.1.2
  let w := pbw.2
  let B := p.size
  let g := Cslib.BitString.binaryValue (w.take B)
  let qs := (List.range B).map fun i ↦
    Cslib.BitString.binaryValue ((w.drop ((i + 1) * B)).take B)
  let prodCap := qs.foldl (fun acc q ↦ min p (acc * q)) 1
  primeTest p &&
    decide (0 < g) && decide (g < p) && decide (g ≤ bound) &&
    decide (prodCap = p - 1) &&
    decide (powMod p g (p - 1) = 1) &&
    (qs.all fun q ↦ decide (q = 1) || (primeTest q && decide (powMod p g ((p - 1) / q) ≠ 1)))

private lemma computableInPolyTime_paddedGenCert :
    ComputableInPolyTime paddedGenCert (encPair (encPair encNat encNat) encBits) encBool := by
  open ComputableInPolyTime in
  let encIn := encPair (encPair encNat encNat) encBits
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool ↦ x.1.1) encIn encNat :=
    (fst (encPair encNat encNat) encBits).fst'
  have hbd : ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool ↦ x.1.2) encIn encNat :=
    (fst (encPair encNat encNat) encBits).snd'
  have hw : ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool ↦ x.2) encIn encBits :=
    snd (encPair encNat encNat) encBits
  have hB : ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool ↦ x.1.1.size) encIn encUnary :=
    binary_size.comp hp
  have hg : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List Bool ↦ Cslib.BitString.binaryValue (x.2.take x.1.1.size))
      encIn encNat :=
    bitsBinaryValue.comp (bitsTakeWithInput hw hB)
  have hqs : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List Bool ↦ (List.range x.1.1.size).map fun i ↦
        Cslib.BitString.binaryValue ((x.2.drop ((i + 1) * x.1.1.size)).take x.1.1.size))
      encIn (encList encNat) := by
    refine mapWithInput (range.comp hB) ?_
    have hx := fst encIn encUnary
    have hi := snd encIn encUnary
    have hB' := hB.comp hx
    have hpos := unary_mul' (unary_add' hi (const 1)) hB'
    exact bitsBinaryValue.comp (bitsTakeWithInput (bitsDropWithInput (hw.comp hx) hpos) hB')
  have hprodStep : ComputableInPolyTime
      (fun st : (ℕ × ℕ) × ℕ ↦ min st.1.1 (st.1.2 * st.2))
      (encPair (encPair encNat encNat) encNat) encNat := by
    have hp' := (fst (encPair encNat encNat) encNat).fst'
    have hacc := (fst (encPair encNat encNat) encNat).snd'
    have hq := snd (encPair encNat encNat) encNat
    have hmul := binary_mul' hacc hq
    refine ((binary_le' hp' hmul).ite' hp' hmul).of_enc_eq fun st ↦ congrArg encNat ?_
    simp [min_def]
  have hprodCap : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List Bool ↦
        ((List.range x.1.1.size).map fun i ↦
          Cslib.BitString.binaryValue ((x.2.drop ((i + 1) * x.1.1.size)).take x.1.1.size)).foldl
          (fun acc q ↦ min x.1.1 (acc * q)) 1)
      encIn encNat := by
    refine foldlWith (encA := encNat) (encB := encNat)
      (step := fun p acc q ↦ min p (acc * q)) hp hqs (const 1) hprodStep
      (B := fun x ↦ (encNat x.1.1).length + 1)
      (hp.polyBounded_length.add (.const 1)) ?_
    intro x i _
    have hle : ∀ (l : List ℕ) (init : ℕ), init ≤ x.1.1 ∨ init = 1 →
        (encNat (l.foldl (fun acc q ↦ min x.1.1 (acc * q)) init)).length ≤
          (encNat x.1.1).length + 1 := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro init hinit
        rcases hinit with h | rfl
        · simp only [List.foldl_nil, encNat_apply, Nat.size_eq_bits_len]
          exact (Nat.size_le_size h).trans (Nat.le_succ _)
        · simp only [List.foldl_nil, encNat_apply, show (Nat.bits 1).length = 1 by decide]
          omega
      | append_singleton l q _ =>
        intro init _
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, encNat_apply,
          Nat.size_eq_bits_len]
        exact (Nat.size_le_size (Nat.min_le_left _ _)).trans (Nat.le_succ _)
    exact hle _ 1 (Or.inr rfl)
  have hpm1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool ↦ x.1.1 - 1) encIn encNat :=
    binary_sub' hp (const 1)
  have hall : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List Bool ↦
        ((List.range x.1.1.size).map fun i ↦
          Cslib.BitString.binaryValue ((x.2.drop ((i + 1) * x.1.1.size)).take x.1.1.size)).all
          fun q ↦ decide (q = 1) || (primeTest q && decide (powMod x.1.1
            (Cslib.BitString.binaryValue (x.2.take x.1.1.size)) ((x.1.1 - 1) / q) ≠ 1)))
      encIn encBool := by
    refine allWithInput hqs ?_
    have hx := fst encIn encNat
    have hq := snd encIn encNat
    have hq1 := decide_eq' hq (const 1)
    have hqpr := computableInPolyTime_primeTest.comp hq
    have hdiv := binary_div.comp ((hpm1.comp hx).prod hq)
    have hpm := computableInPolyTime_powMod (hp.comp hx) (hg.comp hx) hdiv
    exact bool_or' hq1 (bool_and' hqpr (decide_ne hpm (const 1)))
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (computableInPolyTime_primeTest.comp hp) (binary_lt' (const 0) hg))
    (binary_lt' hg hp)) (binary_le' hg hbd))
    (decide_eq' hprodCap hpm1))
    (decide_eq' (computableInPolyTime_powMod hp hg hpm1) (const 1))) hall

private lemma foldl_min_mul_eq {p : ℕ} (hp : 1 ≤ p) (qs : List ℕ) (hpos : ∀ q ∈ qs, 1 ≤ q) :
    qs.foldl (fun acc q ↦ min p (acc * q)) 1 = min p qs.prod := by
  have haux : ∀ (l : List ℕ) (init : ℕ), (∀ q ∈ l, 1 ≤ q) →
      l.foldl (fun acc q ↦ min p (acc * q)) (min p init) = min p (init * l.prod) := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons q qs ih =>
      intro init hall
      have hq1 : 1 ≤ q := hall q (by simp)
      have hstep : min p (min p init * q) = min p (init * q) := by
        by_cases hle : init ≤ p
        · rw [Nat.min_eq_right hle]
        · rw [Nat.min_eq_left (by omega : p ≤ init)]
          have hpq : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
          have hiq : p ≤ init * q := (by omega : p ≤ init).trans
            (Nat.le_mul_of_pos_right init (by omega))
          rw [Nat.min_eq_left hpq, Nat.min_eq_left hiq]
      rw [List.foldl_cons, hstep, ih (init * q) (fun x hx ↦ hall x (by simp [hx])),
        List.prod_cons, mul_assoc]
  have h1 := haux qs 1 hpos
  rwa [Nat.min_eq_right hp, one_mul] at h1

/-- Soundness of `paddedGenCert`: an accepted witness extracts a primitive root `g ≤ bound` of
`(ZMod p)ˣ`. -/
private lemma paddedGenCert_sound {p bound : ℕ} {w : List Bool}
    (h : paddedGenCert ((p, bound), w) = true) :
    let g := Cslib.BitString.binaryValue (w.take p.size)
    p.Prime ∧ 0 < g ∧ g < p ∧ g ≤ bound ∧
    ∀ hp : p.Prime,
      have : Fact p.Prime := ⟨hp⟩
      orderOf (Units.mk0 (g : ZMod p) (by
        intro h0
        have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h0
        have := Nat.le_of_dvd (by
          simp only [paddedGenCert, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.2)
          hdvd
        simp only [paddedGenCert, Bool.and_eq_true, decide_eq_true_eq] at h; omega)) = p - 1 := by
  simp only [paddedGenCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hpr_b, hg0⟩, hgp⟩, hgbd⟩, hprodCap⟩, hpow1⟩, hall⟩ := h
  have hp : p.Prime := by simpa [primeTest] using hpr_b
  set g := Cslib.BitString.binaryValue (w.take p.size)
  set qs := (List.range p.size).map fun i ↦
    Cslib.BitString.binaryValue ((w.drop ((i + 1) * p.size)).take p.size)
  have hq_pos : ∀ q ∈ qs, 1 ≤ q := fun q hq ↦ by
    rcases hall q hq with rfl | ⟨hqpr, _⟩
    · exact le_rfl
    · exact (by simpa [primeTest] using hqpr : q.Prime).pos
  have hprod_eq : qs.prod = p - 1 := by
    rw [foldl_min_mul_eq hp.pos qs hq_pos] at hprodCap
    have hlt : p - 1 < p := Nat.sub_lt hp.pos Nat.zero_lt_one
    omega
  refine ⟨hp, hg0, hgp, hgbd, fun _ ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hg_ne : (g : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd hg0 ((ZMod.natCast_eq_zero_iff g p).mp h0); omega
  set u : (ZMod p)ˣ := Units.mk0 (g : ZMod p) hg_ne
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_of_ne_zero hp.ne_zero, hpow1, Nat.cast_one]
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hle : orderOf u ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd
  by_contra hne
  have hlt : orderOf u < p - 1 := lt_of_le_of_ne hle hne
  have hquot_gt1 : 1 < (p - 1) / orderOf u := by
    have hmul : orderOf u * ((p - 1) / orderOf u) = p - 1 := Nat.mul_div_cancel' hdvd
    have hord_pos : 0 < orderOf u := orderOf_pos u
    nlinarith
  obtain ⟨q, hq_pr, hq_dvd_quot⟩ := Nat.exists_prime_and_dvd (by omega : (p - 1) / orderOf u ≠ 1)
  have hq_dvd_pm1 : q ∣ p - 1 := hq_dvd_quot.trans (Nat.div_dvd_of_dvd hdvd)
  have hdvd_list : ∀ l : List ℕ, q ∣ l.prod → ∃ q' ∈ l, q ∣ q' := by
    intro l
    induction l with
    | nil => intro h; exact absurd h hq_pr.not_dvd_one
    | cons a as ih =>
      intro h
      rw [List.prod_cons] at h
      rcases hq_pr.dvd_mul.mp h with ha | has
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨q', hq', hqq'⟩ := ih has
        exact ⟨q', by simp [hq'], hqq'⟩
  have hq_mem : q ∈ qs := by
    rw [← hprod_eq] at hq_dvd_pm1
    obtain ⟨q', hq'_mem, hqq'⟩ := hdvd_list qs hq_dvd_pm1
    rcases hall q' hq'_mem with rfl | ⟨hq'_pr_b, _⟩
    · exact absurd hqq' hq_pr.not_dvd_one
    · have hq'_pr : q'.Prime := by simpa [primeTest] using hq'_pr_b
      exact ((Nat.prime_dvd_prime_iff_eq hq_pr hq'_pr).mp hqq') ▸ hq'_mem
  have hq_pow_ne : powMod p g ((p - 1) / q) ≠ 1 := by
    rcases hall q hq_mem with hq1 | ⟨_, hne1⟩
    · exact absurd hq1 hq_pr.ne_one
    · exact hne1
  have hord_dvd : orderOf u ∣ (p - 1) / q := by
    obtain ⟨r, hr⟩ := hq_dvd_quot
    have h1 : p - 1 = orderOf u * (q * r) := by rw [← hr, Nat.mul_div_cancel' hdvd]
    have h2 : (p - 1) / q = orderOf u * r := by
      rw [h1, mul_left_comm, Nat.mul_div_cancel_left _ hq_pr.pos]
    exact ⟨r, h2⟩
  have hu_q : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
  have hz_q : ((powMod p g ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [powMod_of_ne_zero hp.ne_zero, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]
    simpa [u] using congrArg Units.val hu_q
  have hlt_pm : powMod p g ((p - 1) / q) < p := by
    rw [powMod_of_ne_zero hp.ne_zero]; exact Nat.mod_lt _ hp.pos
  have h1_lt : 1 < p := hp.one_lt
  have heq1 : powMod p g ((p - 1) / q) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ 1 p).mp hz_q
    change powMod p g ((p - 1) / q) % p = 1 % p at this
    rwa [Nat.mod_eq_of_lt hlt_pm, Nat.mod_eq_of_lt h1_lt] at this
  exact hq_pow_ne heq1

/-- Completeness of `paddedGenCert`: every prime `p` has a primitive root `g < p` and a witness
word `w` of exact length `(p.size + 1) * p.size` accepted by `paddedGenCert`. -/
private lemma exists_paddedGenCert {p : ℕ} (hp : p.Prime) :
    ∃ g < p, ∃ w : List Bool, w.length = (p.size + 1) * p.size ∧
      paddedGenCert ((p, g), w) = true := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set g := (u : ZMod p).val
  have hg_lt : g < p := ZMod.val_lt _
  have hg_pos : 0 < g := by
    by_contra h0
    have h0' : g = 0 := by omega
    have hu0 : (u : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val (u : ZMod p)]
      change (g : ZMod p) = 0
      rw [h0', Nat.cast_zero]
    exact u.ne_zero hu0
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hord : orderOf u = p - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hu]
  set B := p.size
  have hg_pow : g < 2 ^ B := hg_lt.trans (Nat.lt_size_self p)
  set fs := (p - 1).primeFactorsList
  have hfs_prod : fs.prod = p - 1 := Nat.prod_primeFactorsList (by have := hp.two_le; omega)
  have hfs_pr : ∀ q ∈ fs, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactorsList hq
  have hfs_len : fs.length ≤ B := by
    have h2 : 2 ^ fs.length ≤ fs.prod := by
      have haux : ∀ l : List ℕ, (∀ q ∈ l, 2 ≤ q) → 2 ^ l.length ≤ l.prod := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hall; simp only [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hall x (by simp)) (ih fun y hy ↦ hall y (by simp [hy]))
      exact haux fs fun q hq ↦ (hfs_pr q hq).two_le
    have hlt : 2 ^ fs.length < 2 ^ B := by
      rw [hfs_prod] at h2
      have hpm : p - 1 < p := Nat.sub_lt hp.pos Nat.zero_lt_one
      exact lt_of_le_of_lt h2 (hpm.trans (Nat.lt_size_self p))
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt).le
  set qs := fs ++ List.replicate (B - fs.length) 1
  have hqs_len : qs.length = B := by simp [qs]; omega
  have hqs_lt : ∀ q ∈ qs, q < 2 ^ B := by
    intro q hq
    simp only [qs, List.mem_append, List.mem_replicate] at hq
    rcases hq with hq | ⟨_, rfl⟩
    · have hqle : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
        (hfs_prod ▸ List.dvd_prod hq)
      have hlt : q < p := by have := hp.two_le; omega
      exact hlt.trans (Nat.lt_size_self p)
    · have hB_pos : 0 < B := Nat.size_pos.mpr hp.pos
      exact Nat.one_lt_two_pow (by omega)
  -- Assemble the flat `(B + 1) * B`-bit witness word.
  let blocks : List (List Bool) :=
    Cslib.BitString.binaryWord B g :: qs.map (Cslib.BitString.binaryWord B)
  have hbl_len : ∀ blk ∈ blocks, blk.length = B := by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hmem
    · exact Cslib.BitString.length_binaryWord hg_pow
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      exact Cslib.BitString.length_binaryWord (hqs_lt q hq)
  set w := blocks.flatten
  have hw_len : w.length = (B + 1) * B := by
    have hflat : ∀ (ls : List (List Bool)), (∀ l ∈ ls, l.length = B) →
        ls.flatten.length = ls.length * B := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hall; simp only [List.flatten_cons, List.length_append, List.length_cons,
          hall x (by simp), ih (fun y hy ↦ hall y (by simp [hy]))]; ring
    rw [hflat blocks hbl_len]
    simp only [blocks, List.length_cons, List.length_map, hqs_len]
  have hslice : ∀ (ls : List (List Bool)) (k : ℕ) (hk : k < ls.length),
      (∀ l ∈ ls, l.length = B) → (ls.flatten.drop (k * B)).take B = ls[k] := by
    intro ls
    induction ls with
    | nil => intro k hk _; cases hk
    | cons x xs ih =>
      intro k hk hall
      have hx : x.length = B := hall x (by simp)
      cases k with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons,
          List.take_append_of_le_length hx.ge, hx ▸ List.take_length, List.getElem_cons_zero]
      | succ k' =>
        rw [List.flatten_cons, Nat.succ_mul, List.drop_append,
          List.drop_eq_nil_of_le (by rw [hx]; omega), List.nil_append, hx, Nat.add_sub_cancel,
          List.getElem_cons_succ]
        exact ih k' (Nat.lt_of_succ_lt_succ hk) (fun y hy ↦ hall y (by simp [hy]))
  have hg_slice : Cslib.BitString.binaryValue (w.take B) = g := by
    have h0 := hslice blocks 0 (by simp [blocks]) hbl_len
    simp only [Nat.zero_mul, List.drop_zero, blocks, List.getElem_cons_zero] at h0
    rw [h0, Cslib.BitString.binaryValue_binaryWord]
  have hqs_slice : ((List.range B).map fun i ↦
      Cslib.BitString.binaryValue ((w.drop ((i + 1) * B)).take B)) = qs := by
    refine List.ext_getElem (by simp [hqs_len]) fun i hi1 hi2 ↦ ?_
    have hiB : i < B := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    have hsi := hslice blocks (i + 1) (by simp [blocks, hqs_len]; omega) hbl_len
    simp only [blocks, List.getElem_cons_succ, List.getElem_map] at hsi
    rw [hsi, Cslib.BitString.binaryValue_binaryWord]
  refine ⟨g, hg_lt, w, hw_len, ?_⟩
  dsimp only [paddedGenCert]
  change (let B' := B; _) = true
  rw [hg_slice, hqs_slice]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, ne_eq]
  have hqs_pos : ∀ q ∈ qs, 1 ≤ q := fun q hq ↦ by
    simp only [qs, List.mem_append, List.mem_replicate] at hq
    rcases hq with hq | ⟨_, rfl⟩
    · exact (hfs_pr q hq).pos
    · exact le_rfl
  have hqs_prod : qs.prod = p - 1 := by simp [qs, hfs_prod]
  have hpow_pm1 : powMod p g (p - 1) = 1 := by
    rw [powMod_of_ne_zero hp.ne_zero]
    have hz : ((g ^ (p - 1) % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]
      have hgu : (g : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
      rw [hgu, ← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
    have := (ZMod.natCast_eq_natCast_iff _ 1 p).mp hz
    change (g ^ (p - 1) % p) % p = 1 % p at this
    rwa [Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt] at this
  refine ⟨⟨⟨⟨⟨⟨by simp [primeTest, hp], hg_pos⟩, hg_lt⟩, le_rfl⟩, ?_⟩, hpow_pm1⟩, ?_⟩
  · rw [foldl_min_mul_eq hp.pos qs hqs_pos, hqs_prod]
    exact Nat.min_eq_right (Nat.sub_le p 1)
  · intro q hq
    simp only [qs, List.mem_append, List.mem_replicate] at hq
    rcases hq with hq | ⟨_, rfl⟩
    · right
      have hq_pr := hfs_pr q hq
      refine ⟨by simp [primeTest, hq_pr], fun heq1 ↦ ?_⟩
      have hq_dvd : q ∣ p - 1 := hfs_prod ▸ List.dvd_prod hq
      have hlt_ord : (p - 1) / q < orderOf u := by
        rw [hord]
        exact Nat.div_lt_self (Nat.sub_pos_of_lt hp.one_lt) hq_pr.one_lt
      have hpos_div : 0 < (p - 1) / q :=
        Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hq_dvd) hq_pr.pos
      have hu_eq1 : u ^ ((p - 1) / q) = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        have hgu : (g : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
        rw [← hgu, ← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_of_ne_zero hp.ne_zero, heq1,
          Nat.cast_one]
      have hdvd_ord := orderOf_dvd_of_pow_eq_one hu_eq1
      have := Nat.le_of_dvd hpos_div hdvd_ord
      omega
    · left; rfl

private noncomputable def hasGenLe (pb : ℕ × ℕ) : Bool :=
  @decide (∃ w : List Bool, w.length = (pb.1.size + 1) * pb.1.size ∧ paddedGenCert (pb, w) = true)
    (Classical.propDecidable _)

private lemma hasGenLe_mem_countingFunction_one :
    hasGenLe ∈ CountingFunction 1 (encPair encNat encNat) encBool := by
  have hr : ComputableInPolyTime (fun pb : ℕ × ℕ ↦ (pb.1.size + 1) * pb.1.size)
      (encPair encNat encNat) encUnary := by
    open ComputableInPolyTime in
    have hB := binary_size.comp (fst encNat encNat)
    exact unary_mul' (unary_add' hB (const 1)) hB
  exact CountingFunction.exists_bits (Decoder.pair Decoder.nat Decoder.nat)
    (CountingFunction.of_polyTime computableInPolyTime_paddedGenCert) hr

private noncomputable def smallestPrimeRoot (p : ℕ) : ℕ :=
  binarySearch hasGenLe _root_.id p

private lemma smallestPrimeRoot_mem_countingFunction_one :
    smallestPrimeRoot ∈ CountingFunction 1 encNat encNat :=
  binarySearch_mem_CountingFunction hasGenLe_mem_countingFunction_one ComputableInPolyTime.id'

private lemma smallestPrimeRoot_spec {p : ℕ} (hp : p.Prime) :
    let g := smallestPrimeRoot p
    0 < g ∧ g < p ∧
    (have : Fact p.Prime := ⟨hp⟩
     ∃ hne : (g : ZMod p) ≠ 0, orderOf (Units.mk0 (g : ZMod p) hne) = p - 1) := by
  have hmono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → hasGenLe (p, m₁) = true → hasGenLe (p, m₂) = true := by
    intro m₁ m₂ hle h1
    simp only [hasGenLe, decide_eq_true_eq] at h1 ⊢
    obtain ⟨w, hwl, hw⟩ := h1
    refine ⟨w, hwl, ?_⟩
    simp only [paddedGenCert, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
    exact ⟨⟨⟨⟨⟨⟨hw.1.1.1.1.1.1, hw.1.1.1.1.1.2⟩, hw.1.1.1.1.2⟩, hw.1.1.1.2.trans hle⟩,
      hw.1.1.2⟩, hw.1.2⟩, hw.2⟩
  obtain ⟨hk_le, hk_lo, hk_hi⟩ := binarySearch_spec (hi := _root_.id) hmono
  obtain ⟨g₀, hg₀_lt, w₀, hw₀_len, hw₀⟩ := exists_paddedGenCert hp
  have hk_lt : smallestPrimeRoot p < p := by
    by_contra hge
    have hg₀_lt_k : g₀ < smallestPrimeRoot p := lt_of_lt_of_le hg₀_lt (by omega)
    have hf := hk_lo g₀ hg₀_lt_k
    simp only [hasGenLe, decide_eq_false_iff_not, not_exists, not_and] at hf
    exact hf w₀ hw₀_len hw₀
  have htrue := hk_hi hk_lt
  simp only [hasGenLe, decide_eq_true_eq] at htrue
  obtain ⟨w, hwl, hw⟩ := htrue
  obtain ⟨_, hg0, hgp, hg_le_k, hord⟩ := paddedGenCert_sound hw
  set g' := Cslib.BitString.binaryValue (w.take p.size)
  have hg'_eq : g' = smallestPrimeRoot p := by
    by_contra hne
    have hlt' : g' < smallestPrimeRoot p := lt_of_le_of_ne hg_le_k hne
    have hf := hk_lo g' hlt'
    simp only [hasGenLe, decide_eq_false_iff_not, not_exists, not_and] at hf
    have hw' : paddedGenCert ((p, g'), w) = true := by
      simp only [paddedGenCert, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
      exact ⟨⟨⟨⟨⟨⟨hw.1.1.1.1.1.1, hw.1.1.1.1.1.2⟩, hw.1.1.1.1.2⟩, le_rfl⟩,
        hw.1.1.2⟩, hw.1.2⟩, hw.2⟩
    exact hf w hwl hw'
  rw [← hg'_eq]
  refine ⟨hg0, hgp, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun h0 ↦ ?_, hord hp⟩
  have hdvd : p ∣ g' := (ZMod.natCast_eq_zero_iff g' p).mp h0
  have := Nat.le_of_dvd hg0 hdvd
  omega

private def dlogTerm (Y L p g idx : ℕ) : ℕ :=
  if p ≤ 1 then 0 else
  let q := idx / (p - 1)
  let e := idx % (p - 1)
  if primeWindowTest Y L q && decide (q ≠ p) && decide (powMod p g e = q % p) then e else 0

private def sumDlog (Y L p g : ℕ) : ℕ :=
  ∑ idx ∈ Finset.range ((Y + 1) * (p - 1)), dlogTerm Y L p g idx

private lemma computableInPolyTime_dlogTerm :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ dlogTerm x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2)
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat) encNat := by
  open ComputableInPolyTime in
  let encS := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encIn := encPair encS encNat
  have hY := ((fst encS encNat).fst').fst'
  have hL := ((fst encS encNat).fst').snd'
  have hp := ((fst encS encNat).snd').fst'
  have hg := ((fst encS encNat).snd').snd'
  have hidx := snd encS encNat
  have hpm1 := binary_sub' hp (const 1)
  have hq := binary_div.comp (hidx.prod hpm1)
  have he := binary_mod.comp (hidx.prod hpm1)
  have hcond := bool_and'
    (bool_and' (computableInPolyTime_primeWindowTest hY hL hq) (decide_ne hq hp))
    (decide_eq' (computableInPolyTime_powMod hp hg he) (binary_mod.comp (hq.prod hp)))
  refine ((binary_le' hp (const 1)).ite' (const 0) (hcond.ite' he (const 0))).of_enc_eq fun x ↦
    congrArg encNat ?_
  dsimp only [dlogTerm, Function.comp_apply]
  by_cases h1 : x.1.2.1 ≤ 1 <;> simp [h1]

private lemma sumDlog_mem_countingFunction_one :
    (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ sumDlog x.1.1 x.1.2 x.2.1 x.2.2) ∈
      CountingFunction 1 (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat := by
  open ComputableInPolyTime in
  let encS := encPair (encPair encNat encNat) (encPair encNat encNat)
  let decS : Decoder encS := (Decoder.nat.pair Decoder.nat).pair (Decoder.nat.pair Decoder.nat)
  have hr : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ (x.1.1 + 1) * (x.2.1 - 1))
      encS encNat :=
    binary_mul' (binary_add' (fst _ _).fst' (const 1)) (binary_sub' (snd _ _).fst' (const 1))
  exact CountingFunction.sum_range decS
    (CountingFunction.of_polyTime computableInPolyTime_dlogTerm) hr

private lemma primeCofactor_eq_powMod_sumDlog (Y L p : ℕ) :
    primeCofactor Y L p =
      if primeTest p then powMod p (smallestPrimeRoot p) (sumDlog Y L p (smallestPrimeRoot p))
      else 0 := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [ite_eq_left (by simp [primeTest, hp])]
    obtain ⟨hg_pos, hg_lt, hg_ne, hord⟩ := smallestPrimeRoot_spec hp
    set g := smallestPrimeRoot p
    set u : (ZMod p)ˣ := Units.mk0 (g : ZMod p) hg_ne
    have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    -- Reindex `sumDlog` over `(q, e) ∈ range (Y + 1) ×ˢ range (p - 1)`.
    have hsum_eq : sumDlog Y L p g =
        ∑ q ∈ (Nat.primesLE Y \ Nat.primesLE L).erase p,
          ∑ e ∈ Finset.range (p - 1), if powMod p g e = q % p then e else 0 := by
      unfold sumDlog
      have hbij : ∑ idx ∈ Finset.range ((Y + 1) * (p - 1)), dlogTerm Y L p g idx =
          ∑ qe ∈ (Finset.range (Y + 1)) ×ˢ (Finset.range (p - 1)),
            dlogTerm Y L p g (qe.1 * (p - 1) + qe.2) := by
        symm
        refine Finset.sum_bij (fun qe _ ↦ qe.1 * (p - 1) + qe.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro qe hqe
          obtain ⟨hq, he⟩ := Finset.mem_product.mp hqe
          rw [Finset.mem_range] at hq he ⊢
          calc qe.1 * (p - 1) + qe.2 < qe.1 * (p - 1) + (p - 1) := by omega
            _ = (qe.1 + 1) * (p - 1) := by ring
            _ ≤ (Y + 1) * (p - 1) := Nat.mul_le_mul_right _ hq
        · intro a ha b hb h
          obtain ⟨_, ha2⟩ := Finset.mem_product.mp ha
          obtain ⟨_, hb2⟩ := Finset.mem_product.mp hb
          rw [Finset.mem_range] at ha2 hb2
          have hq : a.1 = b.1 := by
            have h1 := congrArg (· / (p - 1)) h
            rw [mul_comm a.1, mul_comm b.1, Nat.mul_add_div hpm1_pos, Nat.mul_add_div hpm1_pos,
              Nat.div_eq_of_lt ha2, Nat.div_eq_of_lt hb2, add_zero, add_zero] at h1
            exact h1
          have he : a.2 = b.2 := by
            have h2 := congrArg (· % (p - 1)) h
            rw [mul_comm a.1, mul_comm b.1, Nat.mul_add_mod, Nat.mul_add_mod,
              Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at h2
            exact h2
          exact Prod.ext hq he
        · intro idx hidx
          rw [Finset.mem_range] at hidx
          refine ⟨(idx / (p - 1), idx % (p - 1)), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
            Finset.mem_range.mpr (Nat.mod_lt idx hpm1_pos)⟩, ?_⟩
          · exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          · rw [mul_comm]; exact Nat.div_add_mod idx (p - 1)
      rw [hbij, Finset.sum_product]
      have hsub : (Nat.primesLE Y \ Nat.primesLE L).erase p ⊆ Finset.range (Y + 1) := fun q hq ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.mem_primesLE_sdiff_primesLE_iff.mp (Finset.mem_erase.mp hq).2).2.2)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun e he ↦ ?_
        have he_lt : e < p - 1 := Finset.mem_range.mp he
        have hq_mem : q ∈ Nat.primesLE Y \ Nat.primesLE L := (Finset.mem_erase.mp hq).2
        have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hp_notle : ¬ (p ≤ 1) := by have := hp.two_le; omega
        have hdiv : (q * (p - 1) + e) / (p - 1) = q := by
          rw [mul_comm, Nat.mul_add_div hpm1_pos, Nat.div_eq_of_lt he_lt, add_zero]
        have hmod : (q * (p - 1) + e) % (p - 1) = e := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he_lt]
        have hwin : primeWindowTest Y L q = true := (primeWindowTest_eq_true_iff Y L q).mpr hq_mem
        simp only [dlogTerm, hp_notle, ↓reduceIte, hdiv, hmod, hwin, Bool.true_and,
          decide_eq_true hq_ne, decide_eq_true_eq]
      · intro q _ hq_not
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have he_lt : e < p - 1 := Finset.mem_range.mp he
        have hp_notle : ¬ (p ≤ 1) := by have := hp.two_le; omega
        have hdiv : (q * (p - 1) + e) / (p - 1) = q := by
          rw [mul_comm, Nat.mul_add_div hpm1_pos, Nat.div_eq_of_lt he_lt, add_zero]
        have hmod : (q * (p - 1) + e) % (p - 1) = e := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he_lt]
        have hfalse : (primeWindowTest Y L q && decide (q ≠ p)) = false := by
          rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, primeWindowTest_eq_true_iff,
            decide_eq_true_eq]
          intro ⟨h1, h2⟩; exact hq_not (Finset.mem_erase.mpr ⟨h2, h1⟩)
        simp only [dlogTerm, hp_notle, ↓reduceIte, hdiv, hmod, hfalse, Bool.false_and,
          Bool.false_eq_true]
    -- Show each `q ∈ (primesLE Y \ primesLE L).erase p` has a unique discrete log `e_q < p - 1`.
    have hpow_zmod :
        ((powMod p g (sumDlog Y L p g) : ℕ) : ZMod p) = (primeCofactor Y L p : ZMod p) := by
      rw [powMod_of_ne_zero hp.ne_zero, ZMod.natCast_mod, Nat.cast_pow, hsum_eq,
        ← Finset.prod_pow_eq_pow_sum, primeCofactor_cast]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
      have hq_pr : q.Prime := (Nat.mem_primesLE_sdiff_primesLE_iff.mp (Finset.mem_erase.mp hq).2).1
      have hq_nz : (q : ZMod p) ≠ 0 := fun h0 ↦
        hq_ne ((Nat.prime_dvd_prime_iff_eq hp hq_pr).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
      set v : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hq_nz
      -- Since `orderOf u = p - 1 = card (ZMod p)ˣ`, `u` generates `(ZMod p)ˣ`.
      have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      have hinj : Function.Injective (fun e : Fin (p - 1) ↦ u ^ e.val) := by
        intro e₁ e₂ heq
        have h1 : e₁.val < orderOf u := by rw [hord]; exact e₁.isLt
        have h2 : e₂.val < orderOf u := by rw [hord]; exact e₂.isLt
        have hlt_eq : ∀ {a b : ℕ}, a ≤ b → b < orderOf u → u ^ a = u ^ b → a = b := by
          intro a b hab hb heq'
          have hpow1 : u ^ (b - a) = 1 := by
            have hmul : u ^ a * u ^ (b - a) = u ^ a * 1 := by
              rw [← pow_add, Nat.add_sub_cancel' hab, mul_one, heq']
            exact mul_left_cancel hmul
          have hdvd := orderOf_dvd_of_pow_eq_one hpow1
          by_contra hne
          have hpos : 0 < b - a := by omega
          have hle := Nat.le_of_dvd hpos hdvd
          omega
        rcases le_total e₁.val e₂.val with hle | hle
        · exact Fin.ext (hlt_eq hle h2 heq)
        · exact Fin.ext (hlt_eq hle h1 heq.symm).symm
      have hsurj : Function.Surjective (fun e : Fin (p - 1) ↦ u ^ e.val) :=
        Finite.injective_iff_surjective_of_equiv
          (Fintype.equivOfCardEq (by simp [hcard])) |>.mp (by
            simpa using hinj)
      obtain ⟨e₀, he₀⟩ := hsurj v
      dsimp only at he₀
      have hiff : ∀ e ∈ Finset.range (p - 1), powMod p g e = q % p ↔ e = e₀.val := by
        intro e he
        have he_lt : e < p - 1 := Finset.mem_range.mp he
        constructor
        · intro hpm
          have hz : ((g : ZMod p) ^ e) = (q : ZMod p) := by
            rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_of_ne_zero hp.ne_zero, hpm,
              ZMod.natCast_mod]
          have hu_eq : u ^ e = u ^ e₀.val := by
            rw [he₀]; apply Units.ext; simpa [u, v] using hz
          exact congrArg Fin.val (hinj (a₁ := ⟨e, he_lt⟩) (a₂ := e₀) hu_eq)
        · rintro rfl
          rw [powMod_of_ne_zero hp.ne_zero]
          have hz : (((g ^ e₀.val % p : ℕ) : ZMod p)) = ((q % p : ℕ) : ZMod p) := by
            rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow]
            simpa [u, v] using congrArg Units.val he₀
          have hmod := (ZMod.natCast_eq_natCast_iff _ _ p).mp hz
          change (g ^ e₀.val % p) % p = (q % p) % p at hmod
          simpa [Nat.mod_mod] using hmod
      have hinner :
          ∑ e ∈ Finset.range (p - 1), (if powMod p g e = q % p then e else 0) = e₀.val := by
        rw [Finset.sum_eq_single e₀.val]
        · rw [ite_eq_left ((hiff e₀.val (Finset.mem_range.mpr e₀.isLt)).mpr rfl)]
        · intro e he hne
          exact ite_eq_right (fun h ↦ hne ((hiff e he).mp h))
        · intro h; exact False.elim (h (Finset.mem_range.mpr e₀.isLt))
      rw [hinner]
      simpa [u, v] using congrArg Units.val he₀
    have hlt1 : powMod p g (sumDlog Y L p g) < p := by
      rw [powMod_of_ne_zero hp.ne_zero]; exact Nat.mod_lt _ hp.pos
    have hlt2 : primeCofactor Y L p < p := primeCofactor_lt hp.pos Y L
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ p).mp hpow_zmod
    change powMod p g (sumDlog Y L p g) % p = primeCofactor Y L p % p at hmod
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact hmod.symm
  · rw [ite_eq_right (by simp [primeTest, hp]), primeCofactor_eq_zero_of_not_prime hp]

/-- **Tight Level-1 prime-cofactor theorem**: `primeCofactor` belongs to `CountingFunction 1`
(sharpening the upstream `CountingFunction 5` bound). -/
theorem primeCofactor_mem_countingFunction_one {α : Type} {enc : α ↪ List Bool}
    {Y L p : α → ℕ}
    (hY : ComputableInPolyTime Y enc encNat)
    (hL : ComputableInPolyTime L enc encNat)
    (hp : ComputableInPolyTime p enc encNat) :
    (fun x ↦ primeCofactor (Y x) (L x) (p x)) ∈ CountingFunction 1 enc encNat := by
  have hg : (fun x ↦ smallestPrimeRoot (p x)) ∈ CountingFunction 1 enc encNat :=
    CountingFunction.preprocess smallestPrimeRoot_mem_countingFunction_one hp
  have hsum : (fun x ↦ sumDlog (Y x) (L x) (p x) (smallestPrimeRoot (p x))) ∈
      CountingFunction 1 enc encNat := by
    have hargs : (fun x ↦ ((Y x, L x), (p x, smallestPrimeRoot (p x)))) ∈
        CountingFunction 1 enc (encPair (encPair encNat encNat) (encPair encNat encNat)) :=
      CountingFunction.prod (CountingFunction.of_polyTime (hY.prod hL))
        (CountingFunction.prod (CountingFunction.of_polyTime hp) hg)
    exact CountingFunction.comp
      (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ sumDlog q.1.1 q.1.2 q.2.1 q.2.2)
      sumDlog_mem_countingFunction_one hargs
  have hpow : (fun x ↦ powMod (p x) (smallestPrimeRoot (p x))
      (sumDlog (Y x) (L x) (p x) (smallestPrimeRoot (p x)))) ∈ CountingFunction 1 enc encNat :=
    CountingFunction.powMod (CountingFunction.of_polyTime hp) hg hsum
  have hite := CountingFunction.ite
    (CountingFunction.of_polyTime (computableInPolyTime_primeTest.comp hp))
    hpow (CountingFunction.of_polyTime (.const 0))
  convert hite using 1
  funext x
  exact primeCofactor_eq_powMod_sumDlog (Y x) (L x) (p x)

private lemma primeWindowCoefficient_eq_formula (Y L p k r : ℕ) :
    primeWindowCoefficient Y L p k r =
      if primeTest p then
        ((powMod p 2 k * r) % p * powMod p (primeCofactor Y L p) (p - 2)) % p
      else 0 := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [ite_eq_left (by simp [primeTest, hp])]
    have hlt1 : primeWindowCoefficient Y L p k r < p := primeWindowCoefficient_lt hp.pos Y L k r
    have hlt2 : ((powMod p 2 k * r) % p * powMod p (primeCofactor Y L p) (p - 2)) % p < p :=
      Nat.mod_lt _ hp.pos
    have hz : (primeWindowCoefficient Y L p k r : ZMod p) =
        ((((powMod p 2 k * r) % p * powMod p (primeCofactor Y L p) (p - 2)) % p : ℕ) : ZMod p) := by
      rw [primeWindowCoefficient_cast, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
        Nat.cast_mul, powMod_of_ne_zero hp.ne_zero, ZMod.natCast_mod, Nat.cast_pow,
        powMod_of_ne_zero hp.ne_zero, ZMod.natCast_mod, Nat.cast_pow,
        ZMod.pow_card_sub_two_eq_inv (primeCofactor_ne_zero Y L), Nat.cast_ofNat]
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ p).mp hz
    change primeWindowCoefficient Y L p k r % p = _ % p at hmod
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  · rw [ite_eq_right (by simp [primeTest, hp]), primeWindowCoefficient_eq_zero_of_not_prime hp]

/-- Weighted prime-window CRT coefficients belong to `CountingFunction (max a 1)`. -/
theorem primeWindowCoefficient_mem_tight {α : Type} {enc : α ↪ List Bool} {a : ℕ}
    {Y L p k r : α → ℕ}
    (hY : ComputableInPolyTime Y enc encNat)
    (hL : ComputableInPolyTime L enc encNat)
    (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hr : r ∈ CountingFunction a enc encNat) :
    (fun x ↦ primeWindowCoefficient (Y x) (L x) (p x) (k x) (r x)) ∈
      CountingFunction (max a 1) enc encNat := by
  have hcof := CountingFunction.mono (Nat.le_max_right a 1)
    (primeCofactor_mem_countingFunction_one hY hL hp)
  have hinv := CountingFunction.powMod (CountingFunction.of_polyTime hp) hcof
    (CountingFunction.of_polyTime (.binary_sub' hp (.const 2)))
  have hpow := CountingFunction.powMod (CountingFunction.of_polyTime (a := max a 1) hp)
    (CountingFunction.of_polyTime (.const 2)) (CountingFunction.of_polyTime hk)
  have hmem := CountingFunction.ite
    (CountingFunction.of_polyTime (computableInPolyTime_primeTest.comp hp))
    (CountingFunction.nat_mod (CountingFunction.nat_mul
      (CountingFunction.nat_mod (CountingFunction.nat_mul hpow
        (CountingFunction.mono (Nat.le_max_left a 1) hr))
        (CountingFunction.of_polyTime hp)) hinv)
      (CountingFunction.of_polyTime hp))
    (CountingFunction.of_polyTime (.const 0))
  convert hmem using 1
  funext x
  exact primeWindowCoefficient_eq_formula (Y x) (L x) (p x) (k x) (r x)

/-- Dyadic residue-window numerators belong to `CountingFunction (max a 1 + 1)`. -/
theorem residueWindowNumerator_mem_tight {α : Type} {enc : α ↪ List Bool} {a : ℕ}
    (D : Decoder enc) {Y L B : α → ℕ} {residue : α × ℕ → ℕ}
    (hY : ComputableInPolyTime Y enc encNat)
    (hL : ComputableInPolyTime L enc encNat)
    (hB : ComputableInPolyTime B enc encUnary)
    (hresidue : residue ∈ CountingFunction a (encPair enc encNat) encNat) :
    (fun (w, k) ↦ residueWindowNumerator (Y w) (L w) (B w) (fun p ↦ residue (w, p)) k) ∈
      CountingFunction (max a 1 + 1) (encPair enc encNat) encNat := by
  have hY' := hY.comp (ComputableInPolyTime.fst enc encNat)
  have hL' := hL.comp (ComputableInPolyTime.fst enc encNat)
  have hB' := hB.comp (ComputableInPolyTime.fst enc encNat)
  have hY'' := hY'.comp (ComputableInPolyTime.fst (encPair enc encNat) encNat)
  have hL'' := hL'.comp (ComputableInPolyTime.fst (encPair enc encNat) encNat)
  have hr := CountingFunction.preprocess (input := encPair (encPair enc encNat) encNat) hresidue
    (g := fun x : (α × ℕ) × ℕ ↦ (x.1.1, x.2)) (by fun_prop)
  have hc := primeWindowCoefficient_mem_tight hY'' hL'' (ComputableInPolyTime.snd _ _)
    ((ComputableInPolyTime.snd enc encNat).comp
      (ComputableInPolyTime.fst (encPair enc encNat) encNat)) hr
  have hnum := CountingFunction.ite
    (CountingFunction.of_polyTime
      (computableInPolyTime_primeWindowTest hY'' hL'' (ComputableInPolyTime.snd _ _)))
    hc (CountingFunction.of_polyTime (.const 0))
  exact CountingFunction.dyadicRangeSum_mem (Decoder.pair D Decoder.nat) hnum
    (CountingFunction.of_polyTime (ComputableInPolyTime.snd _ _)) hB'
    (ComputableInPolyTime.binary_add' hY' (.const 1))

/-- **Tight modular sign recovery**: for any `IntegerResidueAccess` with `CountingFunction a`
residues, `fun w ↦ (X w).sign` belongs to `CountingFunction (max a 1 + 2)` (in particular
`CountingFunction 3` for polynomial-time residues `a = 0`). -/
theorem sign_mem_CountingFunction_tight {α : Type} {enc : α ↪ List Bool} {a : ℕ}
    {X : α → ℤ} (D : Decoder enc) (R : IntegerResidueAccess X)
    (hR : R.InCountingFunction a enc)
    {L : α → ℕ} (hL : ComputableInPolyTime L enc encNat)
    (hcover : ∀ w p, p ∈ Cslib.PrimeWindowSign.primes (R.magnitudeExponent w) (L w) →
      R.admissible w p) :
    (fun w ↦ (X w).sign) ∈ CountingFunction (max a 1 + 2) enc encIntBin := by
  have hY := Cslib.PrimeWindowSign.cutoff_polyTime hR.1 hL
  have hB := Cslib.PrimeWindowSign.precision_polyTime hR.1 hL
  have hK := Cslib.PrimeWindowSign.doublingLimit_polyTime hR.1 hL
  have hnum := residueWindowNumerator_mem_tight D hY hL hB hR.2
  have hsign := dyadicFirstFlagSign_mem_succ D hnum (.const 8) hB
    (ComputableInPolyTime.binary_add' hK (.const 1))
  convert hsign using 1
  funext w
  symm
  let m := R.magnitudeExponent w
  let Lw := L w
  let Y := Cslib.PrimeWindowSign.cutoff m Lw
  let B := Y.size + 10
  let K := Y * Y.size + 1
  let N := residueWindowNumerator Y Lw B (fun p ↦ R.residue (w, p))
  let c : ℕ → Cslib.PrimeWindowSign.primes m Lw → ℤ := fun k p ↦
    primeWindowCoefficient Y Lw p.val k (R.residue (w, p.val))
  have hc (k : ℕ) (p : Cslib.PrimeWindowSign.primes m Lw) :
      c k p * Cslib.crtCofactor (Cslib.PrimeWindowSign.modulus m Lw) p ≡
        (2 : ℤ) ^ k * X w [ZMOD Cslib.PrimeWindowSign.modulus m Lw p] :=
    primeWindowCoefficient_modEq_subtype Y Lw k _ p
      (R.residue_modEq (hcover w p.val p.property))
  have happrox (k : ℕ) : (N k : ℚ) / (2 : ℚ) ^ B =
      Cslib.crtCircleApprox (Cslib.PrimeWindowSign.modulus m Lw) B (c k) :=
    residueWindowNumerator_eq_crt Y Lw B k _
  have hbound : |X w| ≤ (2 : ℤ) ^ m := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using
      Int.ofNat_le.mpr (R.magnitude_le w)
  change dyadicFirstFlagSign 8 B (K + 1) N = (X w).sign
  by_cases hzero : X w = 0
  · rw [hzero, Int.sign_zero, dyadicFirstFlagSign_eq_zero_iff (by decide : 0 < 8) N]
    have hnone (k : ℕ) : ¬ Cslib.CircleFlag (1 / 8) ((N k : ℚ) / (2 : ℚ) ^ B) := by
      rw [happrox]
      apply Cslib.PrimeWindowSign.not_flag_zero_of_coefficients m Lw
      exact fun p ↦ by simpa only [hzero, mul_zero] using hc k p
    exact ⟨fun ⟨k, _, hf, _⟩ ↦ hnone k hf.1, fun ⟨k, _, hf, _⟩ ↦ hnone k hf.1⟩
  · obtain ⟨k, hk, hfirst, hpos, hneg⟩ :=
      Cslib.PrimeWindowSign.firstCircleFlag_sign_of_coefficients m Lw c (X w)
        hbound hzero fun k _ p ↦ hc k p
    have hf : Cslib.FirstCircleFlag (1 / 8) (fun j ↦ (N j : ℚ) / (2 : ℚ) ^ B) k := by
      simpa only [Cslib.FirstCircleFlag, happrox] using hfirst
    rcases lt_or_gt_of_ne hzero with hn | hp
    · rw [Int.sign_eq_neg_one_of_neg hn, dyadicFirstFlagSign_eq_neg_one_iff (by decide : 0 < 8) N]
      exact ⟨k, Nat.lt_succ_of_le hk, hf, happrox k ▸ hneg.mp hn⟩
    · rw [Int.sign_eq_one_of_pos hp, dyadicFirstFlagSign_eq_one_iff (by decide : 0 < 8) N]
      exact ⟨k, Nat.lt_succ_of_le hk, hf, happrox k ▸ hpos.mp hp⟩

/-! ### `PosSLP ∈ P^{PP^{PP^{PP}}}` -/

/-- **Allender–Bürgisser–Kjeldgaard-Pedersen–Miltersen counting-hierarchy upper bound for `PosSLP`**
(Allender et al. 2009, *SIAM J. Comput.* 38(5):1987–2006, Theorem 2.2): `PosSLP` belongs to
$\mathsf{P}^{\mathsf{PP}^{\mathsf{PP}^{\mathsf{PP}}}}$, proved unconditionally under standard Lean
axioms. -/
theorem posSLP_mem_P_countingLevel_three :
    ∃ A ∈ CountingLevel 3 encBits, PosSLP ∈ PWithOracle A encIntSLP := by
  open ComputableInPolyTime in
  let R : IntegerResidueAccess intSLPVal :=
    { magnitudeExponent := fun P ↦ 2 ^ P.size
      admissible := fun _ m ↦ 0 < m
      modulus_pos := fun _ _ hm ↦ hm
      residue := evalIntSLPMod
      magnitude_le := natAbs_intSLPVal_le
      residue_eq := fun P _ hm ↦ evalIntSLPMod_eq P hm }
  have hcode : ComputableInPolyTime (fun P : IntSLP ↦ P.code)
      encIntSLP (Circuit.encCode encConstFreeOp) := of_eq fun _ ↦ rfl
  have hsize : ComputableInPolyTime (fun P : IntSLP ↦ P.size) encIntSLP encUnary :=
    ((length_list (Circuit.encGate encConstFreeOp)).comp hcode.fst').of_enc_eq fun P ↦
      congrArg encUnary (Circuit.length_code_fst P).symm
  have hexp : ComputableInPolyTime R.magnitudeExponent encIntSLP encNat :=
    binary_two_pow.comp hsize
  have hacc : R.InCountingFunction 0 encIntSLP :=
    ⟨hexp, CountingFunction.of_polyTime computableInPolyTime_evalIntSLPMod⟩
  have hsign : (fun P : IntSLP ↦ (intSLPVal P).sign) ∈ CountingFunction 3 encIntSLP encIntBin := by
    simpa using sign_mem_CountingFunction_tight intSLPDecoder R hacc
      (L := fun _ ↦ 0) (const 0) (fun P p hp ↦ (Cslib.PrimeWindowSign.prime _ _ ⟨p, hp⟩).pos)
  have hpos_bool : ComputableInPolyTime (fun z : ℤ ↦ decide (0 < z)) encIntBin encBool :=
    (intBin_lt.comp ((const (0 : ℤ)).prod id')).of_enc_eq fun _ ↦ rfl
  obtain ⟨A, hA, hf⟩ := CountingFunction.map hsign hpos_bool
  refine ⟨A, hA, fun P ↦ decide (0 < (intSLPVal P).sign), hf, fun P ↦ ?_⟩
  rw [mem_PosSLP_iff, decide_eq_true_eq, Int.sign_pos_iff]

/-- Unconditional consequence of `posSLP_mem_P_countingLevel_three`: `PosSLP` belongs to the fourth
level `CountingLevel 4 encIntSLP` of the counting hierarchy. -/
theorem posSLP_mem_countingLevel_four : PosSLP ∈ CountingLevel 4 encIntSLP := by
  obtain ⟨A, hA, hP⟩ := posSLP_mem_P_countingLevel_three
  exact ⟨A, hA, Cslib.Complexity.PWithOracle_subset_PPWithOracle A encIntSLP hP⟩

end PaperLib.Computability
