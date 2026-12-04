module

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SubsetSum
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed and Magnitude-Bounded Subset-Sum Complexity

This module develops the polynomial-time decision complexity of signed integer subset sum and its
exponentially magnitude-bounded restriction under standard Lean axioms, building on the multi-tape
Turing machine complexity classes `Cslib.Complexity.P`, `Cslib.Complexity.NP`, and
`Cslib.Complexity.NPComplete`:

1. **Signed subset sum (`PaperLib.Complexity.SignedSubsetSum`)**: instances consist of a list of
   signed integers `numbers : List ℤ` and a target `target : ℤ`, encoded in binary via
   `Turing.MultiTapeTM.encIntBin`. We prove `NP`-membership and `NP`-completeness by reducing
   nonnegative `Cslib.Complexity.SubsetSum` to `SignedSubsetSum`.
2. **Magnitude-bounded signed subset sum (`PaperLib.Complexity.BoundedSignedSubsetSum`)**:
   restricting instances of length `n` to `|a_i| < 2 ^ n` and `|b| < n * 2 ^ n` yields quadratic
   binary encoding length `O(n ^ 2)` (`PaperLib.Complexity.length_encSignedSubsetSum_le`) while
   preserving `NP`-completeness (`PaperLib.Complexity.BoundedSignedSubsetSum_npComplete`) via
   zero-padded base-8 digit reduction from `Cslib.Complexity.ThreeSAT`. Consequently,
   `BoundedSignedSubsetSum` lies outside `P` if and only if `P ≠ NP`.

## Main definitions

* `PaperLib.Complexity.SignedSubsetSumInstance`
* `PaperLib.Complexity.encSignedSubsetSum`
* `PaperLib.Complexity.SignedSubsetSum`
* `PaperLib.Complexity.IsMagnitudeBounded`
* `PaperLib.Complexity.BoundedSignedSubsetSum`

## Main results

* `PaperLib.Complexity.length_encSignedSubsetSum_le`
* `PaperLib.Complexity.SignedSubsetSum_mem_NP`
* `PaperLib.Complexity.SignedSubsetSum_npComplete`
* `PaperLib.Complexity.BoundedSignedSubsetSum_mem_NP`
* `PaperLib.Complexity.BoundedSignedSubsetSum_npComplete`
* `PaperLib.Complexity.BoundedSignedSubsetSum_notMem_P_iff`

## References

* Richard M. Karp, "Reducibility among combinatorial problems," in *Complexity of Computer
  Computations*, Plenum Press (1972), 85–103, `doi:10.1007/978-1-4684-2001-2_9`.
* Michael Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning (2013),
  ISBN `978-1-133-18779-0`, Theorem 7.56.
* Christos H. Papadimitriou, *Computational Complexity*, Addison-Wesley (1994),
  ISBN `978-0-201-53082-7`.
-/

public section

namespace PaperLib

namespace Complexity

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open scoped List

/-- A signed subset-sum instance consisting of candidate integers `numbers : List ℤ` (allowing
repetitions) and a target sum `target : ℤ`. -/
@[ext]
structure SignedSubsetSumInstance where
  /-- Candidate signed integers. -/
  numbers : List ℤ
  /-- Target integer sum. -/
  target : ℤ
  deriving DecidableEq, Repr

/-- Binary encoding of `SignedSubsetSumInstance` as the framed list of sign-magnitude binary
integers `x.numbers` followed by the sign-magnitude binary encoding of `x.target`. -/
def encSignedSubsetSum : SignedSubsetSumInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encList encIntBin) encIntBin (x.numbers, x.target), fun x y h ↦ by
    have hp := (encPair (encList encIntBin) encIntBin).injective h
    cases x
    cases y
    simpa using hp⟩

/-- Evaluates `encSignedSubsetSum` as the framed pair encoding of `(x.numbers, x.target)`. -/
theorem encSignedSubsetSum_apply (x : SignedSubsetSumInstance) :
    encSignedSubsetSum x = encPair (encList encIntBin) encIntBin (x.numbers, x.target) := by
  rfl

/-- Decision language of signed subset-sum instances admitting a sublist summing to `x.target`. -/
def SignedSubsetSum : Set SignedSubsetSumInstance :=
  {x | ∃ s, s <+ x.numbers ∧ s.sum = x.target}

/-- Sublist characterization of membership in `SignedSubsetSum`. -/
theorem mem_SignedSubsetSum_iff {x : SignedSubsetSumInstance} :
    x ∈ SignedSubsetSum ↔ ∃ s, s <+ x.numbers ∧ s.sum = x.target :=
  Iff.rfl

private theorem mem_SignedSubsetSum_iff_multiset {x : SignedSubsetSumInstance} :
    x ∈ SignedSubsetSum ↔ ∃ s ≤ (x.numbers : Multiset ℤ), s.sum = x.target := by
  rw [mem_SignedSubsetSum_iff]
  simpa only [Multiset.sum_coe] using
    (exists_le_coe_iff_exists_sublist (fun s : Multiset ℤ ↦ s.sum = x.target)).symm

/-- Magnitude restriction `|a| < 2 ^ n` for every entry `a ∈ x.numbers` and `|x.target| < n * 2 ^ n`
where `n = x.numbers.length`. -/
def IsMagnitudeBounded (x : SignedSubsetSumInstance) : Prop :=
  (∀ a ∈ x.numbers, |a| < (2 : ℤ) ^ x.numbers.length) ∧
    |x.target| < (x.numbers.length : ℤ) * (2 : ℤ) ^ x.numbers.length

/-- Characterization of `IsMagnitudeBounded`. -/
theorem isMagnitudeBounded_iff {x : SignedSubsetSumInstance} :
    IsMagnitudeBounded x ↔
      (∀ a ∈ x.numbers, |a| < (2 : ℤ) ^ x.numbers.length) ∧
        |x.target| < (x.numbers.length : ℤ) * (2 : ℤ) ^ x.numbers.length :=
  Iff.rfl

/-- Restricted signed subset-sum decision language satisfying `IsMagnitudeBounded`. -/
def BoundedSignedSubsetSum : Set SignedSubsetSumInstance :=
  {x | IsMagnitudeBounded x ∧ x ∈ SignedSubsetSum}

/-- Membership characterization for `BoundedSignedSubsetSum`. -/
theorem mem_BoundedSignedSubsetSum_iff {x : SignedSubsetSumInstance} :
    x ∈ BoundedSignedSubsetSum ↔ IsMagnitudeBounded x ∧ x ∈ SignedSubsetSum :=
  Iff.rfl

/-! ### Quadratic binary encoding length under magnitude bounds -/

private theorem natSize_le_of_lt_two_pow {m k : ℕ} (h : m < 2 ^ k) : m.size ≤ k :=
  Nat.size_le.mpr h

private theorem length_encList_encIntBin_le {l : List ℤ} {B : ℕ}
    (hl : ∀ a ∈ l, a.natAbs < 2 ^ B) :
    (encList encIntBin l).length ≤ l.length * (2 * B + 3) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a.natAbs.size ≤ B := natSize_le_of_lt_two_pow (hl a List.mem_cons_self)
    have hrest := ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    simp only [encList_cons, List.length_append, length_frame, length_encIntBin, List.length_cons]
    nlinarith

/-- Every magnitude-bounded signed subset-sum instance of length `n = x.numbers.length` has binary
encoding length at most `4 * n ^ 2 + 8 * n + 2` (`O(n ^ 2)` bits). -/
theorem length_encSignedSubsetSum_le {x : SignedSubsetSumInstance} (hx : IsMagnitudeBounded x) :
    (encSignedSubsetSum x).length ≤
      4 * x.numbers.length ^ 2 + 8 * x.numbers.length + 2 := by
  rcases hn : x.numbers.length with _ | m
  · have hfalse : |x.target| < 0 := by
      have h2 := hx.2
      rw [hn] at h2
      simpa using h2
    exact (not_lt_of_ge (abs_nonneg x.target) hfalse).elim
  · have hlist : (encList encIntBin x.numbers).length ≤ (m + 1) * (2 * (m + 1) + 3) := by
      rw [← hn]
      refine length_encList_encIntBin_le fun a ha ↦ ?_
      have habs : |a| < (2 : ℤ) ^ x.numbers.length := hx.1 a ha
      zify
      simpa using habs
    have htarget : (encIntBin x.target).length ≤ 2 * (m + 1) + 1 := by
      have hm_pow : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
      have htZ : |x.target| < (2 : ℤ) ^ (2 * (m + 1)) := by
        have h2 := hx.2
        rw [hn] at h2
        calc
          |x.target| < ((m + 1 : ℕ) : ℤ) * (2 : ℤ) ^ (m + 1) := h2
          _ ≤ (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m + 1) := by
            gcongr
            exact_mod_cast hm_pow
          _ = (2 : ℤ) ^ (2 * (m + 1)) := by rw [← pow_add, ← two_mul]
      have htN : x.target.natAbs < 2 ^ (2 * (m + 1)) := by
        zify
        simpa using htZ
      rw [length_encIntBin]
      exact Nat.add_le_add_right (natSize_le_of_lt_two_pow htN) 1
    rw [encSignedSubsetSum_apply, length_encPair]
    nlinarith

/-! ### Polynomial-time projections, constructors, and `NP`-completeness -/

private theorem computableInPolyTime_toPair :
    ComputableInPolyTime (fun x : SignedSubsetSumInstance ↦ (x.numbers, x.target))
      encSignedSubsetSum (encPair (encList encIntBin) encIntBin) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_ofPair :
    ComputableInPolyTime (fun p : List ℤ × ℤ ↦ (⟨p.1, p.2⟩ : SignedSubsetSumInstance))
      (encPair (encList encIntBin) encIntBin) encSignedSubsetSum :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_numbers :
    ComputableInPolyTime SignedSubsetSumInstance.numbers encSignedSubsetSum (encList encIntBin) :=
  (ComputableInPolyTime.fst (encList encIntBin) encIntBin).comp computableInPolyTime_toPair

private theorem computableInPolyTime_target :
    ComputableInPolyTime SignedSubsetSumInstance.target encSignedSubsetSum encIntBin :=
  (ComputableInPolyTime.snd (encList encIntBin) encIntBin).comp computableInPolyTime_toPair

private theorem computableInPolyTime_mk {α : Type} {enc : α ↪ List Bool}
    {ns : α → List ℤ} {t : α → ℤ}
    (hns : ComputableInPolyTime ns enc (encList encIntBin))
    (ht : ComputableInPolyTime t enc encIntBin) :
    ComputableInPolyTime (fun a ↦ (⟨ns a, t a⟩ : SignedSubsetSumInstance))
      enc encSignedSubsetSum :=
  computableInPolyTime_ofPair.comp (hns.prod ht)

/-- `SignedSubsetSum` belongs to `Cslib.Complexity.NP`. -/
theorem SignedSubsetSum_mem_NP : SignedSubsetSum ∈ NP encSignedSubsetSum := by
  have hcheck :
      ComputableInPolyTime
        (fun p : SignedSubsetSumInstance × List ℤ ↦ decide (p.2.sum - p.1.target = 0))
        (encWithEntries encSignedSubsetSum encIntBin) encBool := by
    have hsum :
        ComputableInPolyTime (fun p : SignedSubsetSumInstance × List ℤ ↦ p.2.sum)
          (encPair encSignedSubsetSum (encList encIntBin)) encIntBin :=
      intBin_sum.comp (ComputableInPolyTime.snd encSignedSubsetSum (encList encIntBin))
    have htgt :
        ComputableInPolyTime (fun p : SignedSubsetSumInstance × List ℤ ↦ p.1.target)
          (encPair encSignedSubsetSum (encList encIntBin)) encIntBin :=
      computableInPolyTime_target.comp
        (ComputableInPolyTime.fst encSignedSubsetSum (encList encIntBin))
    exact intBin_isZero.comp (intBin_sub' hsum htgt)
  have hmem := mem_NP_of_subMultisetWitness
    (enc := encSignedSubsetSum) (encγ := encIntBin)
    computableInPolyTime_numbers hcheck
    (P := fun x s ↦ s.sum = x.target)
    (fun x l _ ↦ by
      simp only [decide_eq_true_eq, Multiset.sum_coe, sub_eq_zero])
  convert hmem using 1
  ext x
  exact mem_SignedSubsetSum_iff_multiset

private theorem list_sum_natCast (u : List ℕ) :
    (u.map (Nat.cast : ℕ → ℤ)).sum = (u.sum : ℤ) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.cast_add]

private def ofUnsigned (x : SubsetSumInstance) : SignedSubsetSumInstance :=
  ⟨x.numbers.map Nat.cast, (x.target : ℤ)⟩

private theorem ofUnsigned_mem_iff (x : SubsetSumInstance) :
    ofUnsigned x ∈ SignedSubsetSum ↔ x ∈ SubsetSum := by
  rw [mem_SignedSubsetSum_iff, mem_SubsetSum_iff_sublist]
  constructor
  · rintro ⟨s, hs, hsum⟩
    dsimp only [ofUnsigned] at hs hsum
    obtain ⟨u, hu, rfl⟩ := List.sublist_map_iff.mp hs
    rw [list_sum_natCast] at hsum
    exact ⟨u, hu, Int.ofNat.inj hsum⟩
  · rintro ⟨u, hu, hsum⟩
    refine ⟨u.map Nat.cast, hu.map Nat.cast, ?_⟩
    dsimp only [ofUnsigned]
    rw [list_sum_natCast, hsum]

private theorem computableInPolyTime_ofUnsigned :
    ComputableInPolyTime ofUnsigned encSubsetSum encSignedSubsetSum := by
  refine computableInPolyTime_mk ?_ ?_
  · have hmap := mapWith (encP := encBool) (encA := encNat) (encB := encIntBin)
      (f := fun p : Bool × ℕ ↦ (p.2 : ℤ))
      (intBin_natCast.comp (ComputableInPolyTime.snd encBool encNat))
      (ComputableInPolyTime.const true)
      (encSubsetSum_numbers_polyTime ComputableInPolyTime.id')
    exact hmap
  · exact intBin_natCast.comp (encSubsetSum_target_polyTime ComputableInPolyTime.id')

/-- `SignedSubsetSum` is `NP`-complete under binary encoding. -/
theorem SignedSubsetSum_npComplete : NPComplete encSignedSubsetSum SignedSubsetSum :=
  ⟨SignedSubsetSum_mem_NP,
    SubsetSum_npHard.trans ⟨ofUnsigned, computableInPolyTime_ofUnsigned,
      fun x ↦ (ofUnsigned_mem_iff x).symm⟩⟩

/-! ### `NP`-completeness of magnitude-bounded signed subset sum -/

private def isMagnitudeBoundedBool (x : SignedSubsetSumInstance) : Bool :=
  let bound : ℤ := (2 : ℤ) ^ x.numbers.length
  let tbound : ℤ := (x.numbers.length : ℤ) * bound
  (x.numbers.all fun a ↦ decide (-bound < a) && decide (a < bound)) &&
    (decide (-tbound < x.target) && decide (x.target < tbound))

private theorem isMagnitudeBoundedBool_eq_true_iff (x : SignedSubsetSumInstance) :
    isMagnitudeBoundedBool x = true ↔ IsMagnitudeBounded x := by
  simp only [isMagnitudeBoundedBool, IsMagnitudeBounded, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, abs_lt]

private theorem computableInPolyTime_isMagnitudeBoundedBool :
    ComputableInPolyTime isMagnitudeBoundedBool encSignedSubsetSum encBool := by
  have hlen : ComputableInPolyTime (fun x : SignedSubsetSumInstance ↦ x.numbers.length)
      encSignedSubsetSum encUnary :=
    (ComputableInPolyTime.length_list encIntBin).comp computableInPolyTime_numbers
  have hbound : ComputableInPolyTime
      (fun x : SignedSubsetSumInstance ↦ (2 : ℤ) ^ x.numbers.length)
      encSignedSubsetSum encIntBin :=
    intBin_pow' (ComputableInPolyTime.const (2 : ℤ)) hlen
  have hnegBound : ComputableInPolyTime
      (fun x : SignedSubsetSumInstance ↦ -((2 : ℤ) ^ x.numbers.length))
      encSignedSubsetSum encIntBin :=
    intBin_neg.comp hbound
  have htbound : ComputableInPolyTime
      (fun x : SignedSubsetSumInstance ↦
        (x.numbers.length : ℤ) * (2 : ℤ) ^ x.numbers.length)
      encSignedSubsetSum encIntBin :=
    intBin_mul' (intBin_natCast_unary.comp hlen) hbound
  have hnegTbound : ComputableInPolyTime
      (fun x : SignedSubsetSumInstance ↦
        -((x.numbers.length : ℤ) * (2 : ℤ) ^ x.numbers.length))
      encSignedSubsetSum encIntBin :=
    intBin_neg.comp htbound
  have hall : ComputableInPolyTime
      (fun x : SignedSubsetSumInstance ↦
        x.numbers.all fun a ↦
          decide (-((2 : ℤ) ^ x.numbers.length) < a) &&
            decide (a < (2 : ℤ) ^ x.numbers.length))
      encSignedSubsetSum encBool := by
    refine allWithInput computableInPolyTime_numbers ?_
    have hp1 := ComputableInPolyTime.fst encSignedSubsetSum encIntBin
    have hp2 := ComputableInPolyTime.snd encSignedSubsetSum encIntBin
    exact bool_and.comp
      ((intBin_lt' (hnegBound.comp hp1) hp2).prod (intBin_lt' hp2 (hbound.comp hp1)))
  have htgtCheck : ComputableInPolyTime
      (fun x : SignedSubsetSumInstance ↦
        decide (-((x.numbers.length : ℤ) * (2 : ℤ) ^ x.numbers.length) < x.target) &&
          decide (x.target < (x.numbers.length : ℤ) * (2 : ℤ) ^ x.numbers.length))
      encSignedSubsetSum encBool :=
    bool_and.comp
      ((intBin_lt' hnegTbound computableInPolyTime_target).prod
        (intBin_lt' computableInPolyTime_target htbound))
  exact bool_and.comp (hall.prod htgtCheck)

/-- `BoundedSignedSubsetSum` belongs to `Cslib.Complexity.NP`. -/
theorem BoundedSignedSubsetSum_mem_NP : BoundedSignedSubsetSum ∈ NP encSignedSubsetSum := by
  obtain ⟨p, V, hV, hVer⟩ := mem_NP.mp SignedSubsetSum_mem_NP
  refine mem_NP.mpr ⟨p, fun y ↦ isMagnitudeBoundedBool y.1 && V y, ?_, ?_⟩
  · exact bool_and.comp
      ((computableInPolyTime_isMagnitudeBoundedBool.comp
        (ComputableInPolyTime.fst encSignedSubsetSum encBits)).prod hV)
  · intro x
    rw [mem_BoundedSignedSubsetSum_iff, ← isMagnitudeBoundedBool_eq_true_iff]
    exact hVer.guard (c := isMagnitudeBoundedBool) x

private def paddedThreeSATToBounded (φ : CNF ℕ) : SignedSubsetSumInstance :=
  if φ.all fun c ↦ decide (c.length ≤ 3) then
    ⟨(ThreeSAT.digitNumbers φ).map Nat.cast ++
      List.replicate (φ.distinctVars.length + φ.length + 2) 0,
      (ThreeSAT.digitTarget φ : ℤ)⟩
  else
    ⟨[0, 0], 1⟩

private theorem sublist_replicate_zero_sum_eq_zero {k : ℕ} {s : List ℤ}
    (hs : s <+ List.replicate k (0 : ℤ)) : s.sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  have hmem := hs.subset hx
  simpa using List.eq_of_mem_replicate hmem

private theorem sublist_append_replicate_zero_iff {xs : List ℤ} {k : ℕ} {t : ℤ} :
    (∃ s, s <+ xs ++ List.replicate k (0 : ℤ) ∧ s.sum = t) ↔
      ∃ s, s <+ xs ∧ s.sum = t := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hs
    refine ⟨s₁, hs₁, ?_⟩
    rw [List.sum_append, sublist_replicate_zero_sum_eq_zero hs₂, add_zero]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs.trans (List.sublist_append_left xs _), rfl⟩

private theorem length_digitNumbers (φ : CNF ℕ) :
    (ThreeSAT.digitNumbers φ).length = 2 * φ.distinctVars.length + 2 * φ.length := by
  simp only [ThreeSAT.digitNumbers, List.length_append, List.length_flatMap, List.length_range,
    List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

private theorem paddedThreeSATToBounded_isMagnitudeBounded (φ : CNF ℕ) :
    IsMagnitudeBounded (paddedThreeSATToBounded φ) := by
  unfold paddedThreeSATToBounded
  split_ifs with h3
  · set m := φ.distinctVars.length + φ.length
    have hlen :
        ((ThreeSAT.digitNumbers φ).map (Nat.cast : ℕ → ℤ) ++
          List.replicate (m + 2) (0 : ℤ)).length = 3 * m + 2 := by
      rw [List.length_append, List.length_map, List.length_replicate, length_digitNumbers]
      omega
    have h8 : ((8 ^ m : ℕ) : ℤ) < (2 : ℤ) ^ (3 * m + 2) := by
      have hpow : (8 : ℤ) ^ m = (2 : ℤ) ^ (3 * m) := by
        rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num, ← pow_mul]
      push_cast
      rw [hpow]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · rw [hlen]
      rw [List.mem_append] at ha
      rcases ha with ha1 | ha2
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha1
        have hu_lt : u < 8 ^ m := ThreeSAT.lt_of_mem_digitNumbers hu
        rw [abs_of_nonneg (Nat.cast_nonneg u)]
        exact lt_trans (by exact_mod_cast hu_lt) h8
      · have ha0 : a = 0 := List.eq_of_mem_replicate ha2
        subst ha0
        simp only [abs_zero]
        positivity
    · rw [hlen, abs_of_nonneg (Nat.cast_nonneg _)]
      have ht_lt : ThreeSAT.digitTarget φ < 8 ^ m := ThreeSAT.digitTarget_lt
      have h1 : (1 : ℤ) ≤ ((3 * m + 2 : ℕ) : ℤ) := by omega
      calc
        (ThreeSAT.digitTarget φ : ℤ) < ((8 ^ m : ℕ) : ℤ) := by exact_mod_cast ht_lt
        _ < (2 : ℤ) ^ (3 * m + 2) := h8
        _ = 1 * (2 : ℤ) ^ (3 * m + 2) := (one_mul _).symm
        _ ≤ ((3 * m + 2 : ℕ) : ℤ) * (2 : ℤ) ^ (3 * m + 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine ⟨fun a ha ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> norm_num
    · norm_num

private theorem paddedThreeSATToBounded_mem_iff (φ : CNF ℕ) :
    paddedThreeSATToBounded φ ∈ BoundedSignedSubsetSum ↔ φ ∈ ThreeSAT := by
  rw [mem_BoundedSignedSubsetSum_iff]
  refine ⟨fun ⟨_, hmem⟩ ↦ ?_, fun hφ ↦ ⟨paddedThreeSATToBounded_isMagnitudeBounded φ, ?_⟩⟩
  · unfold paddedThreeSATToBounded at hmem
    split_ifs at hmem with h3
    · rw [mem_SignedSubsetSum_iff, sublist_append_replicate_zero_iff] at hmem
      have hu : (⟨ThreeSAT.digitNumbers φ, ThreeSAT.digitTarget φ⟩ : SubsetSumInstance) ∈
          SubsetSum := by
        rw [mem_SubsetSum_iff_sublist]
        obtain ⟨s, hs, hsum⟩ := hmem
        dsimp only at hs hsum ⊢
        obtain ⟨u, hu, rfl⟩ := List.sublist_map_iff.mp hs
        rw [list_sum_natCast] at hsum
        exact ⟨u, hu, Int.ofNat.inj hsum⟩
      have hts := ThreeSAT.toSubsetSum_mem_iff φ
      simpa [ThreeSAT.toSubsetSum, h3] using hts.mp (by simpa [ThreeSAT.toSubsetSum, h3] using hu)
    · rw [mem_SignedSubsetSum_iff] at hmem
      rcases hmem with ⟨s, hs, hsum⟩
      dsimp only at hs hsum
      have h0 : s.sum = 0 := sublist_replicate_zero_sum_eq_zero (k := 2) hs
      omega
  · have h3 : (φ.all fun c ↦ decide (c.length ≤ 3)) = true := by
      simpa [List.all_eq_true] using hφ.1
    have hu : ThreeSAT.toSubsetSum φ ∈ SubsetSum := (ThreeSAT.toSubsetSum_mem_iff φ).mpr hφ
    simp only [ThreeSAT.toSubsetSum, h3, ↓reduceIte] at hu
    rw [mem_SubsetSum_iff_sublist] at hu
    obtain ⟨u, hu_sub, hu_sum⟩ := hu
    unfold paddedThreeSATToBounded
    simp only [h3, ↓reduceIte, mem_SignedSubsetSum_iff, sublist_append_replicate_zero_iff]
    refine ⟨u.map Nat.cast, hu_sub.map Nat.cast, ?_⟩
    rw [list_sum_natCast, hu_sum]

private theorem computableInPolyTime_paddedThreeSATToBounded :
    ComputableInPolyTime paddedThreeSATToBounded encCNF encSignedSubsetSum := by
  unfold paddedThreeSATToBounded
  have hcond : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.all fun c ↦ decide (c.length ≤ 3))
      encCNF encBool :=
    computableInPolyTime_all_length_le 3
  have hpadLen : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.length + φ.length + 2) encCNF encUnary := by
    have hv : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
      (ComputableInPolyTime.length_list encNat).comp SAT.computableInPolyTime_distinctVars
    have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by
      unfold encCNF
      fun_prop
    fun_prop
  have hnums : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        (ThreeSAT.digitNumbers φ).map (Nat.cast : ℕ → ℤ) ++
          List.replicate (φ.distinctVars.length + φ.length + 2) (0 : ℤ))
      encCNF (encList encIntBin) := by
    apply listAppend'
    · exact mapWith (encP := encBool) (encA := encNat) (encB := encIntBin)
        (f := fun p : Bool × ℕ ↦ (p.2 : ℤ))
        (intBin_natCast.comp (ComputableInPolyTime.snd encBool encNat))
        (ComputableInPolyTime.const true)
        ThreeSAT.computableInPolyTime_digitNumbers
    · exact ComputableInPolyTime.replicate hpadLen (ComputableInPolyTime.const (0 : ℤ))
  have htgt : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (ThreeSAT.digitTarget φ : ℤ)) encCNF encIntBin :=
    intBin_natCast.comp ThreeSAT.computableInPolyTime_digitTarget
  exact ComputableInPolyTime.ite' hcond
    (computableInPolyTime_mk hnums htgt)
    (ComputableInPolyTime.const (⟨[0, 0], 1⟩ : SignedSubsetSumInstance))

/-- **Magnitude-bounded signed subset sum is `NP`-complete**: restricting candidate magnitudes to
`|a_i| < 2 ^ n` and target magnitude to `|b| < n * 2 ^ n` preserves `NP`-completeness. -/
theorem BoundedSignedSubsetSum_npComplete :
    NPComplete encSignedSubsetSum BoundedSignedSubsetSum :=
  ⟨BoundedSignedSubsetSum_mem_NP,
    ThreeSAT_npHard.trans ⟨paddedThreeSATToBounded,
      computableInPolyTime_paddedThreeSATToBounded,
      fun φ ↦ (paddedThreeSATToBounded_mem_iff φ).symm⟩⟩

/-- Because `BoundedSignedSubsetSum` is `NP`-complete, it lies outside `P` if and only if
`P ≠ NP` on `encSignedSubsetSum`. -/
theorem BoundedSignedSubsetSum_notMem_P_iff :
    BoundedSignedSubsetSum ∉ P encSignedSubsetSum ↔
      P encSignedSubsetSum ≠ NP encSignedSubsetSum := by
  constructor
  · intro hnot hEq
    exact hnot (hEq ▸ BoundedSignedSubsetSum_mem_NP)
  · intro hNe hMem
    exact hNe (BoundedSignedSubsetSum_npComplete.P_eq_NP_of_mem_P hMem encSignedSubsetSum)

-- Private sanity check verifying non-vacuity of `BoundedSignedSubsetSum`.
example : (⟨[1, 2], 3⟩ : SignedSubsetSumInstance) ∈ BoundedSignedSubsetSum := by
  refine ⟨⟨?_, ?_⟩, ⟨[1, 2], List.Sublist.refl _, by norm_num⟩⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> norm_num
  · norm_num

end Complexity

end PaperLib
