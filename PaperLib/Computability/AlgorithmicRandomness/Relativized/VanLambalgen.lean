module

public import PaperLib.Computability.AlgorithmicRandomness.Relativized.Basic
public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Computability.Join

import PaperLib.Computability.TuringDegree.SingleOracle.Use.Compactness
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Parity Joins, Generalized Joins, and van Lambalgen's Theorem

This module develops parity and generalized computable-set joins on binary Cantor space
`ℕ → Bool`, proves fair-coin product measure preservation for the parity join, and proves
van Lambalgen's theorem characterizing Martin-Löf randomness of a join `joinSeq A B`:

1. **Parity join and generalized computable-set join**:
   `joinSeq A B` interleaves `A` on even coordinates and `B` on odd coordinates,
   with coordinate projections `PaperLib.Computability.evenHalf` and
   `PaperLib.Computability.oddHalf`, set-join
   correspondence `PaperLib.Computability.seqToSet_joinSeq`, and Turing equivalence
   `PaperLib.Computability.seqOracle_joinSeq_turingEquivalent`. More generally, for any `Z : Set ℕ`,
   `PaperLib.Computability.rankInSet Z n` counts elements of `Z` strictly below `n`, and
   `PaperLib.Computability.generalizedJoin Z A B` places `B` along `Z` and `A` along `Zᶜ`,
   preserving
   computability whenever `Z` is computable (`ComputablePred.computableIn_generalizedJoin`).
2. **Measure preservation and swap invariance**:
   `PaperLib.Computability.measurePreserving_joinSeq` proves that `(A, B) ↦ joinSeq A B` preserves
   `fairCoinMeasure.prod fairCoinMeasure` into `fairCoinMeasure`, and
   `PaperLib.Computability.isMartinLofRandom_joinSeq_comm` proves `IsMartinLofRandom (joinSeq A B) ↔
   IsMartinLofRandom (joinSeq B A)` via parity swapping.
3. **van Lambalgen's theorem**:
   - `PaperLib.Computability.IsMartinLofRandom.of_joinSeq_left` and
     `PaperLib.Computability.IsMartinLofRandom.relativized_of_joinSeq` prove that if `joinSeq A B`
     is
     Martin-Löf random, then `A` is Martin-Löf random and `B` is Martin-Löf random relative to `A`
     via stage-trimmed oracle-prefix enumeration.
   - `PaperLib.Computability.IsMartinLofRandom.joinSeq` proves the converse by Fubini/Tonelli
     integration
     and Markov's inequality on cylinder slices.
   - `PaperLib.Computability.van_lambalgen_iff`,
     `PaperLib.Computability.IsMartinLofRandom.relativized_swap`, and
     `PaperLib.Computability.van_lambalgen_generalizedJoin_iff` establish the full characterization,
     swap
     symmetry, generalized-join equivalence, and non-vacuity and separation witnesses.

## Main declarations

- `joinSeq`, `PaperLib.Computability.evenHalf`, `PaperLib.Computability.oddHalf`,
  `PaperLib.Computability.seqToSet_joinSeq`,
  `PaperLib.Computability.seqOracle_joinSeq_turingEquivalent`:
  parity join on `ℕ → Bool`, coordinate projections, and Turing equivalence with `PFun.turingJoin`.
- `PaperLib.Computability.rankInSet`, `PaperLib.Computability.generalizedJoin`,
  `PaperLib.Computability.rankInSet_nth`,
  `PaperLib.Computability.generalizedJoin_nth_mem`,
  `PaperLib.Computability.generalizedJoin_nth_compl`,
  `ComputablePred.computable_rankInSet`, `ComputablePred.computableIn_generalizedJoin`:
  ranking function and generalized join along an arbitrary set `Z : Set ℕ`.
- `PaperLib.Computability.evenWord`, `PaperLib.Computability.oddWord`,
  `PaperLib.Computability.interleaveWord`,
  `PaperLib.Computability.measurePreserving_joinSeq`,
  `PaperLib.Computability.measurePreserving_joinSeq_swap`,
  `PaperLib.Computability.isMartinLofRandom_joinSeq_comm`: word splitting/interleaving, fair-coin
  product
  measure preservation, and parity-swap invariance.
- `PaperLib.Computability.IsMartinLofRandom.of_joinSeq_left`,
  `PaperLib.Computability.IsMartinLofRandom.relativized_of_joinSeq`,
  `PaperLib.Computability.IsMartinLofRandom.joinSeq`, `PaperLib.Computability.van_lambalgen_iff`,
  `PaperLib.Computability.IsMartinLofRandom.relativized_swap`,
  `PaperLib.Computability.van_lambalgen_generalizedJoin_iff`: van Lambalgen's theorem and
  corollaries.
-/

public section

open scoped Computability ENNReal

open _root_.Computability

namespace PaperLib.Computability

section ParityAndGeneralizedJoin

/-- Interleave two binary sequences `A, B : ℕ → Bool` by placing `A` on even coordinates and `B`
on odd coordinates. -/
@[expose] def joinSeq (A B : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ if n % 2 = 0 then A (n / 2) else B (n / 2)

/-- Extract the even-indexed subsequence `n ↦ X (2 * n)` of `X : ℕ → Bool`. -/
@[expose] def evenHalf (X : ℕ → Bool) : ℕ → Bool := fun n ↦ X (2 * n)

/-- Extract the odd-indexed subsequence `n ↦ X (2 * n + 1)` of `X : ℕ → Bool`. -/
@[expose] def oddHalf (X : ℕ → Bool) : ℕ → Bool := fun n ↦ X (2 * n + 1)

/-- Definitional equality unfolding `joinSeq`. -/
lemma joinSeq_def (A B : ℕ → Bool) :
    joinSeq A B = fun n ↦ if n % 2 = 0 then A (n / 2) else B (n / 2) := rfl

/-- Definitional equality unfolding `PaperLib.Computability.evenHalf`. -/
lemma evenHalf_def (X : ℕ → Bool) : evenHalf X = fun n ↦ X (2 * n) := rfl

/-- Definitional equality unfolding `PaperLib.Computability.oddHalf`. -/
lemma oddHalf_def (X : ℕ → Bool) : oddHalf X = fun n ↦ X (2 * n + 1) := rfl

/-- On even inputs `2 * n`, `joinSeq A B` evaluates to `A n`. -/
@[simp, grind =] lemma joinSeq_two_mul (A B : ℕ → Bool) (n : ℕ) :
    joinSeq A B (2 * n) = A n := by simp [joinSeq]

/-- On odd inputs `2 * n + 1`, `joinSeq A B` evaluates to `B n`. -/
@[simp, grind =] lemma joinSeq_two_mul_add_one (A B : ℕ → Bool) (n : ℕ) :
    joinSeq A B (2 * n + 1) = B n := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [joinSeq, hdiv]

/-- Extracting the even half of `joinSeq A B` recovers `A`. -/
@[simp, grind =] lemma evenHalf_joinSeq (A B : ℕ → Bool) :
    evenHalf (joinSeq A B) = A := by ext n; simp [evenHalf]

/-- Extracting the odd half of `joinSeq A B` recovers `B`. -/
@[simp, grind =] lemma oddHalf_joinSeq (A B : ℕ → Bool) :
    oddHalf (joinSeq A B) = B := by ext n; simp [oddHalf]

/-- Re-interleaving `evenHalf X` and `oddHalf X` recovers `X`. -/
@[simp, grind =] lemma joinSeq_evenHalf_oddHalf (X : ℕ → Bool) :
    joinSeq (evenHalf X) (oddHalf X) = X := by
  ext n; obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [evenHalf, oddHalf]

/-- Converting `joinSeq A B` to a set yields the parity set join
`(seqToSet A).join (seqToSet B)`. -/
theorem seqToSet_joinSeq (A B : ℕ → Bool) :
    seqToSet (joinSeq A B) = (seqToSet A).join (seqToSet B) := by
  ext n; obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp

private lemma seqToSet_joinSeq_eq_turingJoin (A B : ℕ → Bool) :
    seqToSet (joinSeq A B) = (seqToSet A).turingJoin (seqToSet B) := by
  ext n; obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp

/-- The oracle of `joinSeq A B` is Turing equivalent to the Turing join
`(seqOracle A).turingJoin (seqOracle B)`. -/
theorem seqOracle_joinSeq_turingEquivalent (A B : ℕ → Bool) :
    seqOracle (joinSeq A B) ≡ᵀ (seqOracle A).turingJoin (seqOracle B) := by
  rw [seqOracle_def, seqOracle_def, seqOracle_def, seqToSet_joinSeq_eq_turingJoin]
  exact Set.oracle_turingJoin_turingEquivalent (seqToSet A) (seqToSet B)

/-- `seqOracle A` is Turing reducible to `seqOracle (joinSeq A B)`. -/
theorem turingReducible_left_joinSeq (A B : ℕ → Bool) :
    seqOracle A ≤ᵀ seqOracle (joinSeq A B) :=
  (TuringReducible.turingJoin_left _ _).trans (seqOracle_joinSeq_turingEquivalent A B).2

/-- `seqOracle B` is Turing reducible to `seqOracle (joinSeq A B)`. -/
theorem turingReducible_right_joinSeq (A B : ℕ → Bool) :
    seqOracle B ≤ᵀ seqOracle (joinSeq A B) :=
  (TuringReducible.turingJoin_right _ _).trans (seqOracle_joinSeq_turingEquivalent A B).2

/-- `seqOracle (joinSeq A B)` is the least upper bound of `seqOracle A` and `seqOracle B` under
Turing reducibility. -/
theorem turingReducible_joinSeq_iff {A B O : ℕ → Bool} :
    seqOracle (joinSeq A B) ≤ᵀ seqOracle O ↔
      seqOracle A ≤ᵀ seqOracle O ∧ seqOracle B ≤ᵀ seqOracle O :=
  ⟨fun h ↦ ⟨(turingReducible_left_joinSeq A B).trans h,
      (turingReducible_right_joinSeq A B).trans h⟩,
    fun ⟨hA, hB⟩ ↦ (seqOracle_joinSeq_turingEquivalent A B).1.trans
      (PFun.turingJoin_turingReducible hA hB)⟩

/-- Number of elements of `Z : Set ℕ` strictly below `n : ℕ`. -/
@[expose] noncomputable def rankInSet (Z : Set ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc ↦ @Decidable.byCases (k ∈ Z) ℕ (Classical.propDecidable _)
    (fun _ ↦ acc + 1) (fun _ ↦ acc)) n

/-- Definitional equality unfolding `PaperLib.Computability.rankInSet`. -/
lemma rankInSet_def (Z : Set ℕ) (n : ℕ) :
    rankInSet Z n = Nat.rec 0 (fun k acc ↦ @Decidable.byCases (k ∈ Z) ℕ
      (Classical.propDecidable _) (fun _ ↦ acc + 1) (fun _ ↦ acc)) n := rfl

/-- At `0`, `PaperLib.Computability.rankInSet Z 0` is `0`. -/
@[simp] lemma rankInSet_zero (Z : Set ℕ) : rankInSet Z 0 = 0 := rfl

/-- When `n ∈ Z`, `rankInSet Z (n + 1) = rankInSet Z n + 1`. -/
lemma rankInSet_succ_of_mem {Z : Set ℕ} {n : ℕ} (hn : n ∈ Z) :
    rankInSet Z (n + 1) = rankInSet Z n + 1 := by
  change @Decidable.byCases (n ∈ Z) ℕ (Classical.propDecidable _)
    (fun _ ↦ rankInSet Z n + 1) (fun _ ↦ rankInSet Z n) = rankInSet Z n + 1
  cases Classical.propDecidable (n ∈ Z) with
  | isTrue _ => rfl
  | isFalse h => exact absurd hn h

/-- When `n ∉ Z`, `rankInSet Z (n + 1) = rankInSet Z n`. -/
lemma rankInSet_succ_of_notMem {Z : Set ℕ} {n : ℕ} (hn : n ∉ Z) :
    rankInSet Z (n + 1) = rankInSet Z n := by
  change @Decidable.byCases (n ∈ Z) ℕ (Classical.propDecidable _)
    (fun _ ↦ rankInSet Z n + 1) (fun _ ↦ rankInSet Z n) = rankInSet Z n
  cases Classical.propDecidable (n ∈ Z) with
  | isTrue h => exact absurd h hn
  | isFalse _ => rfl

/-- For any decidable predicate `(· ∈ Z)`, `rankInSet Z n` equals
`((Finset.range n).filter (· ∈ Z)).card`. -/
lemma rankInSet_eq_card_filter (Z : Set ℕ) [DecidablePred (· ∈ Z)] (n : ℕ) :
    rankInSet Z n = ((Finset.range n).filter (· ∈ Z)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hn : n ∈ Z <;> simp [rankInSet_succ_of_mem, rankInSet_succ_of_notMem, hn, ih]

private lemma rankInSet_eq_count (Z : Set ℕ) [DecidablePred (· ∈ Z)] (n : ℕ) :
    rankInSet Z n = Nat.count (· ∈ Z) n := by
  rw [rankInSet_eq_card_filter, Nat.count_eq_card_filter_range]

/-- For an infinite set `Z : Set ℕ`, `rankInSet Z` is the left inverse of `Nat.nth (· ∈ Z)`. -/
@[simp] lemma rankInSet_nth {Z : Set ℕ} (hZ : Z.Infinite) (k : ℕ) :
    rankInSet Z (Nat.nth (· ∈ Z) k) = k := by
  classical
  rw [rankInSet_eq_count]
  exact Nat.count_nth (fun hf ↦ absurd hf hZ)

private lemma nth_rankInSet_of_mem {Z : Set ℕ} {n : ℕ} (hn : n ∈ Z) :
    Nat.nth (· ∈ Z) (rankInSet Z n) = n := by
  classical
  rw [rankInSet_eq_count]
  exact Nat.nth_count hn

/-- Generalized join of `A, B : ℕ → Bool` along `Z : Set ℕ`: places `B` on elements of `Z` (in
increasing order) and `A` on elements of `Zᶜ` (in increasing order). -/
@[expose] noncomputable def generalizedJoin (Z : Set ℕ) (A B : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ @Decidable.byCases (n ∈ Z) Bool (Classical.propDecidable _)
    (fun _ ↦ B (rankInSet Z n)) (fun _ ↦ A (rankInSet Zᶜ n))

/-- Definitional equality unfolding `PaperLib.Computability.generalizedJoin`. -/
lemma generalizedJoin_def (Z : Set ℕ) (A B : ℕ → Bool) :
    generalizedJoin Z A B = fun n ↦ @Decidable.byCases (n ∈ Z) Bool (Classical.propDecidable _)
      (fun _ ↦ B (rankInSet Z n)) (fun _ ↦ A (rankInSet Zᶜ n)) := rfl

/-- When `n ∈ Z`, `PaperLib.Computability.generalizedJoin Z A B n` evaluates to `B (rankInSet Z n)`.
-/
@[simp] lemma generalizedJoin_of_mem {Z : Set ℕ} {A B : ℕ → Bool} {n : ℕ} (hn : n ∈ Z) :
    generalizedJoin Z A B n = B (rankInSet Z n) := by
  rw [generalizedJoin_def]; dsimp only
  cases Classical.propDecidable (n ∈ Z) with
  | isTrue _ => rfl
  | isFalse h => exact absurd hn h

/-- When `n ∉ Z`, `PaperLib.Computability.generalizedJoin Z A B n` evaluates to `A (rankInSet Zᶜ
n)`. -/
@[simp] lemma generalizedJoin_of_notMem {Z : Set ℕ} {A B : ℕ → Bool} {n : ℕ} (hn : n ∉ Z) :
    generalizedJoin Z A B n = A (rankInSet Zᶜ n) := by
  rw [generalizedJoin_def]; dsimp only
  cases Classical.propDecidable (n ∈ Z) with
  | isTrue h => exact absurd h hn
  | isFalse _ => rfl

/-- Along an infinite set `Z : Set ℕ`, evaluating `generalizedJoin Z A B` at the `k`-th element
of `Z` recovers `B k`. -/
@[simp] lemma generalizedJoin_nth_mem {Z : Set ℕ} (hZ : Z.Infinite) (A B : ℕ → Bool) (k : ℕ) :
    generalizedJoin Z A B (Nat.nth (· ∈ Z) k) = B k := by
  have hmem : Nat.nth (· ∈ Z) k ∈ Z := Nat.nth_mem_of_infinite hZ k
  rw [generalizedJoin_of_mem hmem, rankInSet_nth hZ k]

/-- Along a coinfinite set `Z : Set ℕ`, evaluating `generalizedJoin Z A B` at the `k`-th element
of `Zᶜ` recovers `A k`. -/
@[simp] lemma generalizedJoin_nth_compl {Z : Set ℕ} (hZc : Zᶜ.Infinite) (A B : ℕ → Bool) (k : ℕ) :
    generalizedJoin Z A B (Nat.nth (· ∉ Z) k) = A k := by
  have hmem : Nat.nth (· ∉ Z) k ∈ Zᶜ := Nat.nth_mem_of_infinite hZc k
  rw [generalizedJoin_of_notMem hmem]; exact congrArg A (rankInSet_nth hZc k)

/-- When `Z : Set ℕ` is computable, the ranking function `PaperLib.Computability.rankInSet Z` is
computable. -/
theorem ComputablePred.computable_rankInSet {Z : Set ℕ} (hZ : ComputablePred (· ∈ Z)) :
    Computable (rankInSet Z) := by
  obtain ⟨b, hb, hZb⟩ := ComputablePred.computable_iff.mp hZ
  have hstep : Computable₂ (fun (_ : ℕ) (q : ℕ × ℕ) ↦ cond (b q.1) (q.2 + 1) q.2) :=
    (Computable.cond (hb.comp (Computable.fst.comp Computable.snd))
      (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  refine (Computable.nat_rec Computable.id (Computable.const 0) hstep).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' : Nat.rec 0 (fun y IH ↦ bif b y then IH + 1 else IH) n = rankInSet Z n := ih
    change (bif b n then (Nat.rec 0 (fun y IH ↦ bif b y then IH + 1 else IH) n) + 1
      else (Nat.rec 0 (fun y IH ↦ bif b y then IH + 1 else IH) n)) = _
    rw [ih']
    by_cases hn : n ∈ Z
    · simp [rankInSet_succ_of_mem hn, (iff_of_eq (congr_fun hZb n)).mp hn]
    · have hbn : b n = false := Bool.eq_false_iff.mpr (mt (iff_of_eq (congr_fun hZb n)).mpr hn)
      simp [rankInSet_succ_of_notMem hn, hbn]

/-- When `Z : Set ℕ` is computable, `PaperLib.Computability.generalizedJoin Z A B` is computable in
`{seqOracle (joinSeq A B)}`. -/
theorem ComputablePred.computableIn_generalizedJoin {Z : Set ℕ} (hZ : ComputablePred (· ∈ Z))
    (A B : ℕ → Bool) :
    ComputableIn {seqOracle (joinSeq A B)} (generalizedJoin Z A B) := by
  obtain ⟨b, hb, hZb⟩ := ComputablePred.computable_iff.mp hZ
  have hJ : ComputableIn {seqOracle (joinSeq A B)} (joinSeq A B) :=
    computableIn_self (joinSeq A B)
  have hA : ComputableIn {seqOracle (joinSeq A B)} A :=
    (hJ.comp Primrec.nat_double.computableIn).of_eq fun n ↦ by simp
  have hB : ComputableIn {seqOracle (joinSeq A B)} B :=
    (hJ.comp Primrec.nat_double_succ.computableIn).of_eq fun n ↦ by simp
  have hcond3 : Primrec (fun p : Bool × Bool × Bool ↦ cond p.1 p.2.1 p.2.2) :=
    Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (hcond3.computableIn.comp (hb.computableIn.pair
    ((hB.comp (ComputablePred.computable_rankInSet hZ).computableIn).pair
      (hA.comp (ComputablePred.computable_rankInSet (Z := Zᶜ) hZ.not).computableIn)))).of_eq
    fun n ↦ ?_
  by_cases hn : n ∈ Z
  · simp [generalizedJoin_of_mem hn, (iff_of_eq (congr_fun hZb n)).mp hn]
  · have hbn : b n = false := Bool.eq_false_iff.mpr (mt (iff_of_eq (congr_fun hZb n)).mpr hn)
    simp [generalizedJoin_of_notMem hn, hbn]

end ParityAndGeneralizedJoin

section WordSplittingAndMeasurePreservation

/-- Even-indexed subword `(σ[0], σ[2], ...)` of a finite binary word `σ : List Bool`. -/
@[expose] def evenWord (σ : List Bool) : List Bool :=
  List.ofFn fun i : Fin ((σ.length + 1) / 2) ↦ σ[2 * i.1]'(by omega)

/-- Odd-indexed subword `(σ[1], σ[3], ...)` of a finite binary word `σ : List Bool`. -/
@[expose] def oddWord (σ : List Bool) : List Bool :=
  List.ofFn fun i : Fin (σ.length / 2) ↦ σ[2 * i.1 + 1]'(by omega)

/-- Interleave two finite binary words `τ, σ : List Bool` up to `min τ.length σ.length`. -/
@[expose] def interleaveWord (τ σ : List Bool) : List Bool :=
  List.ofFn fun i : Fin (2 * min τ.length σ.length) ↦
    if i.1 % 2 = 0 then τ[i.1 / 2]'(by omega) else σ[i.1 / 2]'(by omega)

/-- Definitional equality unfolding `PaperLib.Computability.evenWord`. -/
lemma evenWord_def (σ : List Bool) :
    evenWord σ = List.ofFn fun i : Fin ((σ.length + 1) / 2) ↦ σ[2 * i.1]'(by omega) := rfl

/-- Definitional equality unfolding `PaperLib.Computability.oddWord`. -/
lemma oddWord_def (σ : List Bool) :
    oddWord σ = List.ofFn fun i : Fin (σ.length / 2) ↦ σ[2 * i.1 + 1]'(by omega) := rfl

/-- Definitional equality unfolding `PaperLib.Computability.interleaveWord`. -/
lemma interleaveWord_def (τ σ : List Bool) :
    interleaveWord τ σ = List.ofFn fun i : Fin (2 * min τ.length σ.length) ↦
      if i.1 % 2 = 0 then τ[i.1 / 2]'(by omega) else σ[i.1 / 2]'(by omega) := rfl

/-- Length of `PaperLib.Computability.evenWord σ`. -/
@[simp, grind =] lemma length_evenWord (σ : List Bool) :
    (evenWord σ).length = (σ.length + 1) / 2 := by simp [evenWord]

/-- Length of `PaperLib.Computability.oddWord σ`. -/
@[simp, grind =] lemma length_oddWord (σ : List Bool) :
    (oddWord σ).length = σ.length / 2 := by simp [oddWord]

/-- Sum of lengths of `evenWord σ` and `oddWord σ` equals `σ.length`. -/
lemma length_evenWord_add_length_oddWord (σ : List Bool) :
    (evenWord σ).length + (oddWord σ).length = σ.length := by
  rw [length_evenWord, length_oddWord]; omega

/-- Coordinate access on `PaperLib.Computability.evenWord σ`. -/
@[simp, grind =] lemma getElem_evenWord (σ : List Bool) {i : ℕ} (hi : i < (evenWord σ).length) :
    (evenWord σ)[i] = σ[2 * i]'(by rw [length_evenWord] at hi; omega) := by simp [evenWord]

/-- Coordinate access on `PaperLib.Computability.oddWord σ`. -/
@[simp, grind =] lemma getElem_oddWord (σ : List Bool) {i : ℕ} (hi : i < (oddWord σ).length) :
    (oddWord σ)[i] = σ[2 * i + 1]'(by rw [length_oddWord] at hi; omega) := by simp [oddWord]

/-- Length of `PaperLib.Computability.interleaveWord τ σ`. -/
@[simp, grind =] lemma length_interleaveWord (τ σ : List Bool) :
    (interleaveWord τ σ).length = 2 * min τ.length σ.length := by simp [interleaveWord]

/-- Even-coordinate access on `PaperLib.Computability.interleaveWord τ σ`. -/
@[simp, grind =] lemma getElem_interleaveWord_two_mul (τ σ : List Bool) {i : ℕ}
    (hi : 2 * i < (interleaveWord τ σ).length) :
    (interleaveWord τ σ)[2 * i] = τ[i]'(by rw [length_interleaveWord] at hi; omega) := by
  simp [interleaveWord]

/-- Odd-coordinate access on `PaperLib.Computability.interleaveWord τ σ`. -/
@[simp, grind =] lemma getElem_interleaveWord_two_mul_add_one (τ σ : List Bool) {i : ℕ}
    (hi : 2 * i + 1 < (interleaveWord τ σ).length) :
    (interleaveWord τ σ)[2 * i + 1] = σ[i]'(by rw [length_interleaveWord] at hi; omega) := by
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [interleaveWord, hdiv]

/-- For equal-length words `τ, σ`, `evenWord (interleaveWord τ σ) = τ`. -/
@[simp] lemma evenWord_interleaveWord {τ σ : List Bool} (hlen : τ.length = σ.length) :
    evenWord (interleaveWord τ σ) = τ := by
  refine List.ext_getElem (by simp [hlen]; omega) fun i _ _ ↦ ?_
  rw [getElem_evenWord, getElem_interleaveWord_two_mul]

/-- For equal-length words `τ, σ`, `oddWord (interleaveWord τ σ) = σ`. -/
@[simp] lemma oddWord_interleaveWord {τ σ : List Bool} (hlen : τ.length = σ.length) :
    oddWord (interleaveWord τ σ) = σ := by
  refine List.ext_getElem (by simp [hlen]) fun i _ _ ↦ ?_
  rw [getElem_oddWord, getElem_interleaveWord_two_mul_add_one]

/-- Preimage of `PiNat.wordCylinder σ` under `(X, Y) ↦ joinSeq X Y` is the product cylinder
`PiNat.wordCylinder (evenWord σ) ×ˢ PiNat.wordCylinder (oddWord σ)`. -/
theorem preimage_joinSeq_wordCylinder (σ : List Bool) :
    (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ joinSeq p.1 p.2) ⁻¹' PiNat.wordCylinder σ =
      PiNat.wordCylinder (evenWord σ) ×ˢ PiNat.wordCylinder (oddWord σ) := by
  ext ⟨X, Y⟩
  simp only [Set.mem_preimage, Set.mem_prod, PiNat.mem_wordCylinder_iff, length_evenWord,
    length_oddWord]
  refine ⟨fun H ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨HX, HY⟩ i hi ↦ ?_⟩
  · rw [getElem_evenWord σ (by simp [hj]), ← H (2 * j) (by omega), joinSeq_two_mul]
  · rw [getElem_oddWord σ (by simp [hj]), ← H (2 * j + 1) (by omega), joinSeq_two_mul_add_one]
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [joinSeq_two_mul, HX j (by omega), getElem_evenWord]
    · rw [joinSeq_two_mul_add_one, HY j (by omega), getElem_oddWord]

/-- For equal-length words `τ, σ`, `joinSeq X Y ∈ PiNat.wordCylinder (interleaveWord τ σ)` holds
iff `X ∈ PiNat.wordCylinder τ` and `Y ∈ PiNat.wordCylinder σ`. -/
theorem joinSeq_mem_wordCylinder_interleaveWord {τ σ : List Bool} (hlen : τ.length = σ.length)
    (X Y : ℕ → Bool) :
    joinSeq X Y ∈ PiNat.wordCylinder (interleaveWord τ σ) ↔
      X ∈ PiNat.wordCylinder τ ∧ Y ∈ PiNat.wordCylinder σ := by
  have hmem := Set.ext_iff.mp (preimage_joinSeq_wordCylinder (interleaveWord τ σ)) (X, Y)
  rw [evenWord_interleaveWord hlen, oddWord_interleaveWord hlen] at hmem
  exact hmem

private lemma primrec_list_ofFn {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → ℕ → β} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a ↦ List.ofFn fun i : Fin (n a) ↦ f a i.1 := by
  have hrec : Primrec fun a ↦
      Nat.rec (motive := fun _ ↦ List β) [] (fun k acc ↦ acc ++ [f a k]) (n a) :=
    (Primrec.nat_rec (Primrec.const [])
      (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
        (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂).comp Primrec.id hn
  refine hrec.of_eq fun a ↦ ?_
  induction n a with
  | zero => simp
  | succ k ih =>
    change (Nat.rec [] (fun k acc ↦ acc ++ [f a k]) k) ++ [f a k] = _
    rw [ih, List.ofFn_succ', List.concat_eq_append]; simp

private lemma primrec_stridedWord (c d : ℕ) :
    Primrec fun σ : List Bool ↦
      List.ofFn fun i : Fin ((σ.length + c) / 2) ↦ (σ[2 * i.1 + d]?).getD default :=
  primrec_list_ofFn
    (Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.list_length (Primrec.const c))
      (Primrec.const 2))
    (Primrec.option_getD_default.comp (Primrec.list_getElem?.comp Primrec.fst
      (Primrec.nat_add.comp (Primrec.nat_double.comp Primrec.snd) (Primrec.const d)))).to₂

private lemma primrec_evenWord : Primrec evenWord := by
  refine (primrec_stridedWord 1 0).of_eq fun σ ↦
    List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  rw [length_evenWord] at hi₂
  have hlt : 2 * i < σ.length := by omega
  simp [evenWord, hlt]

private lemma primrec_oddWord : Primrec oddWord := by
  refine (primrec_stridedWord 0 1).of_eq fun σ ↦
    List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  rw [length_oddWord] at hi₂
  have hlt : 2 * i + 1 < σ.length := by omega
  simp [oddWord, hlt]

private lemma primrec₂_interleaveWord : Primrec₂ interleaveWord := by
  have hmod : Primrec (fun i : ℕ ↦ decide (i % 2 = 0)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)).decide
  have hdiv : Primrec (fun i : ℕ ↦ i / 2) := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  refine (primrec_list_ofFn
    (Primrec.nat_double.comp
      (Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd)))
    (Primrec.cond (hmod.comp Primrec.snd)
      (Primrec.option_getD_default.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (hdiv.comp Primrec.snd)))
      (Primrec.option_getD_default.comp
        (Primrec.list_getElem?.comp
          (Primrec.snd.comp Primrec.fst) (hdiv.comp Primrec.snd)))).to₂).of_eq
    fun ⟨τ, σ⟩ ↦ List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  rw [length_interleaveWord] at hi₂; dsimp only at hi₂ ⊢
  have hlt1 : i / 2 < τ.length := by omega
  have hlt2 : i / 2 < σ.length := by omega
  simp only [List.getElem_ofFn, interleaveWord]
  by_cases him : i % 2 = 0 <;> simp [him, hlt1, hlt2]

/-- The parity join `(A, B) ↦ joinSeq A B` is measure-preserving from
`fairCoinMeasure.prod fairCoinMeasure` to `fairCoinMeasure`. -/
theorem measurePreserving_joinSeq :
    MeasureTheory.MeasurePreserving
      (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ joinSeq p.1 p.2)
      (fairCoinMeasure.prod fairCoinMeasure) fairCoinMeasure := by
  have hmeas : Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ joinSeq p.1 p.2) :=
    measurable_pi_iff.mpr fun n ↦ by
      by_cases hn : n % 2 = 0
      · simp only [joinSeq, hn, ↓reduceIte]; exact (measurable_pi_apply (n / 2)).comp measurable_fst
      · simp only [joinSeq, hn, ↓reduceIte]; exact (measurable_pi_apply (n / 2)).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  rw [fairCoinMeasure_def]
  refine MeasureTheory.Measure.eq_infinitePi (fun _ : ℕ ↦ fairCoinBitMeasure) fun s t _ ↦ ?_
  rw [← fairCoinMeasure_def, MeasureTheory.Measure.map_apply hmeas
    (MeasurableSet.pi s.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete)]
  let s₀ : Finset ℕ := s.preimage (2 * ·) (fun a _ b _ h ↦ by dsimp only at h; omega)
  let s₁ : Finset ℕ := s.preimage (2 * · + 1) (fun a _ b _ h ↦ by dsimp only at h; omega)
  have hs₀ : ∀ k, k ∈ s₀ ↔ 2 * k ∈ s := fun _ ↦ Finset.mem_preimage
  have hs₁ : ∀ k, k ∈ s₁ ↔ 2 * k + 1 ∈ s := fun _ ↦ Finset.mem_preimage
  have hpre : (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ joinSeq p.1 p.2) ⁻¹' Set.pi (s : Set ℕ) t =
      (Set.pi (s₀ : Set ℕ) (fun k ↦ t (2 * k))) ×ˢ
        (Set.pi (s₁ : Set ℕ) (fun k ↦ t (2 * k + 1))) := by
    ext ⟨X, Y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, hs₀, hs₁]
    refine ⟨fun H ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨HX, HY⟩ n hn ↦ ?_⟩
    · simpa using H (2 * k) hk
    · simpa using H (2 * k + 1) hk
    · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · simpa using HX k hn
      · simpa using HY k hn
  rw [hpre, MeasureTheory.Measure.prod_prod, fairCoinMeasure_def,
    MeasureTheory.Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
    MeasureTheory.Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hunion : s₀.image (2 * ·) ∪ s₁.image (2 * · + 1) = s := by
    ext n; simp only [Finset.mem_union, Finset.mem_image, hs₀, hs₁]
    refine ⟨fun h ↦ by rcases h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> exact hk, fun hn ↦ ?_⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact Or.inl ⟨k, hn, rfl⟩
    · exact Or.inr ⟨k, hn, rfl⟩
  have hdisj : Disjoint (s₀.image (2 * ·)) (s₁.image (2 * · + 1)) := by
    rw [Finset.disjoint_left]; rintro n hn₀ hn₁
    rcases Finset.mem_image.mp hn₀ with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hn₁ with ⟨b, _, hab⟩; omega
  conv_rhs => rw [← hunion, Finset.prod_union hdisj]
  rw [Finset.prod_image (fun a _ b _ h ↦ by omega),
    Finset.prod_image (fun a _ b _ h ↦ by omega)]

private def swapParity (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

private lemma swapParity_injective : Function.Injective swapParity := by
  intro a b hab
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' a <;>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' b <;>
    simp [swapParity] at hab <;> omega

private lemma computable_swapParity : Computable swapParity := by
  have hmod : Primrec (fun n : ℕ ↦ decide (n % 2 = 0)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)).decide
  refine (Primrec.cond hmod Primrec.succ Primrec.pred).to_comp.of_eq fun n ↦ ?_
  by_cases hn : n % 2 = 0 <;> simp [swapParity, hn]

private lemma joinSeq_swap_eq_comp (X : ℕ → Bool) :
    joinSeq (oddHalf X) (evenHalf X) = X ∘ swapParity := by
  ext n; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [oddHalf, evenHalf, swapParity]

private lemma joinSeq_comm_eq_comp (A B : ℕ → Bool) :
    joinSeq B A = (joinSeq A B) ∘ swapParity := by
  ext n; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [swapParity]

/-- Swapping the even and odd halves of a sequence preserves `fairCoinMeasure`. -/
theorem measurePreserving_joinSeq_swap :
    MeasureTheory.MeasurePreserving
      (fun X : ℕ → Bool ↦ joinSeq (oddHalf X) (evenHalf X))
      fairCoinMeasure fairCoinMeasure := by
  simpa only [joinSeq_swap_eq_comp] using measurePreserving_comp_injective swapParity_injective

/-- Swapping the two arguments of `joinSeq` preserves Martin-Löf randomness. -/
theorem isMartinLofRandom_joinSeq_comm {A B : ℕ → Bool} :
    IsMartinLofRandom (joinSeq A B) ↔ IsMartinLofRandom (joinSeq B A) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [joinSeq_comm_eq_comp]
    exact IsMartinLofRandom.comp_injective h computable_swapParity swapParity_injective
  · rw [joinSeq_comm_eq_comp B A]
    exact IsMartinLofRandom.comp_injective h computable_swapParity swapParity_injective

end WordSplittingAndMeasurePreservation

section VanLambalgenTheorem

/-- If `joinSeq A B` is Martin-Löf random, then `A` is Martin-Löf random. -/
theorem IsMartinLofRandom.of_joinSeq_left {A B : ℕ → Bool}
    (hAB : IsMartinLofRandom (joinSeq A B)) : IsMartinLofRandom A := by
  have hA : A = (joinSeq A B) ∘ (2 * ·) := (evenHalf_joinSeq A B).symm
  rw [hA]
  exact IsMartinLofRandom.comp_injective hAB Primrec.nat_double.to_comp fun x y h ↦ by omega

/-- If `joinSeq A B` is Martin-Löf random, then `B` is Martin-Löf random. -/
theorem IsMartinLofRandom.of_joinSeq_right {A B : ℕ → Bool}
    (hAB : IsMartinLofRandom (joinSeq A B)) : IsMartinLofRandom B :=
  IsMartinLofRandom.of_joinSeq_left (isMartinLofRandom_joinSeq_comm.mp hAB)

private lemma prefix_foldl_step {α β : Type*} (f : List α → β → List α)
    (hf : ∀ acc x, acc <+: f acc x) (init : List α) (xs : List β) :
    init <+: xs.foldl f init := by
  induction xs generalizing init with
  | nil => exact List.prefix_refl _
  | cons x tl ih => exact (hf init x).trans (ih (f init x))

private def prefixAnswers (τ : List Bool) (z : ℕ) : Option ℕ :=
  (τ[z]?).map fun b ↦ bif b then 1 else 0

private lemma primrec₂_prefixAnswers : Primrec₂ prefixAnswers :=
  (Primrec.option_map Primrec.list_getElem?
    (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)).to₂).to₂

private lemma prefixAnswers_eq_some_iff {τ : List Bool} {z y : ℕ} :
    prefixAnswers τ z = some y ↔
      ∃ h : z < τ.length, y = (bif τ[z] then 1 else 0) := by
  rw [prefixAnswers, Option.map_eq_some_iff]
  refine ⟨fun ⟨b, hb, hy⟩ ↦ ?_, fun ⟨hz, hy⟩ ↦ ⟨τ[z], List.getElem?_eq_getElem hz, hy.symm⟩⟩
  obtain ⟨hz, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact ⟨hz, hy.symm⟩

private lemma evaln_partAnswers_of_evaln_prefixAnswers {τ : List Bool} {X : ℕ → Bool}
    (hX : X ∈ PiNat.wordCylinder τ) {k : ℕ} {c : TauCeti.Oracle.Single.Code} {n : ℕ}
    {d : TauCeti.Oracle.Single.Code.Halt}
    (h : TauCeti.Oracle.Single.Code.evaln (prefixAnswers τ) k c n = some d) :
    TauCeti.Oracle.Single.Code.evaln
      (PaperLib.Oracle.Single.Code.partAnswers (seqOracle X)) k c n = some d := by
  refine PaperLib.Oracle.Single.Code.evaln_eq_some_of_forall_lt_use h fun z _ y hy ↦ ?_
  obtain ⟨hz, rfl⟩ := prefixAnswers_eq_some_iff.mp hy
  rw [PaperLib.Oracle.Single.Code.partAnswers_eq_some_iff, seqOracle_apply, Part.mem_some_iff,
    PiNat.mem_wordCylinder_iff.mp hX z hz]

private lemma evaln_prefixAnswers_of_evaln_partAnswers {X : ℕ → Bool} {L k : ℕ}
    {c : TauCeti.Oracle.Single.Code} {n : ℕ} {d : TauCeti.Oracle.Single.Code.Halt}
    (hd : TauCeti.Oracle.Single.Code.evaln
      (PaperLib.Oracle.Single.Code.partAnswers (seqOracle X)) k c n = some d)
    (hL : d.use ≤ L) :
    TauCeti.Oracle.Single.Code.evaln (prefixAnswers (prefixWord X L)) k c n = some d := by
  refine PaperLib.Oracle.Single.Code.evaln_eq_some_of_forall_lt_use hd fun z hz y hy ↦ ?_
  rw [PaperLib.Oracle.Single.Code.partAnswers_eq_some_iff, seqOracle_apply,
    Part.mem_some_iff] at hy
  exact prefixAnswers_eq_some_iff.mpr
    ⟨by rw [length_prefixWord]; exact hz.trans_le hL, by rw [getElem_prefixWord, hy]⟩

private def sliceMeasureLeTwoPowInv (L : List (List Bool × List Bool)) (m : ℕ) : Bool :=
  (wordsOfLength (maxLenList (L.map Prod.fst))).all fun w ↦
    finCylinderMeasureLeTwoPowInv ((L.filter fun p ↦ decide (p.1 <+: w)).map Prod.snd) m

private lemma primrec₂_sliceMeasureLeTwoPowInv : Primrec₂ sliceMeasureLeTwoPowInv := by
  have hwords : Primrec (fun L : List (List Bool × List Bool) ↦
      wordsOfLength (maxLenList (L.map Prod.fst))) :=
    primrec_wordsOfLength.comp
      (primrec_maxLenList.comp (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd)))
  have hfilt : Primrec (fun q : List Bool × (List (List Bool × List Bool) × ℕ) ↦
      (q.2.1.filter fun p ↦ decide (p.1 <+: q.1)).map Prod.snd) := by
    have hrel : PrimrecRel (fun (p : List Bool × List Bool) (w : List Bool) ↦ p.1 <+: w) :=
      List.primrecRel_isPrefix.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    exact Primrec.list_map
      ((hrel.listFilter.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).of_eq fun _ ↦
        List.filter_congr fun _ _ ↦ by simp)
      (Primrec.snd.comp Primrec.snd)
  have hpred : PrimrecRel (fun (w : List Bool) (Lm : List (List Bool × List Bool) × ℕ) ↦
      finCylinderMeasureLeTwoPowInv
        ((Lm.1.filter fun p ↦ decide (p.1 <+: w)).map Prod.snd) Lm.2 = true) :=
    Primrec.eq.comp (primrec_finCylinderMeasureLeTwoPowInv.comp
      hfilt (Primrec.snd.comp Primrec.snd)) (Primrec.const true)
  refine ((PrimrecRel.forall_mem_list hpred).comp
    (hwords.comp Primrec.fst) Primrec.id).decide.to₂.of_eq fun L m ↦ ?_
  rw [Bool.eq_iff_iff]; simp [sliceMeasureLeTwoPowInv]

private lemma sliceSet_eq_biUnion_filter {L : List (List Bool × List Bool)} {w : List Bool}
    (hw : ∀ p ∈ L, p.1.length ≤ w.length) {X : ℕ → Bool} (hXw : X ∈ PiNat.wordCylinder w) :
    (⋃ p ∈ L, ⋃ (_ : X ∈ PiNat.wordCylinder p.1), PiNat.wordCylinder p.2) =
      ⋃ σ ∈ (L.filter fun p ↦ decide (p.1 <+: w)).map Prod.snd, PiNat.wordCylinder σ := by
  ext Y
  simp only [Set.mem_iUnion, exists_prop, List.mem_map, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun ⟨p, hp, hXp, hY⟩ ↦ ⟨p.2, ⟨p, ⟨hp, ?_⟩, rfl⟩, hY⟩,
    fun ⟨_, ⟨p, ⟨hp, hpw⟩, rfl⟩, hY⟩ ↦ ⟨p, hp, hpw.wordCylinder_subset hXw, hY⟩⟩
  rw [← mem_wordCylinder_iff_prefixWord.mp hXw]
  exact (mem_wordCylinder_iff_isPrefix (hw p hp)).mp hXp

private lemma sliceMeasureLeTwoPowInv_eq_true_iff {L : List (List Bool × List Bool)} {m : ℕ} :
    sliceMeasureLeTwoPowInv L m = true ↔
      ∀ X : ℕ → Bool,
        fairCoinMeasure
          (⋃ p ∈ L, ⋃ (_ : X ∈ PiNat.wordCylinder p.1), PiNat.wordCylinder p.2) ≤
          (2 : ℝ≥0∞)⁻¹ ^ m := by
  let N := maxLenList (L.map Prod.fst)
  rw [sliceMeasureLeTwoPowInv, List.all_eq_true]
  refine ⟨fun H X ↦ ?_, fun H w hw ↦ ?_⟩
  · let w := prefixWord X N
    have hwlen : ∀ p ∈ L, p.1.length ≤ w.length := fun p hp ↦ by
      rw [length_prefixWord]; exact length_le_maxLenList (List.mem_map.mpr ⟨p, hp, rfl⟩)
    rw [sliceSet_eq_biUnion_filter hwlen (prefixWord_self_mem_wordCylinder X N)]
    exact finCylinderMeasureLeTwoPowInv_eq_true_iff.mp
      (H w (mem_wordsOfLength.mpr (length_prefixWord X N)))
  · have hwlen' : w.length = N := mem_wordsOfLength.mp hw
    have hwlen : ∀ p ∈ L, p.1.length ≤ w.length := fun p hp ↦ by
      rw [hwlen']; exact length_le_maxLenList (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hslice := H (PiNat.prependWord w (fun _ ↦ false))
    rw [sliceSet_eq_biUnion_filter hwlen (PiNat.prependWord_mem_wordCylinder w _)] at hslice
    exact finCylinderMeasureLeTwoPowInv_eq_true_iff.mpr hslice

private def allWordPairs (L : ℕ) : List (List Bool × List Bool) :=
  ((wordsOfLength L).map fun τ ↦ (wordsOfLength L).map fun σ ↦ (τ, σ)).flatten

private lemma primrec_allWordPairs : Primrec allWordPairs :=
  Primrec.list_flatten.comp (Primrec.list_map primrec_wordsOfLength
    (Primrec.list_map (primrec_wordsOfLength.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))

private lemma mem_allWordPairs_iff {L : ℕ} {p : List Bool × List Bool} :
    p ∈ allWordPairs L ↔ p.1.length = L ∧ p.2.length = L := by
  rcases p with ⟨τ, σ⟩; simp [allWordPairs, mem_wordsOfLength]

private def candidateHalts (c : TauCeti.Oracle.Single.Code) (m L : ℕ) (p : List Bool × List Bool) :
    Bool :=
  (List.range (p.2.length + 1)).any fun i ↦
    (TauCeti.Oracle.Single.Code.evaln (prefixAnswers p.1) L c
      (Encodable.encode (m, p.2.take i))).isSome

private lemma primrec_candidateHalts (c : TauCeti.Oracle.Single.Code) :
    Primrec (fun q : (ℕ × ℕ) × (List Bool × List Bool) ↦
      candidateHalts c q.1.1 q.1.2 q.2) := by
  have hevaln := (TauCeti.Oracle.Single.Code.primrec_evaln primrec₂_prefixAnswers).comp
    (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.const c).pair (Primrec.snd.comp Primrec.snd))))
  have hinner : PrimrecRel (fun (i : ℕ) (q : (ℕ × ℕ) × (List Bool × List Bool)) ↦
      (TauCeti.Oracle.Single.Code.evaln (prefixAnswers q.2.1) q.1.2 c
        (Encodable.encode (q.1.1, q.2.2.take i))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (hevaln.comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.encode.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
            (Primrec.list_take.comp Primrec.fst
              (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))))
      (Primrec.const true)
  refine ((PrimrecRel.exists_mem_list hinner).comp
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      (Primrec.snd.comp Primrec.snd)))) Primrec.id).decide.of_eq fun q ↦ ?_
  rw [Bool.eq_iff_iff]; simp [candidateHalts]

private def acceptPair (c : TauCeti.Oracle.Single.Code) (m L : ℕ)
    (acc : List (List Bool × List Bool)) (p : List Bool × List Bool) :
    List (List Bool × List Bool) :=
  if candidateHalts c m L p && sliceMeasureLeTwoPowInv (acc ++ [p]) m then acc ++ [p] else acc

private lemma primrec_acceptPair (c : TauCeti.Oracle.Single.Code) :
    Primrec (fun q : (ℕ × ℕ) × (List (List Bool × List Bool) × (List Bool × List Bool)) ↦
      acceptPair c q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hnext : Primrec
      (fun q : (ℕ × ℕ) × (List (List Bool × List Bool) × (List Bool × List Bool)) ↦
        q.2.1 ++ [q.2.2]) :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
  have hhalt : PrimrecPred
      (fun q : (ℕ × ℕ) × (List (List Bool × List Bool) × (List Bool × List Bool)) ↦
        candidateHalts c q.1.1 q.1.2 q.2.2 = true) :=
    Primrec.eq.comp
      ((primrec_candidateHalts c).comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (Primrec.const true)
  have hmeas : PrimrecPred
      (fun q : (ℕ × ℕ) × (List (List Bool × List Bool) × (List Bool × List Bool)) ↦
        sliceMeasureLeTwoPowInv (q.2.1 ++ [q.2.2]) q.1.1 = true) :=
    Primrec.eq.comp (primrec₂_sliceMeasureLeTwoPowInv.comp hnext (Primrec.fst.comp Primrec.fst))
      (Primrec.const true)
  refine (Primrec.ite (hhalt.and hmeas) hnext (Primrec.fst.comp Primrec.snd)).of_eq fun q ↦ ?_
  by_cases h1 : candidateHalts c q.1.1 q.1.2 q.2.2 = true <;>
    by_cases h2 : sliceMeasureLeTwoPowInv (q.2.1 ++ [q.2.2]) q.1.1 = true <;>
    simp [acceptPair, h1, h2]

private def trimmedJoinList (c : TauCeti.Oracle.Single.Code) (m : ℕ) :
    ℕ → List (List Bool × List Bool)
  | 0 => []
  | L + 1 => (allWordPairs L).foldl (acceptPair c m L) (trimmedJoinList c m L)

private lemma primrec₂_trimmedJoinList (c : TauCeti.Oracle.Single.Code) :
    Primrec₂ (trimmedJoinList c) := by
  have hstep : Primrec₂
      (fun (q : ℕ × (ℕ × List (List Bool × List Bool)))
        (ap : List (List Bool × List Bool) × (List Bool × List Bool)) ↦
        acceptPair c q.1 q.2.1 ap.1 ap.2) :=
    ((primrec_acceptPair c).comp (((Primrec.fst.comp Primrec.fst).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)).to₂.of_eq
      fun _ _ ↦ rfl
  have houter := Primrec.list_foldl
    (primrec_allWordPairs.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd) hstep
  refine Primrec₂.of_eq (Primrec.nat_rec (Primrec.const []) houter.to₂) fun m L ↦ ?_
  induction L with
  | zero => rfl
  | succ L ih => rw [trimmedJoinList, ← ih]

private lemma mem_trimmedJoinList_of_le (c : TauCeti.Oracle.Single.Code) (m : ℕ)
    {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {p : List Bool × List Bool}
    (hp : p ∈ trimmedJoinList c m L₁) :
    p ∈ trimmedJoinList c m L₂ := by
  have hpre : trimmedJoinList c m L₁ <+: trimmedJoinList c m L₂ := by
    induction h with
    | refl => exact List.prefix_refl _
    | @step k _ ih =>
      exact ih.trans (prefix_foldl_step _ (fun acc q ↦ by
        dsimp only [acceptPair]; split_ifs
        · exact List.prefix_append _ _
        · exact List.prefix_refl _) _ _)
  exact hpre.subset hp

private def joinPairInv (c : TauCeti.Oracle.Single.Code) (m L : ℕ)
    (acc : List (List Bool × List Bool)) : Prop :=
  (∀ p ∈ acc, p.1.length = p.2.length ∧ p.1.length ≤ L ∧
      ∃ k, candidateHalts c m k p = true) ∧
    sliceMeasureLeTwoPowInv acc m = true

private lemma joinPairInv_acceptPair (c : TauCeti.Oracle.Single.Code) (m L : ℕ)
    {acc : List (List Bool × List Bool)} {p : List Bool × List Bool}
    (hp : p ∈ allWordPairs L) (hacc : joinPairInv c m L acc) :
    joinPairInv c m L (acceptPair c m L acc p) := by
  dsimp only [acceptPair]; split_ifs with hc
  · rw [Bool.and_eq_true] at hc
    refine ⟨fun q hq ↦ ?_, hc.2⟩
    rcases List.mem_append.mp hq with hq' | hq'
    · exact hacc.1 q hq'
    · rw [List.mem_singleton] at hq'; subst hq'
      obtain ⟨h1, h2⟩ := mem_allWordPairs_iff.mp hp
      exact ⟨h1.trans h2.symm, le_of_eq h1, ⟨L, hc.1⟩⟩
  · exact hacc

private lemma trimmedJoinList_props (c : TauCeti.Oracle.Single.Code) (m L : ℕ) :
    (∀ p ∈ trimmedJoinList c m L,
        p.1.length = p.2.length ∧ p.1.length < L ∧
          ∃ k, candidateHalts c m k p = true) ∧
      sliceMeasureLeTwoPowInv (trimmedJoinList c m L) m = true := by
  induction L with
  | zero =>
    refine ⟨fun _ h ↦ (by dsimp [trimmedJoinList] at h; cases h), ?_⟩
    rw [sliceMeasureLeTwoPowInv_eq_true_iff]; intro X; dsimp [trimmedJoinList]; simp
  | succ L ih =>
    have hinit : joinPairInv c m L (trimmedJoinList c m L) :=
      ⟨fun p hp ↦ ⟨(ih.1 p hp).1, (ih.1 p hp).2.1.le, (ih.1 p hp).2.2⟩, ih.2⟩
    have hfold : ∀ ps : List (List Bool × List Bool), (∀ p ∈ ps, p ∈ allWordPairs L) →
        ∀ acc, joinPairInv c m L acc → joinPairInv c m L (ps.foldl (acceptPair c m L) acc) := by
      intro ps hps; induction ps with
      | nil => intro acc hacc; exact hacc
      | cons p tl ihps =>
        intro acc hacc
        exact ihps (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) _
          (joinPairInv_acceptPair c m L (hps p List.mem_cons_self) hacc)
    have hres := hfold (allWordPairs L) (fun _ h ↦ h) (trimmedJoinList c m L) hinit
    exact ⟨fun p hp ↦ ⟨(hres.1 p hp).1, Nat.lt_succ_of_le (hres.1 p hp).2.1, (hres.1 p hp).2.2⟩,
      hres.2⟩

private lemma foldl_acceptPair_mem (c : TauCeti.Oracle.Single.Code) (m L : ℕ)
    {p₀ : List Bool × List Bool} (hp₀ : p₀ ∈ allWordPairs L)
    (hacc₀ : ∀ acc, joinPairInv c m L acc → p₀ ∈ acceptPair c m L acc p₀)
    {init : List (List Bool × List Bool)} (hinit : joinPairInv c m L init) :
    p₀ ∈ (allWordPairs L).foldl (acceptPair c m L) init := by
  suffices h : ∀ ps : List (List Bool × List Bool),
      (∀ p ∈ ps, p ∈ allWordPairs L) → p₀ ∈ ps →
      ∀ acc, joinPairInv c m L acc → p₀ ∈ ps.foldl (acceptPair c m L) acc from
    h (allWordPairs L) (fun _ h ↦ h) hp₀ init hinit
  intro ps hps hmem; induction ps with
  | nil => simp at hmem
  | cons p tl ih =>
    intro acc hacc
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact (prefix_foldl_step _ (fun a q ↦ by
        dsimp only [acceptPair]; split_ifs
        · exact List.prefix_append _ _
        · exact List.prefix_refl _) _ tl).subset (hacc₀ acc hacc)
    · exact ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) htl _
        (joinPairInv_acceptPair c m L (hps p List.mem_cons_self) hacc)

private lemma trimmedJoinList_measure_le (c : TauCeti.Oracle.Single.Code) (m : ℕ) :
    fairCoinMeasure (⋃ (ρ : List Bool)
      (_ : ∃ L : ℕ, ∃ q ∈ trimmedJoinList c m L, interleaveWord q.1 q.2 = ρ),
      PiNat.wordCylinder ρ) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  let Vstage : ℕ → Set (ℕ → Bool) := fun L ↦
    ⋃ q ∈ trimmedJoinList c m L, PiNat.wordCylinder (interleaveWord q.1 q.2)
  have hVEq : (⋃ (ρ : List Bool)
      (_ : ∃ L : ℕ, ∃ q ∈ trimmedJoinList c m L, interleaveWord q.1 q.2 = ρ),
      PiNat.wordCylinder ρ) = ⋃ L : ℕ, Vstage L := by
    ext Z; simp only [Vstage, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, ⟨L, q, hq, rfl⟩, hZ⟩ ↦ ⟨L, q, hq, hZ⟩,
      fun ⟨L, q, hq, hZ⟩ ↦ ⟨interleaveWord q.1 q.2, ⟨L, q, hq, rfl⟩, hZ⟩⟩
  have hmono : Monotone Vstage := fun L₁ L₂ hle Z hZ ↦ by
    rcases Set.mem_iUnion₂.mp hZ with ⟨q, hq, hZq⟩
    exact Set.mem_iUnion₂.mpr ⟨q, mem_trimmedJoinList_of_le c m hle hq, hZq⟩
  rw [hVEq, hmono.measure_iUnion]
  refine iSup_le fun L ↦ ?_
  let S : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ joinSeq p.1 p.2) ⁻¹' Vstage L
  have hVstageMeas : MeasurableSet (Vstage L) :=
    MeasurableSet.biUnion (List.finite_toSet _).countable fun q _ ↦
      PiNat.measurableSet_wordCylinder _
  have hSmeas : MeasurableSet S :=
    MeasurableSet.preimage hVstageMeas measurePreserving_joinSeq.measurable
  rw [(measurePreserving_joinSeq.measure_preimage hVstageMeas.nullMeasurableSet).symm,
    MeasureTheory.Measure.prod_apply hSmeas]
  have hslice_le : ∀ X : ℕ → Bool, fairCoinMeasure (Prod.mk X ⁻¹' S) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    intro X
    have hpre : Prod.mk X ⁻¹' S =
        ⋃ q ∈ trimmedJoinList c m L,
          ⋃ (_ : X ∈ PiNat.wordCylinder q.1), PiNat.wordCylinder q.2 := by
      ext Y; simp only [S, Vstage, Set.mem_preimage, Set.mem_iUnion, exists_prop]
      exact exists_congr fun q ↦ and_congr_right fun hq ↦
        joinSeq_mem_wordCylinder_interleaveWord ((trimmedJoinList_props c m L).1 q hq).1 X Y
    rw [hpre]
    exact sliceMeasureLeTwoPowInv_eq_true_iff.mp (trimmedJoinList_props c m L).2 X
  calc ∫⁻ X, fairCoinMeasure (Prod.mk X ⁻¹' S) ∂fairCoinMeasure
      ≤ ∫⁻ _X, (2 : ℝ≥0∞)⁻¹ ^ m ∂fairCoinMeasure := MeasureTheory.lintegral_mono hslice_le
    _ = (2 : ℝ≥0∞)⁻¹ ^ m := by simp

/-- **van Lambalgen's Theorem (Direction 1)**: if `joinSeq A B` is Martin-Löf random, then `B` is
Martin-Löf random relative to `A`. -/
theorem IsMartinLofRandom.relativized_of_joinSeq {A B : ℕ → Bool}
    (hAB : IsMartinLofRandom (joinSeq A B)) : IsMartinLofRandomIn A B := by
  by_contra hnot
  obtain ⟨U, hU, hBU⟩ := not_isMartinLofRandomIn_iff.mp hnot
  obtain ⟨R, hR, hUEq⟩ := isUniformCEOpenSeqIn_iff.mp hU.isUniformCEOpenSeqIn
  obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hR
  let Q : ℕ × List Bool → Prop := fun p ↦
    ∃ L : ℕ, ∃ q ∈ trimmedJoinList c p.1 L, interleaveWord q.1 q.2 = p.2
  have hQre : REPred Q := by
    have hrel : PrimrecRel (fun (q : List Bool × List Bool) (x : (ℕ × List Bool) × ℕ) ↦
        interleaveWord q.1 q.2 = x.1.2) :=
      Primrec.eq.comp (primrec₂_interleaveWord.comp
        (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    exact ComputablePred.rePred_exists ((PrimrecRel.exists_mem_list hrel).comp
      ((primrec₂_trimmedJoinList c).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      Primrec.id).computablePred
  let V : ℕ → Set (ℕ → Bool) := fun m ↦ ⋃ (ρ : List Bool) (_ : Q (m, ρ)), PiNat.wordCylinder ρ
  have hVce : IsUniformCEOpenSeq V := isUniformCEOpenSeq_iff.mpr ⟨Q, hQre, fun _ ↦ rfl⟩
  have hmemAB : joinSeq A B ∈ ⋂ m : ℕ, V m := by
    refine Set.mem_iInter.mpr fun m ↦ ?_
    obtain ⟨σ₀, hRσ₀, hBσ₀⟩ := Set.mem_iUnion₂.mp (by rw [← hUEq m]; exact Set.mem_iInter.mp hBU m)
    have hdom : (PaperLib.Oracle.Single.Code.evalHalt (seqOracle A) c
        (Encodable.encode (m, σ₀))).Dom :=
      PaperLib.Oracle.Single.Code.dom_evalHalt_iff.mpr ((hc (m, σ₀)).mp hRσ₀)
    let d := (PaperLib.Oracle.Single.Code.evalHalt (seqOracle A) c
      (Encodable.encode (m, σ₀))).get hdom
    obtain ⟨k, hk⟩ := PaperLib.Oracle.Single.Code.mem_evalHalt_iff.mp (Part.get_mem hdom)
    let L := max k (max d.use σ₀.length)
    let τ := prefixWord A L
    let σ := prefixWord B L
    have hτlen : τ.length = L := length_prefixWord A L
    have hσlen : σ.length = L := length_prefixWord B L
    have hkL := TauCeti.Oracle.Single.Code.evaln_mono (le_max_left k (max d.use σ₀.length)) hk
    have hhalt : candidateHalts c m L (τ, σ) = true := by
      simp only [candidateHalts, List.any_eq_true, List.mem_range, Nat.lt_succ_iff]
      refine ⟨σ₀.length, by rw [hσlen]; exact le_max_of_le_right (le_max_right _ _), ?_⟩
      have hσ₀pref : σ₀ <+: σ :=
        (mem_wordCylinder_iff_isPrefix (le_max_of_le_right (le_max_right _ _))).mp hBσ₀
      rw [← List.prefix_iff_eq_take.mp hσ₀pref]
      exact Option.isSome_iff_exists.mpr
        ⟨d, evaln_prefixAnswers_of_evaln_partAnswers hkL (le_max_of_le_right (le_max_left _ _))⟩
    have hslice : ∀ acc, joinPairInv c m L acc →
        sliceMeasureLeTwoPowInv (acc ++ [(τ, σ)]) m = true := by
      intro acc hacc
      rw [sliceMeasureLeTwoPowInv_eq_true_iff]
      intro X
      by_cases hXτ : X ∈ PiNat.wordCylinder τ
      · have hsub : (⋃ p ∈ acc ++ [(τ, σ)],
            ⋃ (_ : X ∈ PiNat.wordCylinder p.1), PiNat.wordCylinder p.2) ⊆ U m := by
          intro Y hY
          simp only [Set.mem_iUnion, exists_prop, List.mem_append, List.mem_singleton] at hY
          rcases hY with ⟨p, hp_acc | rfl, hXp, hYp⟩
          · obtain ⟨_, hpLen, k', hk'⟩ := hacc.1 p hp_acc
            have hAp : A ∈ PiNat.wordCylinder p.1 := by
              rw [PiNat.mem_wordCylinder_iff]; intro z hz
              have hXpz := PiNat.mem_wordCylinder_iff.mp hXp z hz
              have hXτz := PiNat.mem_wordCylinder_iff.mp hXτ z (hτlen.symm ▸ hz.trans_le hpLen)
              rw [getElem_prefixWord] at hXτz; exact hXτz.symm.trans hXpz
            simp only [candidateHalts, List.any_eq_true, List.mem_range, Nat.lt_succ_iff] at hk'
            obtain ⟨i, _, hev⟩ := hk'
            obtain ⟨dp, hdp⟩ := Option.isSome_iff_exists.mp hev
            have hdomp : (TauCeti.Oracle.Single.Code.eval (seqOracle A) c
                (Encodable.encode (m, p.2.take i))).Dom :=
              PaperLib.Oracle.Single.Code.dom_evalHalt_iff.mp
                (Part.dom_iff_mem.mpr ⟨dp, PaperLib.Oracle.Single.Code.mem_evalHalt_iff.mpr
                  ⟨k', evaln_partAnswers_of_evaln_prefixAnswers hAp hdp⟩⟩)
            rw [hUEq m]
            exact Set.mem_iUnion₂.mpr ⟨p.2.take i, (hc (m, p.2.take i)).mpr hdomp,
              (List.take_prefix i p.2).wordCylinder_subset hYp⟩
          · have hσ₀pref : σ₀ <+: σ :=
              (mem_wordCylinder_iff_isPrefix (le_max_of_le_right (le_max_right _ _))).mp hBσ₀
            rw [hUEq m]
            exact Set.mem_iUnion₂.mpr ⟨σ₀, hRσ₀, hσ₀pref.wordCylinder_subset hYp⟩
        exact (MeasureTheory.measure_mono hsub).trans (hU.measure_le m)
      · have heq : (⋃ p ∈ acc ++ [(τ, σ)],
            ⋃ (_ : X ∈ PiNat.wordCylinder p.1), PiNat.wordCylinder p.2) =
            ⋃ p ∈ acc, ⋃ (_ : X ∈ PiNat.wordCylinder p.1), PiNat.wordCylinder p.2 := by
          ext Y; simp only [Set.mem_iUnion, exists_prop, List.mem_append, List.mem_singleton]
          refine ⟨fun ⟨p, hp, hXp, hYp⟩ ↦ ?_, fun ⟨p, hp, hXp, hYp⟩ ↦ ⟨p, Or.inl hp, hXp, hYp⟩⟩
          rcases hp with hp | rfl
          · exact ⟨p, hp, hXp, hYp⟩
          · exact absurd hXp hXτ
        rw [heq]; exact sliceMeasureLeTwoPowInv_eq_true_iff.mp hacc.2 X
    have hinit : joinPairInv c m L (trimmedJoinList c m L) :=
      ⟨fun p hp ↦ ⟨(trimmedJoinList_props c m L).1 p hp |>.1,
        (trimmedJoinList_props c m L).1 p hp |>.2.1.le,
        (trimmedJoinList_props c m L).1 p hp |>.2.2⟩,
        (trimmedJoinList_props c m L).2⟩
    have hmem_list : (τ, σ) ∈ trimmedJoinList c m (L + 1) := by
      rw [trimmedJoinList]
      refine foldl_acceptPair_mem c m L (mem_allWordPairs_iff.mpr ⟨hτlen, hσlen⟩)
        (fun acc hacc ↦ ?_) hinit
      have hstep : acceptPair c m L acc (τ, σ) = acc ++ [(τ, σ)] := by
        simp [acceptPair, hhalt, hslice acc hacc]
      rw [hstep]; exact List.mem_append_right _ List.mem_cons_self
    dsimp only [V]
    exact Set.mem_iUnion₂.mpr ⟨interleaveWord τ σ, ⟨L + 1, (τ, σ), hmem_list, rfl⟩,
      (joinSeq_mem_wordCylinder_interleaveWord (hτlen.trans hσlen.symm) A B).mpr
        ⟨prefixWord_self_mem_wordCylinder A L, prefixWord_self_mem_wordCylinder B L⟩⟩
  exact (isMartinLofRandom_iff.mp hAB V
    (isMartinLofTest_iff.mpr ⟨hVce, trimmedJoinList_measure_le c⟩)) hmemAB

private def enumStageWords (c : Nat.Partrec.Code) (n : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | s + 1 =>
    let acc := enumStageWords c n s
    let ρ := (Encodable.decode (α := List Bool) s.unpair.2).getD []
    if (c.evaln s.unpair.1 (Encodable.encode (n, ρ))).isSome = true then acc ++ [ρ] else acc

private lemma primrec₂_enumStageWords (c : Nat.Partrec.Code) :
    Primrec₂ (enumStageWords c) := by
  have hρ := Primrec.option_getD_default.comp
    (Primrec.decode (α := List Bool) |>.comp (Primrec.snd.comp Primrec.unpair))
  have hev : PrimrecPred (fun q : ℕ × (ℕ × List (List Bool)) ↦
      (c.evaln q.2.1.unpair.1
        (Encodable.encode
          (q.1, (Encodable.decode (α := List Bool) q.2.1.unpair.2).getD []))).isSome =
        true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))).pair
        (Primrec.const c)).pair
        (Primrec.encode.comp
          (Primrec.fst.pair (hρ.comp (Primrec.fst.comp Primrec.snd)))))))
      (Primrec.const true)
  have hcand : Primrec (fun q : ℕ × (ℕ × List (List Bool)) ↦
      q.2.2 ++ [(Encodable.decode (α := List Bool) q.2.1.unpair.2).getD []]) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (hρ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const []))
  refine Primrec₂.of_eq
    (Primrec.nat_rec (Primrec.const [])
      (Primrec.ite hev hcand (Primrec.snd.comp Primrec.snd)).to₂)
    fun n s ↦ ?_
  induction s with
  | zero => rfl
  | succ s ih => rw [enumStageWords, ← ih]

private lemma mem_enumStageWords_of_le (c : Nat.Partrec.Code) (n : ℕ) {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) {ρ : List Bool} (hρ : ρ ∈ enumStageWords c n s₁) :
    ρ ∈ enumStageWords c n s₂ := by
  have hpre : enumStageWords c n s₁ <+: enumStageWords c n s₂ := by
    induction h with
    | refl => exact List.prefix_refl _
    | @step k _ ih =>
      rw [enumStageWords]; split_ifs
      · exact ih.trans (List.prefix_append _ _)
      · exact ih
  exact hpre.subset hρ

private lemma dom_of_mem_enumStageWords {c : Nat.Partrec.Code} {n s : ℕ} {ρ : List Bool}
    (hρ : ρ ∈ enumStageWords c n s) :
    (c.eval (Encodable.encode (n, ρ))).Dom := by
  induction s with
  | zero => simp [enumStageWords] at hρ
  | succ s ih =>
    rw [enumStageWords] at hρ; split_ifs at hρ with hc
    · rcases List.mem_append.mp hρ with hmem | hmem
      · exact ih hmem
      · rw [List.mem_singleton] at hmem; subst hmem
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc
        exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩
    · exact ih hρ

private lemma exists_mem_enumStageWords_of_dom {c : Nat.Partrec.Code} {n : ℕ} {ρ : List Bool}
    (hdom : (c.eval (Encodable.encode (n, ρ))).Dom) :
    ∃ s : ℕ, ρ ∈ enumStageWords c n s := by
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hy
  have hc : (c.evaln t (Encodable.encode (n, ρ))).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨y, ht⟩
  refine ⟨Nat.pair t (Encodable.encode ρ) + 1, ?_⟩
  simp only [enumStageWords, Nat.unpair_pair, Encodable.encodek, Option.getD_some, hc,
    ↓reduceIte, List.mem_append, List.mem_singleton]
  exact Or.inr trivial

private def sliceSet (W : ℕ → Set (ℕ → Bool)) (k : ℕ) (X : ℕ → Bool) : Set (ℕ → Bool) :=
  {Y : ℕ → Bool | joinSeq X Y ∈ W (2 * k + 2)}

private def finSliceWords (c : Nat.Partrec.Code) (k s : ℕ) (τ : List Bool) : List (List Bool) :=
  ((enumStageWords c (2 * k + 2) s).filter fun ρ ↦ decide (evenWord ρ <+: τ)).map oddWord

private lemma primrec_finSliceWords (c : Nat.Partrec.Code) :
    Primrec (fun q : (ℕ × ℕ) × List Bool ↦ finSliceWords c q.1.1 q.1.2 q.2) := by
  have henum : Primrec (fun q : (ℕ × ℕ) × List Bool ↦
      enumStageWords c (2 * q.1.1 + 2) q.1.2) :=
    (primrec₂_enumStageWords c).comp
      (Primrec.nat_add.comp (Primrec.nat_double.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.const 2))
      (Primrec.snd.comp Primrec.fst)
  have hrel : PrimrecRel (fun (ρ : List Bool) (τ : List Bool) ↦ evenWord ρ <+: τ) :=
    List.primrecRel_isPrefix.comp (primrec_evenWord.comp Primrec.fst) Primrec.snd
  have hfilt : Primrec (fun q : (ℕ × ℕ) × List Bool ↦
      (enumStageWords c (2 * q.1.1 + 2) q.1.2).filter fun ρ ↦ decide (evenWord ρ <+: q.2)) :=
    (hrel.listFilter.comp henum Primrec.snd).of_eq fun _ ↦
      List.filter_congr fun _ _ ↦ by simp
  exact Primrec.list_map hfilt (primrec_oddWord.comp Primrec.snd).to₂

private lemma sliceSet_eq_iSup_measure {W : ℕ → Set (ℕ → Bool)}
    {R : ℕ × List Bool → Prop} {c : Nat.Partrec.Code}
    (hWEq : ∀ n : ℕ, W n = ⋃ (ρ : List Bool) (_ : R (n, ρ)), PiNat.wordCylinder ρ)
    (hc : ∀ n ρ, R (n, ρ) ↔ (c.eval (Encodable.encode (n, ρ))).Dom)
    (k : ℕ) (X : ℕ → Bool) :
    fairCoinMeasure (sliceSet W k X) =
      ⨆ s : ℕ, fairCoinMeasure
        (⋃ ρ ∈ enumStageWords c (2 * k + 2) s,
          ⋃ (_ : X ∈ PiNat.wordCylinder (evenWord ρ)), PiNat.wordCylinder (oddWord ρ)) := by
  have hset : sliceSet W k X =
      ⋃ s : ℕ, ⋃ ρ ∈ enumStageWords c (2 * k + 2) s,
        ⋃ (_ : X ∈ PiNat.wordCylinder (evenWord ρ)), PiNat.wordCylinder (oddWord ρ) := by
    ext Y
    simp only [sliceSet, Set.mem_ofPred_eq, hWEq (2 * k + 2), Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ρ, hRρ, hXY⟩
      obtain ⟨s, hs⟩ := exists_mem_enumStageWords_of_dom ((hc (2 * k + 2) ρ).mp hRρ)
      have hpre : (X, Y) ∈ (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ joinSeq p.1 p.2) ⁻¹'
          PiNat.wordCylinder ρ := hXY
      rw [preimage_joinSeq_wordCylinder, Set.mem_prod] at hpre
      exact ⟨s, ρ, hs, hpre.1, hpre.2⟩
    · rintro ⟨_, ρ, hs, hX, hY⟩
      have hpre : (X, Y) ∈ PiNat.wordCylinder (evenWord ρ) ×ˢ PiNat.wordCylinder (oddWord ρ) :=
        ⟨hX, hY⟩
      rw [← preimage_joinSeq_wordCylinder] at hpre
      exact ⟨ρ, (hc (2 * k + 2) ρ).mpr (dom_of_mem_enumStageWords hs), hpre⟩
  have hmono : Monotone (fun s : ℕ ↦ ⋃ ρ ∈ enumStageWords c (2 * k + 2) s,
      ⋃ (_ : X ∈ PiNat.wordCylinder (evenWord ρ)), PiNat.wordCylinder (oddWord ρ)) := by
    intro s₁ s₂ hsle Y hY
    rcases Set.mem_iUnion₂.mp hY with ⟨ρ, hρ, hYρ⟩
    exact Set.mem_iUnion₂.mpr ⟨ρ, mem_enumStageWords_of_le c _ hsle hρ, hYρ⟩
  rw [hset, hmono.measure_iUnion]

private lemma sliceStage_eq_finSliceWords (c : Nat.Partrec.Code) (k s : ℕ) {τ : List Bool}
    (hτ : maxLenList ((enumStageWords c (2 * k + 2) s).map evenWord) ≤ τ.length)
    {X : ℕ → Bool} (hXτ : X ∈ PiNat.wordCylinder τ) :
    (⋃ ρ ∈ enumStageWords c (2 * k + 2) s,
        ⋃ (_ : X ∈ PiNat.wordCylinder (evenWord ρ)), PiNat.wordCylinder (oddWord ρ)) =
      ⋃ σ ∈ finSliceWords c k s τ, PiNat.wordCylinder σ := by
  ext Y
  simp only [finSliceWords, Set.mem_iUnion, exists_prop, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  refine ⟨fun ⟨ρ, hρ, hX, hY⟩ ↦ ⟨oddWord ρ, ⟨ρ, ⟨hρ, ?_⟩, rfl⟩, hY⟩,
    fun ⟨_, ⟨ρ, ⟨hρ, hpref⟩, rfl⟩, hY⟩ ↦ ⟨ρ, hρ, hpref.wordCylinder_subset hXτ, hY⟩⟩
  have hlen : (evenWord ρ).length ≤ τ.length :=
    (length_le_maxLenList (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)).trans hτ
  rw [← mem_wordCylinder_iff_prefixWord.mp hXτ]
  exact (mem_wordCylinder_iff_isPrefix hlen).mp hX

private lemma fairCoinMeasure_lt_sliceSet_le {W : ℕ → Set (ℕ → Bool)} (hW : IsMartinLofTest W)
    (k : ℕ) :
    fairCoinMeasure {X : ℕ → Bool | (2 : ℝ≥0∞)⁻¹ ^ k < fairCoinMeasure (sliceSet W k X)} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  let S : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ joinSeq p.1 p.2) ⁻¹' W (2 * k + 2)
  have hSmeas : MeasurableSet S :=
    MeasurableSet.preimage (hW.measurableSet (2 * k + 2)) measurePreserving_joinSeq.measurable
  have hfmeas : Measurable (fun X : ℕ → Bool ↦ fairCoinMeasure (sliceSet W k X)) :=
    measurable_measure_prodMk_left hSmeas
  have hmarkov : (2 : ℝ≥0∞)⁻¹ ^ k *
      fairCoinMeasure {X : ℕ → Bool | (2 : ℝ≥0∞)⁻¹ ^ k < fairCoinMeasure (sliceSet W k X)} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 2) := by
    calc (2 : ℝ≥0∞)⁻¹ ^ k *
          fairCoinMeasure {X : ℕ → Bool | (2 : ℝ≥0∞)⁻¹ ^ k < fairCoinMeasure (sliceSet W k X)}
        ≤ (2 : ℝ≥0∞)⁻¹ ^ k *
            fairCoinMeasure {X : ℕ → Bool | (2 : ℝ≥0∞)⁻¹ ^ k ≤ fairCoinMeasure (sliceSet W k X)} :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.measure_mono fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h))
            (zero_le : (0 : ℝ≥0∞) ≤ _)
      _ ≤ ∫⁻ X, fairCoinMeasure (sliceSet W k X) ∂fairCoinMeasure :=
          MeasureTheory.mul_meas_ge_le_lintegral₀ hfmeas.aemeasurable _
      _ = (fairCoinMeasure.prod fairCoinMeasure) S :=
          (MeasureTheory.Measure.prod_apply hSmeas).symm
      _ = fairCoinMeasure (W (2 * k + 2)) :=
          measurePreserving_joinSeq.measure_preimage
            (hW.measurableSet (2 * k + 2)).nullMeasurableSet
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 2) := hW.measure_le (2 * k + 2)
  have hk0 : (2 : ℝ≥0∞)⁻¹ ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hktop : (2 : ℝ≥0∞)⁻¹ ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hle_k2 : fairCoinMeasure
      {X : ℕ → Bool | (2 : ℝ≥0∞)⁻¹ ^ k < fairCoinMeasure (sliceSet W k X)} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (k + 2) := by
    rw [← ENNReal.mul_le_mul_iff_right hk0 hktop]
    refine hmarkov.trans_eq ?_; rw [← pow_add]; congr 1; omega
  exact hle_k2.trans (pow_le_pow_of_le_one (zero_le : (0 : ℝ≥0∞) ≤ _) (by norm_num) (by omega))

private lemma seqOracle_eq_coe (A : ℕ → Bool) :
    seqOracle A = ((fun n : ℕ ↦ (bif A n then 1 else 0 : ℕ) : ℕ → ℕ) : ℕ →. ℕ) := by
  ext n y; simp

private lemma tsum_two_inv_pow_eq_two' : (∑' r : ℕ, (2 : ℝ≥0∞)⁻¹ ^ r) = 2 := by
  rw [ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by norm_num) (ENNReal.inv_two_add_inv_two.symm)
  rw [hsub, inv_inv]

private lemma exists_tailSliceTest {W : ℕ → Set (ℕ → Bool)} (hW : IsMartinLofTest W) :
    ∃ U : ℕ → Set (ℕ → Bool), IsMartinLofTest U ∧
      ∀ m : ℕ, U m = ⋃ k ≥ m + 1,
        {X : ℕ → Bool | (2 : ℝ≥0∞)⁻¹ ^ k < fairCoinMeasure (sliceSet W k X)} := by
  obtain ⟨R, hR, hWEq⟩ := isUniformCEOpenSeq_iff.mp hW.isUniformCEOpenSeq
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  have hcDom : ∀ n ρ, R (n, ρ) ↔ (c.eval (Encodable.encode (n, ρ))).Dom := fun n ρ ↦ by
    have ha := congr_fun hc (Encodable.encode (n, ρ))
    simp only [Encodable.encodek] at ha; rw [ha, Part.dom_iff_mem]; simp
  let U : ℕ → Set (ℕ → Bool) := fun m ↦
    ⋃ k ≥ m + 1, {X : ℕ → Bool | (2 : ℝ≥0∞)⁻¹ ^ k < fairCoinMeasure (sliceSet W k X)}
  have hUce : IsUniformCEOpenSeq U := by
    let P (mτ : ℕ × List Bool) (n : ℕ) : Prop :=
      let k := mτ.1 + 1 + n.unpair.1
      let s := n.unpair.2
      maxLenList ((enumStageWords c (2 * k + 2) s).map evenWord) ≤ mτ.2.length ∧
        finCylinderMeasureLeTwoPowInv (finSliceWords c k s mτ.2) k = false
    have hk : Primrec (fun q : (ℕ × List Bool) × ℕ ↦ q.1.1 + 1 + q.2.unpair.1) :=
      Primrec.nat_add.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have hs : Primrec (fun q : (ℕ × List Bool) × ℕ ↦ q.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hlen : PrimrecPred (fun q : (ℕ × List Bool) × ℕ ↦
        maxLenList ((enumStageWords c (2 * (q.1.1 + 1 + q.2.unpair.1) + 2) q.2.unpair.2).map
          evenWord) ≤ q.1.2.length) :=
      Primrec.nat_le.comp
        (primrec_maxLenList.comp (Primrec.list_map
          ((primrec₂_enumStageWords c).comp
            (Primrec.nat_add.comp (Primrec.nat_double.comp hk) (Primrec.const 2)) hs)
          (primrec_evenWord.comp Primrec.snd).to₂))
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
    have hmeas : PrimrecPred (fun q : (ℕ × List Bool) × ℕ ↦
        finCylinderMeasureLeTwoPowInv
          (finSliceWords c (q.1.1 + 1 + q.2.unpair.1) q.2.unpair.2 q.1.2)
          (q.1.1 + 1 + q.2.unpair.1) = false) :=
      Primrec.eq.comp
        (primrec_finCylinderMeasureLeTwoPowInv.comp
          ((primrec_finSliceWords c).comp ((hk.pair hs).pair (Primrec.snd.comp Primrec.fst))) hk)
        (Primrec.const false)
    refine isUniformCEOpenSeq_iff.mpr
      ⟨_, ComputablePred.rePred_exists (p := P) (hlen.and hmeas).computablePred, fun m ↦ ?_⟩
    ext X; simp only [U, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨k, hk_ge, hk_lt⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
      rw [sliceSet_eq_iSup_measure hWEq hcDom (m + 1 + r) X, lt_iSup_iff] at hk_lt
      obtain ⟨s, hs⟩ := hk_lt
      let N := maxLenList ((enumStageWords c (2 * (m + 1 + r) + 2) s).map evenWord)
      let τ := prefixWord X N
      have hτlen : τ.length = N := length_prefixWord X N
      rw [sliceStage_eq_finSliceWords c (m + 1 + r) s hτlen.ge
        (prefixWord_self_mem_wordCylinder X N)] at hs
      have hfalse : finCylinderMeasureLeTwoPowInv
          (finSliceWords c (m + 1 + r) s τ) (m + 1 + r) = false := by
        by_contra hnotf
        exact (not_le_of_gt hs)
          (finCylinderMeasureLeTwoPowInv_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hnotf))
      refine ⟨τ, ⟨Nat.pair r s, ?_⟩, prefixWord_self_mem_wordCylinder X N⟩
      simpa [N, hτlen] using hfalse
    · rintro ⟨τ, ⟨n, hlen, hfalse⟩, hXτ⟩
      refine ⟨m + 1 + n.unpair.1, by omega, ?_⟩
      rw [sliceSet_eq_iSup_measure hWEq hcDom (m + 1 + n.unpair.1) X, lt_iSup_iff]
      refine ⟨n.unpair.2, ?_⟩
      rw [sliceStage_eq_finSliceWords c (m + 1 + n.unpair.1) n.unpair.2 hlen hXτ]
      by_contra hle; rw [not_lt] at hle
      have htrue := finCylinderMeasureLeTwoPowInv_eq_true_iff.mpr hle
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  have hUmeas : ∀ m : ℕ, fairCoinMeasure (U m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := fun m ↦ by
    have hUeq : U m = ⋃ r : ℕ,
        {X : ℕ → Bool | (2 : ℝ≥0∞)⁻¹ ^ (m + 1 + r) <
          fairCoinMeasure (sliceSet W (m + 1 + r) X)} := by
      ext X; simp only [U, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
      exact ⟨fun ⟨k, hk, hX⟩ ↦ let ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk; ⟨r, hr ▸ hX⟩,
        fun ⟨r, hX⟩ ↦ ⟨m + 1 + r, by omega, hX⟩⟩
    rw [hUeq]
    calc fairCoinMeasure (⋃ r : ℕ,
          {X : ℕ → Bool | (2 : ℝ≥0∞)⁻¹ ^ (m + 1 + r) <
            fairCoinMeasure (sliceSet W (m + 1 + r) X)})
        ≤ ∑' r : ℕ, fairCoinMeasure
            {X : ℕ → Bool | (2 : ℝ≥0∞)⁻¹ ^ (m + 1 + r) <
              fairCoinMeasure (sliceSet W (m + 1 + r) X)} :=
          MeasureTheory.measure_iUnion_le _
      _ ≤ ∑' r : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + 1 + r + 1) :=
          tsum_le_tsum fun r ↦ fairCoinMeasure_lt_sliceSet_le hW (m + 1 + r)
      _ = ((2 : ℝ≥0∞)⁻¹ ^ (m + 1) * (2 : ℝ≥0∞)⁻¹) * ∑' r : ℕ, (2 : ℝ≥0∞)⁻¹ ^ r := by
          rw [← ENNReal.tsum_mul_left]; congr 1; ext r; ring
      _ = (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := by
          rw [tsum_two_inv_pow_eq_two', mul_assoc,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
          pow_le_pow_of_le_one (zero_le : (0 : ℝ≥0∞) ≤ _) (by norm_num) (Nat.le_succ m)
  exact ⟨U, isMartinLofTest_iff.mpr ⟨hUce, hUmeas⟩, fun _ ↦ rfl⟩

private lemma isUniformCEOpenSeqIn_slice {W : ℕ → Set (ℕ → Bool)}
    (hWce : IsUniformCEOpenSeq W) (A : ℕ → Bool) (m₀ : ℕ) :
    IsUniformCEOpenSeqIn A (fun r ↦ sliceSet W (m₀ + 1 + r) A) := by
  obtain ⟨R, hR, hWEq⟩ := isUniformCEOpenSeq_iff.mp hWce
  let decW : ℕ → List Bool := fun n ↦ (Encodable.decode (α := List Bool) n).getD []
  have hdecW : Primrec decW := Primrec.option_getD_default.comp Primrec.decode
  obtain ⟨eqb, heqb, heqb_iff⟩ :=
    ComputablePred.computable_iff.mp (Primrec.eq (α := List Bool)).computablePred
  let P (p : ℕ × List Bool) (n : ℕ) : Prop :=
    R (2 * (m₀ + 1 + p.1) + 2, decW n) ∧
      A ∈ PiNat.wordCylinder (evenWord (decW n)) ∧ oddWord (decW n) = p.2
  have harg1 : Computable (fun q : (ℕ × List Bool) × ℕ ↦
      (2 * (m₀ + 1 + q.1.1) + 2, decW q.2)) :=
    ((Primrec.nat_add.comp (Primrec.nat_double.comp
      (Primrec.nat_add.comp (Primrec.const (m₀ + 1)) (Primrec.fst.comp Primrec.fst)))
      (Primrec.const 2)).pair (hdecW.comp Primrec.snd)).to_comp
  have hP₁ : REPredIn {seqOracle A}
      (fun q : (ℕ × List Bool) × ℕ ↦ R (2 * (m₀ + 1 + q.1.1) + 2, decW q.2)) :=
    PaperLib.Computability.REPred.rePredIn (hR.comp harg1)
  have hP₂ : REPredIn {seqOracle A}
      (fun q : (ℕ × List Bool) × ℕ ↦ A ∈ PiNat.wordCylinder (evenWord (decW q.2))) := by
    have hev : Computable (fun q : (ℕ × List Bool) × ℕ ↦ evenWord (decW q.2)) :=
      (primrec_evenWord.comp (hdecW.comp Primrec.snd)).to_comp
    have hpref : ComputableIn {seqOracle A}
        (fun q : (ℕ × List Bool) × ℕ ↦ prefixWord A (evenWord (decW q.2)).length) :=
      (computableIn_prefixWord (computableIn_self A)).comp
        (Primrec.list_length.computableIn.comp hev.computableIn)
    have hpred : ComputablePredIn {seqOracle A}
        (fun q : (ℕ × List Bool) × ℕ ↦
          prefixWord A (evenWord (decW q.2)).length = evenWord (decW q.2)) :=
      computablePredIn_iff.mpr ⟨_, heqb.computableIn.comp (hpref.pair hev.computableIn),
        fun q ↦ iff_of_eq (congr_fun heqb_iff
          (prefixWord A (evenWord (decW q.2)).length, evenWord (decW q.2)))⟩
    exact hpred.rePredIn.of_eq fun _ ↦ mem_wordCylinder_iff_prefixWord.symm
  have hP₃ : REPredIn {seqOracle A}
      (fun q : (ℕ × List Bool) × ℕ ↦ oddWord (decW q.2) = q.1.2) :=
    (PaperLib.Computability.ComputablePred.computablePredIn
      (((Primrec.eq (α := List Bool)).comp (primrec_oddWord.comp (hdecW.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)).computablePred)).rePredIn
  have hPand : REPredIn {seqOracle A} (fun q : (ℕ × List Bool) × ℕ ↦ P q.1 q.2) :=
    hP₁.and (hP₂.and hP₃)
  have hPex : REPredIn {seqOracle A} (fun p : ℕ × List Bool ↦ ∃ n, P p n) := by
    rw [seqOracle_eq_coe A] at hPand ⊢; exact hPand.exists_nat
  refine isUniformCEOpenSeqIn_iff.mpr ⟨fun p ↦ ∃ n, P p n, hPex, fun r ↦ ?_⟩
  ext Y
  simp only [sliceSet, Set.mem_ofPred_eq, hWEq (2 * (m₀ + 1 + r) + 2),
    Set.mem_iUnion, exists_prop, P]
  constructor
  · rintro ⟨ρ, hRρ, hXY⟩
    have hpre : (A, Y) ∈ (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ joinSeq p.1 p.2) ⁻¹'
        PiNat.wordCylinder ρ := hXY
    rw [preimage_joinSeq_wordCylinder, Set.mem_prod] at hpre
    refine ⟨oddWord ρ, ⟨Encodable.encode ρ, ?_⟩, hpre.2⟩
    have hdec : decW (Encodable.encode ρ) = ρ := by simp [decW]
    rw [hdec]; exact ⟨hRρ, hpre.1, rfl⟩
  · rintro ⟨σ, ⟨n, hRn, hAn, rfl⟩, hYn⟩
    have hpre : (A, Y) ∈
        PiNat.wordCylinder (evenWord (decW n)) ×ˢ PiNat.wordCylinder (oddWord (decW n)) :=
      ⟨hAn, hYn⟩
    rw [← preimage_joinSeq_wordCylinder] at hpre
    exact ⟨decW n, hRn, hpre⟩

/-- **van Lambalgen's Theorem (Direction 2)**: if `A` is Martin-Löf random and `B` is Martin-Löf
random relative to `A`, then `joinSeq A B` is Martin-Löf random. -/
theorem IsMartinLofRandom.joinSeq {A B : ℕ → Bool}
    (hA : IsMartinLofRandom A) (hBA : IsMartinLofRandomIn A B) :
    IsMartinLofRandom (joinSeq A B) := by
  by_contra hnot
  obtain ⟨W, hW, hABW⟩ := not_isMartinLofRandom_iff.mp hnot
  obtain ⟨U, hU, hUEq⟩ := exists_tailSliceTest hW
  have hAU : ∃ m₀ : ℕ, A ∉ U m₀ := by
    by_contra hall; push Not at hall
    exact (isMartinLofRandom_iff.mp hA U hU) (Set.mem_iInter.mpr hall)
  obtain ⟨m₀, hm₀⟩ := hAU
  let V : ℕ → Set (ℕ → Bool) := fun r ↦ sliceSet W (m₀ + 1 + r) A
  have hVmeas : ∀ r : ℕ, fairCoinMeasure (V r) ≤ (2 : ℝ≥0∞)⁻¹ ^ r := fun r ↦ by
    have hnot_lt : ¬ ((2 : ℝ≥0∞)⁻¹ ^ (m₀ + 1 + r) < fairCoinMeasure (V r)) := fun hlt ↦
      hm₀ (by rw [hUEq m₀]; exact Set.mem_iUnion₂.mpr ⟨m₀ + 1 + r, by omega, hlt⟩)
    exact (not_lt.mp hnot_lt).trans
      (pow_le_pow_of_le_one (zero_le : (0 : ℝ≥0∞) ≤ _) (by norm_num) (by omega))
  have hBV : B ∈ ⋂ r : ℕ, V r :=
    Set.mem_iInter.mpr fun r ↦ Set.mem_iInter.mp hABW (2 * (m₀ + 1 + r) + 2)
  exact (isMartinLofRandomIn_iff.mp hBA V
    (isMartinLofTestIn_iff.mpr ⟨isUniformCEOpenSeqIn_slice hW.isUniformCEOpenSeq A m₀, hVmeas⟩))
    hBV

/-- **van Lambalgen's Theorem**: `joinSeq A B` is Martin-Löf random if and only if `A` is
Martin-Löf random and `B` is Martin-Löf random relative to `A`. -/
theorem van_lambalgen_iff {A B : ℕ → Bool} :
    IsMartinLofRandom (joinSeq A B) ↔ IsMartinLofRandom A ∧ IsMartinLofRandomIn A B :=
  ⟨fun hAB ↦ ⟨IsMartinLofRandom.of_joinSeq_left hAB, IsMartinLofRandom.relativized_of_joinSeq hAB⟩,
    fun ⟨hA, hBA⟩ ↦ IsMartinLofRandom.joinSeq hA hBA⟩

/-- **Relativized Symmetry (van Lambalgen Swap)**: if `A` is Martin-Löf random and `B` is
Martin-Löf random relative to `A`, then `A` is Martin-Löf random relative to `B`. -/
theorem IsMartinLofRandom.relativized_swap {A B : ℕ → Bool}
    (hA : IsMartinLofRandom A) (hBA : IsMartinLofRandomIn A B) :
    IsMartinLofRandomIn B A :=
  IsMartinLofRandom.relativized_of_joinSeq
    (isMartinLofRandom_joinSeq_comm.mp (IsMartinLofRandom.joinSeq hA hBA))

/-- If `joinSeq A B` is Martin-Löf random, then `A` is Martin-Löf random relative to `B`. -/
theorem IsMartinLofRandom.relativized_left_of_joinSeq {A B : ℕ → Bool}
    (hAB : IsMartinLofRandom (PaperLib.Computability.joinSeq A B)) : IsMartinLofRandomIn B A :=
  IsMartinLofRandom.relativized_of_joinSeq (isMartinLofRandom_joinSeq_comm.mp hAB)

/-- Symmetric form of van Lambalgen's theorem: `joinSeq A B` is Martin-Löf random if and only if
`B` is Martin-Löf random and `A` is Martin-Löf random relative to `B`. -/
theorem van_lambalgen_symm_iff {A B : ℕ → Bool} :
    IsMartinLofRandom (joinSeq A B) ↔ IsMartinLofRandom B ∧ IsMartinLofRandomIn B A :=
  isMartinLofRandom_joinSeq_comm.trans van_lambalgen_iff

/-- For any computable set `Z : Set ℕ` that is both infinite and coinfinite,
`generalizedJoin Z A B` is Martin-Löf random if and only if `joinSeq A B` is Martin-Löf
random. -/
theorem isMartinLofRandom_generalizedJoin_iff {Z : Set ℕ} (hZ : ComputablePred (· ∈ Z))
    (hZinf : Z.Infinite) (hZcinf : Zᶜ.Infinite) (A B : ℕ → Bool) :
    IsMartinLofRandom (generalizedJoin Z A B) ↔ IsMartinLofRandom (joinSeq A B) := by
  obtain ⟨b, hb, hZb⟩ := ComputablePred.computable_iff.mp hZ
  let π : ℕ → ℕ := fun n ↦
    if n % 2 = 0 then Nat.nth (· ∈ Zᶜ) (n / 2) else Nat.nth (· ∈ Z) (n / 2)
  have hπComp : Computable π := by
    have hmod : Computable (fun n : ℕ ↦ decide (n % 2 = 0)) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)).decide.to_comp
    have hdiv : Computable (fun n : ℕ ↦ n / 2) :=
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
    refine (Computable.cond hmod
      ((hZcinf.computablePred_iff_computable_nth.mp hZ.not).comp hdiv)
      ((hZinf.computablePred_iff_computable_nth.mp hZ).comp hdiv)).of_eq fun n ↦ ?_
    by_cases hn : n % 2 = 0 <;> simp [π, hn]
  have hπInj : Function.Injective π := by
    have hcross : ∀ a b, Nat.nth (· ∈ Zᶜ) a ≠ Nat.nth (· ∈ Z) b := fun a b h ↦ by
      have hmemZ : Nat.nth (· ∈ Z) b ∈ Z := Nat.nth_mem_of_infinite hZinf b
      rw [← h] at hmemZ; exact absurd hmemZ (Nat.nth_mem_of_infinite hZcinf a)
    intro m n hmn
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m <;> obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hm : (2 * j) % 2 = 0 ∧ (2 * k) % 2 = 0 := ⟨by omega, by omega⟩
      simp only [π, hm.1, ↓reduceIte, hm.2,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hmn
      rw [(Nat.nth_strictMono hZcinf).injective hmn]
    · have hm : (2 * j) % 2 = 0 ∧ (2 * k + 1) % 2 ≠ 0 ∧ (2 * j) / 2 = j ∧
          (2 * k + 1) / 2 = k := ⟨by omega, by omega, by omega, by omega⟩
      simp only [π, hm.1, ↓reduceIte, hm.2.1, hm.2.2.1, hm.2.2.2] at hmn
      exact absurd hmn (hcross j k)
    · have hm : (2 * j + 1) % 2 ≠ 0 ∧ (2 * k) % 2 = 0 ∧ (2 * j + 1) / 2 = j ∧
          (2 * k) / 2 = k := ⟨by omega, by omega, by omega, by omega⟩
      simp only [π, hm.1, ↓reduceIte, hm.2.1, hm.2.2.1, hm.2.2.2] at hmn
      exact absurd hmn.symm (hcross k j)
    · have hm : (2 * j + 1) % 2 ≠ 0 ∧ (2 * k + 1) % 2 ≠ 0 ∧ (2 * j + 1) / 2 = j ∧
          (2 * k + 1) / 2 = k := ⟨by omega, by omega, by omega, by omega⟩
      simp only [π, hm.1, ↓reduceIte, hm.2.1, hm.2.2.1, hm.2.2.2] at hmn
      rw [(Nat.nth_strictMono hZinf).injective hmn]
  have hcomp1 : (generalizedJoin Z A B) ∘ π = joinSeq A B := by
    ext n; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hmod : (2 * k) % 2 = 0 := by omega
      have hmem : Nat.nth (· ∈ Zᶜ) k ∈ Zᶜ := Nat.nth_mem_of_infinite hZcinf k
      simp only [Function.comp_apply, π, hmod, ↓reduceIte,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        generalizedJoin_of_notMem hmem, rankInSet_nth hZcinf, joinSeq_two_mul]
    · have hm : (2 * k + 1) % 2 ≠ 0 ∧ (2 * k + 1) / 2 = k := ⟨by omega, by omega⟩
      simp only [Function.comp_apply, π, hm.1, ↓reduceIte, hm.2,
        generalizedJoin_nth_mem hZinf, joinSeq_two_mul_add_one]
  let πInv : ℕ → ℕ := fun m ↦ if b m then 2 * rankInSet Z m + 1 else 2 * rankInSet Zᶜ m
  have hπInvComp : Computable πInv := by
    refine (Computable.cond hb
      (Primrec.nat_double_succ.to_comp.comp (ComputablePred.computable_rankInSet hZ))
      (Primrec.nat_double.to_comp.comp
        (ComputablePred.computable_rankInSet (Z := Zᶜ) hZ.not))).of_eq fun m ↦ ?_
    by_cases hbm : b m = true <;> simp [πInv, hbm]
  have hπInv_right : ∀ m : ℕ, π (πInv m) = m := fun m ↦ by
    by_cases hm : m ∈ Z
    · have hbm : b m = true := (iff_of_eq (congr_fun hZb m)).mp hm
      have hdiv : (2 * rankInSet Z m + 1) % 2 ≠ 0 ∧ (2 * rankInSet Z m + 1) / 2 = rankInSet Z m :=
        ⟨by omega, by omega⟩
      simp only [πInv, hbm, ↓reduceIte, π, hdiv.1, hdiv.2]
      exact nth_rankInSet_of_mem hm
    · have hbm : b m = false := Bool.eq_false_iff.mpr (mt (iff_of_eq (congr_fun hZb m)).mpr hm)
      have hmod : (2 * rankInSet Zᶜ m) % 2 = 0 := by omega
      simp only [πInv, hbm, Bool.false_eq_true, ↓reduceIte, π, hmod,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact nth_rankInSet_of_mem (Z := Zᶜ) hm
  have hcomp2 : (joinSeq A B) ∘ πInv = generalizedJoin Z A B := by
    ext m; rw [Function.comp_apply, ← hcomp1, Function.comp_apply, hπInv_right m]
  refine ⟨fun h ↦ hcomp1 ▸ IsMartinLofRandom.comp_injective h hπComp hπInj,
    fun h ↦ hcomp2 ▸
      IsMartinLofRandom.comp_injective h hπInvComp (Function.LeftInverse.injective hπInv_right)⟩

/-- van Lambalgen's theorem for generalized joins along any computable infinite and coinfinite
set `Z : Set ℕ`. -/
theorem van_lambalgen_generalizedJoin_iff {Z : Set ℕ} (hZ : ComputablePred (· ∈ Z))
    (hZinf : Z.Infinite) (hZcinf : Zᶜ.Infinite) (A B : ℕ → Bool) :
    IsMartinLofRandom (generalizedJoin Z A B) ↔ IsMartinLofRandom A ∧ IsMartinLofRandomIn A B :=
  (isMartinLofRandom_generalizedJoin_iff hZ hZinf hZcinf A B).trans van_lambalgen_iff

/-- Non-vacuity witness: there exist sequences `A, B : ℕ → Bool` whose parity join `joinSeq A B` is
Martin-Löf random. -/
theorem exists_isMartinLofRandom_joinSeq :
    ∃ A B : ℕ → Bool, IsMartinLofRandom (joinSeq A B) := by
  obtain ⟨A, hA⟩ := exists_isMartinLofRandom
  obtain ⟨B, hBA⟩ := exists_isMartinLofRandomIn A
  exact ⟨A, B, IsMartinLofRandom.joinSeq hA hBA⟩

/-- Non-tautology witness: for every sequence `A : ℕ → Bool`, `joinSeq A A` is never Martin-Löf
random. -/
theorem not_isMartinLofRandom_joinSeq_self (A : ℕ → Bool) :
    ¬ IsMartinLofRandom (joinSeq A A) := by
  rw [van_lambalgen_iff]
  exact fun ⟨_, hAA⟩ ↦ not_isMartinLofRandomIn_self A hAA

end VanLambalgenTheorem

end PaperLib.Computability
