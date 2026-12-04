module

public import PaperLib.Combinatorics.Enumerative.Delannoy
public import PaperLib.Combinatorics.Enumerative.Narayana
public import Mathlib.Combinatorics.Enumerative.Schroder

import PaperLib.Combinatorics.Analytic.LagrangeInversion
import PaperLib.Combinatorics.Enumerative.WeightedDelannoy.Asymptotics
import PaperLib.Combinatorics.Enumerative.WeightedDelannoy.GeneratingSeries
import Mathlib.RingTheory.PowerSeries.Schroder

/-!
# Royal Paths, Refined Schröder Numbers, and Large Schröder Asymptotics

This module develops the lattice-path and generating-function theory of royal paths, refined
Schröder numbers, and large Schröder numbers.

## Main definitions

- `PaperLib.Combinatorics.royalPaths`: royal `n`-paths staying weakly below `y = x`.
- `PaperLib.Combinatorics.royalReturnCount`: number of returns of a path to the diagonal.
- `PaperLib.Combinatorics.refinedSchroder`: refined Schröder number `S_n(k)`.

## Main results

- `PaperLib.Combinatorics.royalPaths_def`, `PaperLib.Combinatorics.mem_royalPaths`,
  `PaperLib.Combinatorics.royalPaths_zero`, `PaperLib.Combinatorics.card_royalPaths_zero`,
  `PaperLib.Combinatorics.royalReturnCount_def`, `PaperLib.Combinatorics.royalReturnCount_nil`,
  `PaperLib.Combinatorics.refinedSchroder_def`, `PaperLib.Combinatorics.refinedSchroder_zero_zero`,
  `PaperLib.Combinatorics.refinedSchroder_zero_of_ne`,
  `PaperLib.Combinatorics.refinedSchroder_of_pos_zero`,
  `PaperLib.Combinatorics.refinedSchroder_eq_zero_of_lt`,
  `PaperLib.Combinatorics.refinedSchroder_self`.
- `PaperLib.Combinatorics.refinedSchroder_rec`,
  `PaperLib.Combinatorics.sum_refinedSchroder_eq_card_royalPaths`,
  `PaperLib.Combinatorics.card_royalPaths_eq_largeSchroder`,
  `PaperLib.Combinatorics.sum_refinedSchroder_eq_largeSchroder`,
  `PaperLib.Combinatorics.mul_refinedSchroder_eq`, `PaperLib.Combinatorics.refinedSchroder_eq`,
  `PaperLib.Combinatorics.refinedSchroder_table_le_six`.
- `PaperLib.Nat.largeSchroder_rec_ge_two`, `PaperLib.Nat.largeSchroder_eq_sum_narayana`,
  `PaperLib.Nat.mul_largeSchroder_eq_sum_choose`,
  `PaperLib.Nat.two_mul_succ_mul_largeSchroder_eq`, `PaperLib.Nat.largeSchroder_isEquivalent`,
  `PaperLib.Nat.largeSchroder_table_le_six`.

## References

- C. Banderier and S. Schwer, *Why Delannoy numbers?*, J. Statist. Plann. Inference (2005),
  DOI `10.1016/j.jspi.2005.02.004`.
- J. Bonin, L. Shapiro, and R. Simion, *Some q-analogues of the Schröder numbers arising from
  combinatorial statistics on lattice paths*, J. Statist. Plann. Inference (1993),
  DOI `10.1016/0378-3758(93)90032-2`.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  DOI `10.1017/cbo9780511801655`.
- T. K. Petersen, *Eulerian Numbers*, Springer (2015), DOI `10.1007/978-1-4939-3091-3`.
- R. P. Stanley and S. Fomin, *Enumerative Combinatorics*, Vol. 2, Cambridge Univ. Press (1999),
  DOI `10.1017/cbo9780511609589`.
-/

public section

namespace PaperLib

open Finset Filter Asymptotics
open scoped PowerSeries Topology

namespace Combinatorics

section RoyalPathsAndRefinedSchroder

/-- The finite set of royal `n`-paths: Delannoy lattice paths from `(0, 0)` to `(n, n)` whose
prefixes never rise above the main diagonal (`count .north ≤ count .east`). -/
@[expose] def royalPaths (n : ℕ) : Finset (List DelannoyStep) :=
  (delannoyPaths n n).filter fun p ↦
    ∀ k ≤ p.length, (p.take k).count .north ≤ (p.take k).count .east

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.royalPaths`. -/
theorem royalPaths_def (n : ℕ) :
    royalPaths n = (delannoyPaths n n).filter fun p ↦
      ∀ k ≤ p.length, (p.take k).count .north ≤ (p.take k).count .east :=
  rfl

/-- Membership characterization for `PaperLib.Combinatorics.royalPaths`. -/
@[simp, grind =]
theorem mem_royalPaths {n : ℕ} {p : List DelannoyStep} :
    p ∈ royalPaths n ↔
      p ∈ delannoyPaths n n ∧ ∀ k : ℕ, (p.take k).count .north ≤ (p.take k).count .east := by
  rw [royalPaths_def, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k _ ↦ h k⟩
  by_cases hk : k ≤ p.length
  · exact h k hk
  · rw [List.take_of_length_le (by omega), ← List.take_of_length_le (i := p.length) le_rfl]
    exact h p.length le_rfl

/-- The unique royal `0`-path is the empty path `[]`. -/
theorem royalPaths_zero : royalPaths 0 = {[]} := by
  ext p
  rw [mem_royalPaths, Finset.mem_singleton, mem_delannoyPaths]
  refine ⟨fun ⟨⟨hN, hE⟩, _⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  cases p with
  | nil => rfl
  | cons s t =>
    cases s <;> simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq] at hN hE <;>
      omega

/-- There is a unique royal `0`-path. -/
@[simp, grind =]
theorem card_royalPaths_zero : (royalPaths 0).card = 1 := by
  rw [royalPaths_zero, Finset.card_singleton]

private def returnIndices (p : List DelannoyStep) : Finset ℕ :=
  (Finset.range p.length).filter fun i ↦
    (p.take (i + 1)).count .east = (p.take (i + 1)).count .north

/-- Number of returns of a lattice path `p` to the diagonal, counting each step index
`i ∈ Finset.range p.length` with `(p.take (i + 1)).count .east = (p.take (i + 1)).count .north`.
In particular, a `.northEast` step taken from the diagonal counts as a return. -/
@[expose] def royalReturnCount (p : List DelannoyStep) : ℕ :=
  ((Finset.range p.length).filter fun i ↦
    (p.take (i + 1)).count .east = (p.take (i + 1)).count .north).card

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.royalReturnCount`. -/
theorem royalReturnCount_def (p : List DelannoyStep) :
    royalReturnCount p =
      ((Finset.range p.length).filter fun i ↦
        (p.take (i + 1)).count .east = (p.take (i + 1)).count .north).card :=
  rfl

private lemma royalReturnCount_eq_card_returnIndices (p : List DelannoyStep) :
    royalReturnCount p = (returnIndices p).card :=
  rfl

@[simp, grind =]
theorem royalReturnCount_nil : royalReturnCount [] = 0 := by simp [royalReturnCount_def]

/-- The refined Schröder number `S_n(k)`, counting royal `n`-paths with exactly `k` returns to
the diagonal. -/
@[expose] def refinedSchroder (n k : ℕ) : ℕ :=
  ((royalPaths n).filter fun p ↦ royalReturnCount p = k).card

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.refinedSchroder`. -/
theorem refinedSchroder_def (n k : ℕ) :
    refinedSchroder n k = ((royalPaths n).filter fun p ↦ royalReturnCount p = k).card :=
  rfl

private lemma length_eq_count_steps (p : List DelannoyStep) :
    p.length = p.count .east + p.count .north + p.count .northEast := by
  induction p with
  | nil => simp
  | cons s t ih =>
    cases s <;>
      simp only [List.length_cons, List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, ih] <;>
      omega

private lemma count_north_plus_northEast_eq_card (p : List DelannoyStep) :
    ((Finset.range p.length).filter fun i ↦
      p[i]? = some .north ∨ p[i]? = some .northEast).card =
      p.count .north + p.count .northEast := by
  induction p with
  | nil => simp
  | cons s t ih =>
    have hbij : ((Finset.range (s :: t).length).filter fun i ↦
          (s :: t)[i]? = some .north ∨ (s :: t)[i]? = some .northEast).card =
        (if s = .north ∨ s = .northEast then 1 else 0) +
          ((Finset.range t.length).filter fun i ↦
            t[i]? = some .north ∨ t[i]? = some .northEast).card := by
      simp only [Finset.card_filter, List.length_cons, Finset.sum_range_succ']
      rw [add_comm]; simp [List.getElem?_cons_succ]
    rw [hbij, ih]; cases s <;> simp <;> omega

private lemma mem_returnIndices_iff {p : List DelannoyStep} {i : ℕ} :
    i ∈ returnIndices p ↔
      i < p.length ∧ (p.take (i + 1)).count .east = (p.take (i + 1)).count .north := by
  rw [returnIndices, Finset.mem_filter, Finset.mem_range]

private lemma length_sub_one_mem_returnIndices {n : ℕ} (hn : 1 ≤ n) {p : List DelannoyStep}
    (hp : p ∈ delannoyPaths n n) : p.length - 1 ∈ returnIndices p := by
  rw [mem_delannoyPaths] at hp
  have hlen := length_eq_count_steps p
  have hpos : 0 < p.length := by omega
  rw [mem_returnIndices_iff]
  refine ⟨by omega, ?_⟩
  rw [_root_.Nat.sub_add_cancel hpos, List.take_of_length_le le_rfl]; omega

/-- Every royal `n`-path with `1 ≤ n` returns to the diagonal at least once. -/
theorem one_le_royalReturnCount {n : ℕ} (hn : 1 ≤ n) {p : List DelannoyStep}
    (hp : p ∈ royalPaths n) : 1 ≤ royalReturnCount p := by
  rw [mem_royalPaths] at hp
  exact Finset.card_pos.mpr ⟨p.length - 1, length_sub_one_mem_returnIndices hn hp.1⟩

private lemma returnIndices_subset_north_or_northEast {n : ℕ} {p : List DelannoyStep}
    (hp : p ∈ royalPaths n) :
    returnIndices p ⊆ (Finset.range p.length).filter fun i ↦
      p[i]? = some .north ∨ p[i]? = some .northEast := by
  intro i hi
  rw [mem_returnIndices_iff] at hi
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨hi.1, ?_⟩
  have htake : p.take (i + 1) = p.take i ++ [p[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi.1, Option.toList_some]
  have hroyal := (mem_royalPaths.mp hp).2 i
  cases hs : p[i] with
  | east =>
    exfalso; have hcnt := hi.2
    rw [htake, List.count_append, List.count_append, hs] at hcnt
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil,
      beq_iff_eq, reduceCtorEq] at hcnt
    omega
  | north => left; rw [List.getElem?_eq_getElem hi.1, hs]
  | northEast => right; rw [List.getElem?_eq_getElem hi.1, hs]

/-- Every royal `n`-path has at most `n` returns to the diagonal. -/
theorem royalReturnCount_le {n : ℕ} {p : List DelannoyStep} (hp : p ∈ royalPaths n) :
    royalReturnCount p ≤ n := by
  have hsub := Finset.card_le_card (returnIndices_subset_north_or_northEast hp)
  rw [count_north_plus_northEast_eq_card] at hsub
  have hmem := mem_delannoyPaths.mp (mem_royalPaths.mp hp).1
  rw [royalReturnCount_eq_card_returnIndices]; omega

theorem refinedSchroder_zero_zero : refinedSchroder 0 0 = 1 := by
  rw [refinedSchroder_def, royalPaths_zero, Finset.filter_true_of_mem (by simp),
    Finset.card_singleton]

@[simp]
theorem refinedSchroder_zero_of_ne {k : ℕ} (hk : k ≠ 0) : refinedSchroder 0 k = 0 := by
  rw [refinedSchroder_def, royalPaths_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hret
  rw [Finset.mem_singleton] at hp; subst hp
  rw [royalReturnCount_nil] at hret; exact hk hret.symm

@[simp]
theorem refinedSchroder_of_pos_zero {n : ℕ} (hn : 0 < n) : refinedSchroder n 0 = 0 := by
  rw [refinedSchroder_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp h0; have := one_le_royalReturnCount hn hp; omega

/-- `refinedSchroder n k = 0` whenever `n < k`. -/
theorem refinedSchroder_eq_zero_of_lt {n k : ℕ} (h : n < k) : refinedSchroder n k = 0 := by
  rw [refinedSchroder_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hpk; have := royalReturnCount_le hp; omega

/-- For `1 ≤ n`, summing `refinedSchroder n k` over `1 ≤ k ≤ n` yields `(royalPaths n).card`. -/
theorem sum_refinedSchroder_eq_card_royalPaths {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, refinedSchroder n k = (royalPaths n).card := by
  simp_rw [refinedSchroder_def]; symm
  refine Finset.card_eq_sum_card_fiberwise fun p hp ↦ ?_
  rw [Finset.mem_coe, Finset.mem_Icc]
  exact ⟨one_le_royalReturnCount hn hp, royalReturnCount_le hp⟩

end RoyalPathsAndRefinedSchroder

section FirstReturnBijection

private def isRoyalPrefix (p : List DelannoyStep) : Prop :=
  ∀ k : ℕ, (p.take k).count .north ≤ (p.take k).count .east

private lemma isRoyalPrefix_take {p : List DelannoyStep} (hp : isRoyalPrefix p) (m : ℕ) :
    isRoyalPrefix (p.take m) := fun k ↦ by rw [List.take_take]; exact hp (min k m)

private lemma isRoyalPrefix_cons_ne_north {s : DelannoyStep} {t : List DelannoyStep}
    (h : isRoyalPrefix (s :: t)) : s ≠ .north := by
  intro hs
  have h1 := h 1
  rw [hs] at h1
  simp only [List.take_succ_cons, List.take_zero, List.count_cons, beq_self_eq_true, ↓reduceIte,
    List.count_nil, beq_iff_eq, reduceCtorEq] at h1
  omega

private lemma isRoyalPrefix_cons_northEast_iff (t : List DelannoyStep) :
    isRoyalPrefix (.northEast :: t) ↔ isRoyalPrefix t := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · simpa [List.take_succ_cons, List.count_cons] using h (k + 1)
  · cases k with
    | zero => simp
    | succ k => simpa [List.take_succ_cons, List.count_cons] using h k

private lemma royalReturnCount_cons_northEast (t : List DelannoyStep) :
    royalReturnCount (.northEast :: t) = royalReturnCount t + 1 := by
  rw [royalReturnCount_def, royalReturnCount_def, List.length_cons, Finset.card_filter,
    Finset.card_filter, Finset.sum_range_succ']
  simp only [List.take_succ_cons, List.take_zero, List.count_cons, beq_iff_eq, reduceCtorEq,
    ↓reduceIte, add_zero, List.count_nil]

private lemma isRoyalPrefix_append_iff {P Q : List DelannoyStep}
    (hP : P.count .north = P.count .east) :
    isRoyalPrefix (P ++ Q) ↔ isRoyalPrefix P ∧ isRoyalPrefix Q := by
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩, fun ⟨hPr, hQr⟩ k ↦ ?_⟩
  · by_cases hk : k ≤ P.length
    · simpa [List.take_append_of_le_length hk] using h k
    · rw [List.take_of_length_le (by omega), hP]
  · have hk := h (P.length + k)
    rw [List.take_append, List.take_of_length_le (_root_.Nat.le_add_right _ _),
      _root_.Nat.add_sub_cancel_left, List.count_append, List.count_append, hP] at hk; omega
  · rw [List.take_append, List.count_append, List.count_append]
    by_cases hk : k ≤ P.length
    · rw [show k - P.length = 0 by omega, List.take_zero, List.count_nil, List.count_nil]
      exact hPr k
    · rw [List.take_of_length_le (by omega), hP]; have := hQr (k - P.length); omega

private lemma royalReturnCount_append {P Q : List DelannoyStep}
    (hP : P.count .north = P.count .east) :
    royalReturnCount (P ++ Q) = royalReturnCount P + royalReturnCount Q := by
  rw [royalReturnCount_def, royalReturnCount_def, royalReturnCount_def, List.length_append,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [List.take_append_of_le_length (Finset.mem_range.mp hi)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show P.length + j + 1 = P.length + (j + 1) by omega, List.take_append,
      List.take_of_length_le (_root_.Nat.le_add_right _ _), _root_.Nat.add_sub_cancel_left,
      List.count_append, List.count_append, hP]
    simp

private lemma isRoyalPrefix_east_append_north {P : List DelannoyStep}
    (hPr : isRoyalPrefix P) (hPc : P.count .north = P.count .east) :
    isRoyalPrefix (.east :: (P ++ [.north])) ∧
      (∀ k ∈ Finset.Icc 1 (P.length + 1),
        ((.east :: (P ++ [.north])).take k).count .north <
          ((.east :: (P ++ [.north])).take k).count .east) ∧
      royalReturnCount (.east :: (P ++ [.north])) = 1 := by
  let E : List DelannoyStep := .east :: (P ++ [.north])
  have hlt : ∀ k ∈ Finset.Icc 1 (P.length + 1),
      (E.take k).count .north < (E.take k).count .east := by
    intro k hk; rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have htake : E.take (m + 1) = .east :: P.take m := by
      simp [E, List.take_succ_cons, List.take_append_of_le_length (by omega : m ≤ P.length)]
    rw [htake, List.count_cons, List.count_cons]
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, beq_self_eq_true, add_zero]
    exact _root_.Nat.lt_succ_of_le (hPr m)
  have hEcnt : E.count .north = E.count .east := by simp [E, List.count_append, hPc]
  have hEroyal : isRoyalPrefix E := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k ≤ P.length + 1
      · exact (hlt k (Finset.mem_Icc.mpr ⟨by omega, hk1⟩)).le
      · rw [List.take_of_length_le (by simp [E]; omega), hEcnt]
  have hEret : royalReturnCount E = 1 := by
    have hset : returnIndices E = {P.length + 1} := by
      ext i; rw [mem_returnIndices_iff, Finset.mem_singleton]
      have hElen : E.length = P.length + 2 := by simp [E]
      refine ⟨fun ⟨_hi, _heq⟩ ↦ ?_, fun h ↦ h ▸ ⟨by omega, by
        rw [← hElen, List.take_of_length_le le_rfl, hEcnt]⟩⟩
      by_contra hne
      have := hlt (i + 1) (Finset.mem_Icc.mpr ⟨_root_.Nat.succ_pos i, by omega⟩); omega
    rw [royalReturnCount_eq_card_returnIndices, hset, Finset.card_singleton]
  exact ⟨hEroyal, hlt, hEret⟩

private lemma cons_northEast_mem_royalPaths_iff {n : ℕ} {t : List DelannoyStep} :
    .northEast :: t ∈ royalPaths (n + 1) ↔ t ∈ royalPaths n := by
  simp only [mem_royalPaths, mem_delannoyPaths, List.count_cons, beq_iff_eq, reduceCtorEq,
    ↓reduceIte, beq_self_eq_true, add_zero]
  exact ⟨fun ⟨⟨_h1, _h2⟩, h3⟩ ↦ ⟨⟨by omega, by omega⟩, (isRoyalPrefix_cons_northEast_iff t).mp h3⟩,
    fun ⟨⟨_h1, _h2⟩, h3⟩ ↦ ⟨⟨by omega, by omega⟩, (isRoyalPrefix_cons_northEast_iff t).mpr h3⟩⟩

private lemma east_append_north_mem_royalPaths {i j : ℕ} {P Q : List DelannoyStep}
    (hP : P ∈ royalPaths i) (hQ : Q ∈ royalPaths j) :
    .east :: (P ++ .north :: Q) ∈ royalPaths (i + 1 + j) := by
  have hP' := mem_royalPaths.mp hP; have hQ' := mem_royalPaths.mp hQ
  have hPd := mem_delannoyPaths.mp hP'.1; have hQd := mem_delannoyPaths.mp hQ'.1
  have hPc : P.count .north = P.count .east := by omega
  have hEc : (.east :: (P ++ [.north])).count .north =
      (.east :: (P ++ [.north])).count .east := by simp [List.count_append, hPc]
  rw [mem_royalPaths, mem_delannoyPaths]
  refine ⟨⟨by simp [List.count_append]; omega, by simp [List.count_append]; omega⟩, ?_⟩
  change isRoyalPrefix (.east :: (P ++ .north :: Q))
  rw [show .east :: (P ++ .north :: Q) = (.east :: (P ++ [.north])) ++ Q by simp,
    isRoyalPrefix_append_iff hEc]
  exact ⟨(isRoyalPrefix_east_append_north hP'.2 hPc).1, hQ'.2⟩

private lemma royalReturnCount_east_append_north {i j : ℕ} {P Q : List DelannoyStep}
    (hP : P ∈ royalPaths i) (_hQ : Q ∈ royalPaths j) :
    royalReturnCount (.east :: (P ++ .north :: Q)) = royalReturnCount Q + 1 := by
  have hP' := mem_royalPaths.mp hP; have hPd := mem_delannoyPaths.mp hP'.1
  have hPc : P.count .north = P.count .east := by omega
  have hEc : (.east :: (P ++ [.north])).count .north =
      (.east :: (P ++ [.north])).count .east := by simp [List.count_append, hPc]
  rw [show .east :: (P ++ .north :: Q) = (.east :: (P ++ [.north])) ++ Q by simp,
    royalReturnCount_append hEc, (isRoyalPrefix_east_append_north hP'.2 hPc).2.2, add_comm]

private lemma cons_east_cons_north_mem_royalPaths_iff {n : ℕ} {r : List DelannoyStep} :
    .east :: .north :: r ∈ royalPaths (n + 1) ↔ r ∈ royalPaths n := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ by
    have hnil : ([] : List DelannoyStep) ∈ royalPaths 0 := by simp
    simpa [add_comm 1 n] using east_append_north_mem_royalPaths hnil hr⟩
  have hr' := mem_royalPaths.mp hr; have hrd := mem_delannoyPaths.mp hr'.1
  rw [mem_royalPaths, mem_delannoyPaths]
  refine ⟨⟨by simp at hrd; omega, by simp at hrd; omega⟩, ?_⟩
  have hEc : ([DelannoyStep.east, .north]).count .north =
      ([DelannoyStep.east, .north]).count .east := by simp
  exact ((isRoyalPrefix_append_iff hEc).mp hr'.2).2

private lemma royalReturnCount_cons_east_cons_north (r : List DelannoyStep) :
    royalReturnCount (.east :: .north :: r) = royalReturnCount r + 1 := by
  have hEc : ([DelannoyStep.east, .north]).count .north =
      ([DelannoyStep.east, .north]).count .east := by simp
  have hEret : royalReturnCount [DelannoyStep.east, .north] = 1 := by
    rw [royalReturnCount_def]; decide
  change royalReturnCount ([DelannoyStep.east, .north] ++ r) = royalReturnCount r + 1
  rw [royalReturnCount_append hEc, hEret, add_comm]

private def firstReturnIndex (p : List DelannoyStep) : ℕ :=
  if h : (returnIndices p).Nonempty then (returnIndices p).min' h else 0

private def firstReturnP (p : List DelannoyStep) : List DelannoyStep :=
  (p.drop 1).take (firstReturnIndex p - 1)

private def firstReturnQ (p : List DelannoyStep) : List DelannoyStep :=
  p.drop (firstReturnIndex p + 1)

private lemma firstReturnIndex_east_append_north {i j : ℕ} {P Q : List DelannoyStep}
    (hP : P ∈ royalPaths i) (hQ : Q ∈ royalPaths j) :
    firstReturnIndex (.east :: (P ++ .north :: Q)) = P.length + 1 := by
  let p := .east :: (P ++ .north :: Q)
  have hp : p ∈ royalPaths (i + 1 + j) := east_append_north_mem_royalPaths hP hQ
  have hne : (returnIndices p).Nonempty := Finset.card_pos.mp <| by
    rw [← royalReturnCount_eq_card_returnIndices]; exact one_le_royalReturnCount (by omega) hp
  have hP' := mem_royalPaths.mp hP; have hPd := mem_delannoyPaths.mp hP'.1
  have hPc : P.count .north = P.count .east := by omega
  have hE := isRoyalPrefix_east_append_north hP'.2 hPc
  have hmem : P.length + 1 ∈ returnIndices p := by
    rw [mem_returnIndices_iff]
    refine ⟨by simp [p], ?_⟩
    rw [show p.take (P.length + 2) = .east :: (P ++ [.north]) by
      simp [p, List.take_succ_cons, List.take_append]]
    simp [List.count_append, hPc]
  have hle : ∀ r ∈ returnIndices p, P.length + 1 ≤ r := fun r hr ↦ by
    rw [mem_returnIndices_iff] at hr; by_contra hlt
    have htake : p.take (r + 1) = (.east :: (P ++ [.north])).take (r + 1) := by
      rw [show p = (.east :: (P ++ [.north])) ++ Q by simp [p],
        List.take_append_of_le_length (by simp; omega)]
    have hstrict := hE.2.1 (r + 1) (Finset.mem_Icc.mpr ⟨_root_.Nat.succ_pos r, by omega⟩)
    rw [← htake] at hstrict; omega
  change (if h : (returnIndices p).Nonempty then (returnIndices p).min' h else 0) = P.length + 1
  split_ifs; exact le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ hne _ hle)

private lemma firstReturn_decomp {n : ℕ} {p : List DelannoyStep} (hp : p ∈ royalPaths (n + 1))
    (hhead : p.head? = some .east) :
    ∃ i ≤ n,
      firstReturnP p ∈ royalPaths i ∧
      firstReturnQ p ∈ royalPaths (n - i) ∧
      p = .east :: (firstReturnP p ++ .north :: firstReturnQ p) ∧
      royalReturnCount p = royalReturnCount (firstReturnQ p) + 1 := by
  have hne : (returnIndices p).Nonempty := Finset.card_pos.mp <| by
    rw [← royalReturnCount_eq_card_returnIndices]
    exact one_le_royalReturnCount (_root_.Nat.succ_pos n) hp
  have hidx_eq : firstReturnIndex p = (returnIndices p).min' hne := by
    change (if h : (returnIndices p).Nonempty then (returnIndices p).min' h else 0) = _
    split_ifs; rfl
  set i₀ := firstReturnIndex p
  have hi₀_mem : i₀ ∈ returnIndices p := hidx_eq ▸ Finset.min'_mem _ hne
  have hi₀_iff := mem_returnIndices_iff.mp hi₀_mem
  have hp_cons : p = .east :: p.drop 1 := by
    cases p with
    | nil => simp at hhead
    | cons s t => simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; rfl
  have hi₀_pos : 1 ≤ i₀ := by
    by_contra h0; have hz : i₀ = 0 := by omega
    rw [hz] at hi₀_iff; rw [hp_cons] at hi₀_iff; simp at hi₀_iff
  have hlt_prev : (p.take i₀).count .north < (p.take i₀).count .east := by
    have hpr := (mem_royalPaths.mp hp).2 i₀
    by_cases h1 : i₀ = 1
    · rw [h1, hp_cons]; simp
    · have hnot : i₀ - 1 ∉ returnIndices p := fun hm ↦ by
        have hmin := Finset.min'_le _ _ hm; rw [← hidx_eq] at hmin; omega
      rw [mem_returnIndices_iff, not_and] at hnot
      have hne_cnt := hnot (by omega); rw [_root_.Nat.sub_add_cancel hi₀_pos] at hne_cnt; omega
  have hi₀_step : p[i₀] = .north ∧ (p.take i₀).count .east = (p.take i₀).count .north + 1 := by
    have htake : p.take (i₀ + 1) = p.take i₀ ++ [p[i₀]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi₀_iff.1, Option.toList_some]
    have hcnt := hi₀_iff.2; rw [htake, List.count_append, List.count_append] at hcnt
    cases hs : p[i₀] with
    | east => exfalso; simp only [hs, List.count_cons, beq_self_eq_true, ↓reduceIte,
        List.count_nil, beq_iff_eq, reduceCtorEq] at hcnt; omega
    | north => simp only [hs, List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil,
        beq_iff_eq, reduceCtorEq] at hcnt; exact ⟨rfl, by omega⟩
    | northEast => exfalso; simp only [hs, List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte,
        List.count_nil] at hcnt; omega
  set P := firstReturnP p; set Q := firstReturnQ p
  have hdecomp : p = .east :: (P ++ .north :: Q) := by
    have hdrop_split : (p.drop 1).drop (i₀ - 1) = .north :: Q := by
      rw [List.drop_drop, show 1 + (i₀ - 1) = i₀ by omega,
        List.drop_eq_getElem_cons hi₀_iff.1, hi₀_step.1]; rfl
    conv_lhs => rw [hp_cons, ← List.take_append_drop (i₀ - 1) (p.drop 1), hdrop_split]
    rfl
  have hPlen : P.length = i₀ - 1 := by
    simp only [P, firstReturnP, List.length_take, List.length_drop]; omega
  have hP_take : p.take i₀ = .east :: P := by
    conv_lhs => rw [hdecomp]
    rw [show i₀ = P.length + 1 by omega, List.take_succ_cons,
      List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
  have hPcnt : P.count .north = P.count .east := by
    have hcnt := hi₀_step.2; rw [hP_take, List.count_cons, List.count_cons] at hcnt
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, beq_self_eq_true, add_zero] at hcnt; omega
  have hProyal : isRoyalPrefix P := fun l ↦ by
    by_cases hl : l ≤ P.length
    · have htake : p.take (l + 1) = .east :: P.take l := by
        conv_lhs => rw [hdecomp]; rw [List.take_succ_cons, List.take_append_of_le_length hl]
      by_cases hl0 : l = 0
      · subst hl0; simp
      · have hnot : l ∉ returnIndices p := fun hm ↦ by
          have hmin := Finset.min'_le _ _ hm; rw [← hidx_eq] at hmin; omega
        rw [mem_returnIndices_iff, not_and] at hnot
        have hne_cnt := hnot (by omega); have hpr := (mem_royalPaths.mp hp).2 (l + 1)
        rw [htake, List.count_cons, List.count_cons] at hne_cnt hpr
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, beq_self_eq_true, add_zero] at hne_cnt hpr
        omega
    · rw [List.take_of_length_le (by omega), hPcnt]
  set i := P.count .north + P.count .northEast
  have hpd := mem_delannoyPaths.mp (mem_royalPaths.mp hp).1
  have hcnt : p.count .north = P.count .north + 1 + Q.count .north ∧
      p.count .east = P.count .east + 1 + Q.count .east ∧
      p.count .northEast = P.count .northEast + Q.count .northEast := by
    rw [hdecomp]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, List.count_cons_of_ne, List.count_append,
      List.count_cons_self, and_true]
    exact ⟨by omega, by omega⟩
  have hP_mem : P ∈ royalPaths i := by
    rw [mem_royalPaths, mem_delannoyPaths]; exact ⟨⟨rfl, by omega⟩, hProyal⟩
  have hQ_mem : Q ∈ royalPaths (n - i) := by
    have hEc : (.east :: (P ++ [.north])).count .north =
        (.east :: (P ++ [.north])).count .east := by simp [List.count_append, hPcnt]
    have hpr_all : isRoyalPrefix p := (mem_royalPaths.mp hp).2
    rw [hdecomp, show .east :: (P ++ .north :: Q) = (.east :: (P ++ [.north])) ++ Q by simp,
      isRoyalPrefix_append_iff hEc] at hpr_all
    rw [mem_royalPaths, mem_delannoyPaths]; exact ⟨⟨by omega, by omega⟩, hpr_all.2⟩
  refine ⟨i, by omega, hP_mem, hQ_mem, hdecomp, ?_⟩
  rw [hdecomp]; exact royalReturnCount_east_append_north hP_mem hQ_mem

private lemma fst_eq_of_east_append_north_eq {i₁ i₂ j₁ j₂ : ℕ} {P₁ P₂ Q₁ Q₂ : List DelannoyStep}
    (hP₁ : P₁ ∈ royalPaths i₁) (hQ₁ : Q₁ ∈ royalPaths j₁)
    (hP₂ : P₂ ∈ royalPaths i₂) (hQ₂ : Q₂ ∈ royalPaths j₂)
    (heq : .east :: (P₁ ++ .north :: Q₁) = .east :: (P₂ ++ .north :: Q₂)) :
    P₁ = P₂ ∧ Q₁ = Q₂ := by
  have hidx₁ := firstReturnIndex_east_append_north hP₁ hQ₁
  have hidx₂ := firstReturnIndex_east_append_north hP₂ hQ₂
  rw [heq] at hidx₁
  have hlen : P₁.length = P₂.length := by omega
  have hlist : P₁ ++ .north :: Q₁ = P₂ ++ .north :: Q₂ := (List.cons.inj heq).2
  have hPeq : P₁ = P₂ := by
    have ht := congrArg (List.take P₁.length) hlist
    rwa [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl, hlen,
      List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl] at ht
  subst hPeq
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left hlist)).2⟩

/-- Convolution recurrence for the number of royal paths, matching `Nat.largeSchroder_succ`. -/
theorem card_royalPaths_succ (n : ℕ) :
    (royalPaths (n + 1)).card =
      (royalPaths n).card +
        ∑ i ∈ Finset.Iic n, (royalPaths i).card * (royalPaths (n - i)).card := by
  let sNE : Finset (List DelannoyStep) := (royalPaths n).image (DelannoyStep.northEast :: ·)
  let sE : Finset (List DelannoyStep) :=
    (Finset.Iic n).biUnion fun i ↦
      ((royalPaths i) ×ˢ (royalPaths (n - i))).image
        fun PQ ↦ .east :: (PQ.1 ++ .north :: PQ.2)
  have hunion : royalPaths (n + 1) = sNE ∪ sE := by
    ext p
    rw [Finset.mem_union]
    constructor
    · intro hp
      have hpd := mem_delannoyPaths.mp (mem_royalPaths.mp hp).1
      cases p with
      | nil => simp at hpd
      | cons s t =>
        have hne := isRoyalPrefix_cons_ne_north (mem_royalPaths.mp hp).2
        cases s with
        | north => exact (hne rfl).elim
        | northEast =>
          left; exact Finset.mem_image.mpr ⟨t, cons_northEast_mem_royalPaths_iff.mp hp, rfl⟩
        | east =>
          right
          obtain ⟨i, hi, hP, hQ, heq, _⟩ := firstReturn_decomp hp rfl
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_Iic.mpr hi, Finset.mem_image.mpr
            ⟨(firstReturnP (.east :: t), firstReturnQ (.east :: t)),
              Finset.mem_product.mpr ⟨hP, hQ⟩, heq.symm⟩⟩
    · rintro (hNE | hE)
      · rcases Finset.mem_image.mp hNE with ⟨t, ht, rfl⟩
        exact cons_northEast_mem_royalPaths_iff.mpr ht
      · rcases Finset.mem_biUnion.mp hE with ⟨i, hi, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨⟨P, Q⟩, hPQ, rfl⟩
        rw [Finset.mem_product] at hPQ; rw [Finset.mem_Iic] at hi
        simpa [show i + 1 + (n - i) = n + 1 by omega] using
          east_append_north_mem_royalPaths hPQ.1 hPQ.2
  have hdisj : Disjoint sNE sE := Finset.disjoint_left.mpr fun p hNE hE ↦ by
    rcases Finset.mem_image.mp hNE with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp hE with ⟨_, _, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩; cases h
  have hsNE_card : sNE.card = (royalPaths n).card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
  have hpair_disj : Set.PairwiseDisjoint (Finset.Iic n : Set ℕ) fun i ↦
      ((royalPaths i) ×ˢ (royalPaths (n - i))).image
        fun PQ ↦ .east :: (PQ.1 ++ .north :: PQ.2) := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨⟨P₁, Q₁⟩, hPQ₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨⟨P₂, Q₂⟩, hPQ₂, heq⟩
    rw [Finset.mem_product] at hPQ₁ hPQ₂
    dsimp only at hPQ₁ hPQ₂ heq
    obtain ⟨hPeq, _⟩ := fst_eq_of_east_append_north_eq hPQ₂.1 hPQ₂.2 hPQ₁.1 hPQ₁.2 heq
    have hP1 := mem_delannoyPaths.mp (mem_royalPaths.mp hPQ₁.1).1
    have hP2 := mem_delannoyPaths.mp (mem_royalPaths.mp hPQ₂.1).1
    rw [hPeq] at hP2; exact hne (by omega)
  have hsE_card :
      sE.card = ∑ i ∈ Finset.Iic n, (royalPaths i).card * (royalPaths (n - i)).card := by
    rw [Finset.card_biUnion hpair_disj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨P₁, Q₁⟩ hPQ₁ ⟨P₂, Q₂⟩ hPQ₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hPQ₁ hPQ₂
    dsimp only at hPQ₁ hPQ₂ heq
    obtain ⟨rfl, rfl⟩ := fst_eq_of_east_append_north_eq hPQ₁.1 hPQ₁.2 hPQ₂.1 hPQ₂.2 heq
    rfl
  rw [hunion, Finset.card_union_of_disjoint hdisj, hsNE_card, hsE_card]

/-- The number of royal `n`-paths equals the `n`-th large Schröder number `Nat.largeSchroder n`. -/
theorem card_royalPaths_eq_largeSchroder (n : ℕ) :
    (royalPaths n).card = _root_.Nat.largeSchroder n := by
  induction n using _root_.Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [card_royalPaths_succ, _root_.Nat.largeSchroder_succ, ih m (_root_.Nat.lt_succ_self m)]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Iic] at hi
      rw [ih i (by omega), ih (m - i) (by omega)]

/-- For `1 ≤ n`, summing `refinedSchroder n k` over `1 ≤ k ≤ n` gives `Nat.largeSchroder n`. -/
theorem sum_refinedSchroder_eq_largeSchroder {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, refinedSchroder n k = _root_.Nat.largeSchroder n := by
  rw [sum_refinedSchroder_eq_card_royalPaths hn, card_royalPaths_eq_largeSchroder]

private lemma royalReturnCount_take_succ {s : List DelannoyStep} {l : ℕ} (hl : l < s.length) :
    royalReturnCount (s.take (l + 1)) =
      royalReturnCount (s.take l) +
        if (s.take (l + 1)).count .east = (s.take (l + 1)).count .north then 1 else 0 := by
  have hlen1 : (s.take (l + 1)).length = l + 1 := List.length_take_of_le hl
  have hlen0 : (s.take l).length = l := List.length_take_of_le hl.le
  rw [royalReturnCount_def, royalReturnCount_def, hlen1, hlen0, Finset.card_filter,
    Finset.card_filter, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i + 1 ≤ l := Finset.mem_range.mp hi
    rw [List.take_take, List.take_take, min_eq_left (by omega), min_eq_left hi']
  · rw [List.take_take, min_self]

private lemma exists_royalReturnCount_take_eq {s : List DelannoyStep} {t : ℕ}
    (ht : t ≤ royalReturnCount s) :
    ∃ l ≤ s.length, royalReturnCount (s.take l) = t := by
  have hstep : ∀ n ≤ s.length, ∀ u ≤ royalReturnCount (s.take n),
      ∃ l ≤ n, royalReturnCount (s.take l) = u := by
    intro n; induction n with
    | zero =>
      intro _ u hu
      simp only [List.take_zero, royalReturnCount_nil, _root_.Nat.le_zero] at hu
      exact ⟨0, le_rfl, by simp [hu]⟩
    | succ m ih =>
      intro hm u hu; rw [royalReturnCount_take_succ (by omega)] at hu
      split_ifs at hu with hret
      · by_cases hum : u ≤ royalReturnCount (s.take m)
        · obtain ⟨l, hl, hle⟩ := ih (by omega) u hum; exact ⟨l, by omega, hle⟩
        · refine ⟨m + 1, le_rfl, ?_⟩
          rw [royalReturnCount_take_succ (by omega)]; split_ifs; omega
      · obtain ⟨l, hl, hle⟩ := ih (by omega) u (by omega); exact ⟨l, by omega, hle⟩
  rw [← List.take_of_length_le (i := s.length) le_rfl] at ht; exact hstep s.length le_rfl t ht

private def splitReturnSet (s : List DelannoyStep) (k : ℕ) : Finset ℕ :=
  (Finset.range (s.length + 1)).filter fun l ↦
    royalReturnCount (s.take l) = royalReturnCount s - (k - 1)

private def splitReturnLen (s : List DelannoyStep) (k : ℕ) : ℕ :=
  if h : (splitReturnSet s k).Nonempty then (splitReturnSet s k).min' h else 0

private lemma splitReturn_spec {m k : ℕ} (hk1 : 1 ≤ k) {s : List DelannoyStep}
    (hs : s ∈ royalPaths m) (hsk : k ≤ royalReturnCount s) :
    let len := splitReturnLen s k
    1 ≤ len ∧ len ≤ s.length ∧
      (s.take len).count .east = (s.take len).count .north ∧
      royalReturnCount (s.take len) = royalReturnCount s - (k - 1) ∧
      ∃ i, 1 ≤ i ∧ i ≤ m ∧ s.take len ∈ royalPaths i ∧ s.drop len ∈ royalPaths (m - i) ∧
        royalReturnCount (s.drop len) = k - 1 := by
  set t := royalReturnCount s - (k - 1)
  have ht1 : 1 ≤ t := by omega
  obtain ⟨l₀, hl₀, htl₀⟩ :=
    exists_royalReturnCount_take_eq (_root_.Nat.sub_le (royalReturnCount s) (k - 1))
  have hne : (splitReturnSet s k).Nonempty :=
    ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (_root_.Nat.lt_succ_of_le hl₀), htl₀⟩⟩
  set len := splitReturnLen s k
  have hmin_eq : len = (splitReturnSet s k).min' hne := by
    change (if h : (splitReturnSet s k).Nonempty then (splitReturnSet s k).min' h else 0) = _
    split_ifs; rfl
  have hmem : len ∈ splitReturnSet s k := hmin_eq ▸ Finset.min'_mem _ hne
  rw [splitReturnSet, Finset.mem_filter, Finset.mem_range] at hmem
  have hlen_le : len ≤ s.length := _root_.Nat.lt_succ_iff.mp hmem.1
  have hlen_pos : 1 ≤ len := by
    by_contra h0; have hz : len = 0 := by omega
    have he := hmem.2; rw [hz, List.take_zero, royalReturnCount_nil] at he; omega
  have hprev_lt : royalReturnCount (s.take (len - 1)) < t := by
    have hnot : len - 1 ∉ splitReturnSet s k := fun hm ↦ by
      have := Finset.min'_le _ _ hm; rw [← hmin_eq] at this; omega
    rw [splitReturnSet, Finset.mem_filter, Finset.mem_range, not_and] at hnot
    have hne_prev := hnot (by omega)
    have hstep := royalReturnCount_take_succ (s := s) (l := len - 1) (by omega)
    rw [_root_.Nat.sub_add_cancel hlen_pos, hmem.2] at hstep; omega
  have heq_cnt : (s.take len).count .east = (s.take len).count .north := by
    have hstep := royalReturnCount_take_succ (s := s) (l := len - 1) (by omega)
    rw [_root_.Nat.sub_add_cancel hlen_pos, hmem.2] at hstep
    by_contra hne_cnt; rw [ite_eq_right hne_cnt] at hstep; omega
  set P := s.take len; set Q := s.drop len
  have hsm := mem_royalPaths.mp hs
  have hsd := mem_delannoyPaths.mp hsm.1
  have hPcnt : P.count .north = P.count .east := heq_cnt.symm
  have hPQ : s = P ++ Q := (List.take_append_drop len s).symm
  have hs_pre : isRoyalPrefix s := hsm.2
  rw [hPQ] at hs_pre
  have hPr_Qr := (isRoyalPrefix_append_iff hPcnt).mp hs_pre
  have hPlen : P.length = len := List.length_take_of_le hlen_le
  have hPlen_steps := length_eq_count_steps P
  set i := P.count .north + P.count .northEast
  have hcnt : s.count .north = P.count .north + Q.count .north ∧
      s.count .east = P.count .east + Q.count .east ∧
      s.count .northEast = P.count .northEast + Q.count .northEast :=
    ⟨by rw [hPQ, List.count_append], by rw [hPQ, List.count_append],
     by rw [hPQ, List.count_append]⟩
  have hP_mem : P ∈ royalPaths i := by
    rw [mem_royalPaths, mem_delannoyPaths]; exact ⟨⟨rfl, by omega⟩, isRoyalPrefix_take hsm.2 len⟩
  have hQ_mem : Q ∈ royalPaths (m - i) := by
    rw [mem_royalPaths, mem_delannoyPaths]; exact ⟨⟨by omega, by omega⟩, hPr_Qr.2⟩
  have hret_app : royalReturnCount s = royalReturnCount P + royalReturnCount Q := by
    conv_lhs => rw [hPQ]; exact royalReturnCount_append hPcnt
  have hQret : royalReturnCount Q = k - 1 := by
    have _hP_eq : royalReturnCount P = royalReturnCount s - (k - 1) := hmem.2; omega
  exact ⟨hlen_pos, hlen_le, heq_cnt, hmem.2, i, by omega, by omega, hP_mem, hQ_mem, hQret⟩

private lemma splitReturnLen_append {P Q : List DelannoyStep} {i k : ℕ} (hi : 1 ≤ i)
    (hP : P ∈ royalPaths i) (hPc : P.count .north = P.count .east)
    (hQret : royalReturnCount Q = k - 1) :
    splitReturnLen (P ++ Q) k = P.length := by
  set s := P ++ Q with hs_def
  have hret_s : royalReturnCount s = royalReturnCount P + (k - 1) := by
    rw [hs_def, royalReturnCount_append hPc, hQret]
  have htarget : royalReturnCount s - (k - 1) = royalReturnCount P := by omega
  have hPlen_mem : P.length ∈ splitReturnSet s k := by
    rw [splitReturnSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨by simp [hs_def], ?_⟩
    rw [hs_def, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl, htarget]
  have hle : ∀ l ∈ splitReturnSet s k, P.length ≤ l := by
    intro l hl
    rw [splitReturnSet, Finset.mem_filter, Finset.mem_range] at hl
    by_contra hlt; have hlt' : l < P.length := by omega
    have htake : s.take l = P.take l := by rw [hs_def, List.take_append_of_le_length hlt'.le]
    have hlast : P.length - 1 ∈ returnIndices P :=
      length_sub_one_mem_returnIndices hi (mem_royalPaths.mp hP).1
    have hsub : returnIndices (P.take l) ⊆ (returnIndices P).erase (P.length - 1) := by
      intro x hx; rw [mem_returnIndices_iff] at hx
      have hx_len : x < l := by rw [List.length_take_of_le hlt'.le] at hx; exact hx.1
      rw [Finset.mem_erase, mem_returnIndices_iff]
      refine ⟨by omega, by omega, ?_⟩
      have hxt : (P.take l).take (x + 1) = P.take (x + 1) := by
        rw [List.take_take, min_eq_left (by omega)]
      rw [hxt] at hx
      exact hx.2
    have hcard_lt : royalReturnCount (P.take l) < royalReturnCount P := by
      rw [royalReturnCount_eq_card_returnIndices, royalReturnCount_eq_card_returnIndices]
      have hle_er := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hlast] at hle_er
      have hpos : 0 < (returnIndices P).card := Finset.card_pos.mpr ⟨_, hlast⟩; omega
    rw [htake, htarget] at hl; omega
  have hne : (splitReturnSet s k).Nonempty := ⟨P.length, hPlen_mem⟩
  change (if h : (splitReturnSet s k).Nonempty then (splitReturnSet s k).min' h else 0) = P.length
  split_ifs; exact le_antisymm (Finset.min'_le _ _ hPlen_mem) (Finset.le_min' _ hne _ hle)

private lemma firstReturn_deep_mem_and_len {m k : ℕ} (hk1 : 1 ≤ k) {p : List DelannoyStep}
    (hp : p ∈ royalPaths (m + 1)) (hret : royalReturnCount p = k)
    (hhead : p.head? = some .east) (hdrop : (p.drop 1).head? ≠ some .north) :
    firstReturnP p ++ firstReturnQ p ∈ royalPaths m ∧
      k ≤ royalReturnCount (firstReturnP p ++ firstReturnQ p) ∧
      splitReturnLen (firstReturnP p ++ firstReturnQ p) k = (firstReturnP p).length ∧
      p = .east :: (firstReturnP p ++ .north :: firstReturnQ p) := by
  obtain ⟨i, _, hP, hQ, heq, hret_eq⟩ := firstReturn_decomp hp hhead
  set P := firstReturnP p; set Q := firstReturnQ p
  have hPne : P ≠ [] := fun hnil ↦ by rw [heq, hnil] at hdrop; simp at hdrop
  have hPpos : 1 ≤ i := by
    by_contra hi0; rw [show i = 0 by omega, royalPaths_zero, Finset.mem_singleton] at hP
    exact hPne hP
  have hPd := mem_delannoyPaths.mp (mem_royalPaths.mp hP).1
  have hQd := mem_delannoyPaths.mp (mem_royalPaths.mp hQ).1
  have hPcnt : P.count .north = P.count .east := by omega
  have hPQ_mem : P ++ Q ∈ royalPaths m := by
    rw [mem_royalPaths, mem_delannoyPaths]
    exact ⟨⟨by simp [List.count_append]; omega, by simp [List.count_append]; omega⟩,
      (isRoyalPrefix_append_iff hPcnt).mpr ⟨(mem_royalPaths.mp hP).2, (mem_royalPaths.mp hQ).2⟩⟩
  have hPret : 1 ≤ royalReturnCount P := one_le_royalReturnCount hPpos hP
  have hPQret : k ≤ royalReturnCount (P ++ Q) := by rw [royalReturnCount_append hPcnt]; omega
  exact ⟨hPQ_mem, hPQret, splitReturnLen_append hPpos hP hPcnt (by omega), heq⟩

/-- First-return recurrence for refined Schröder numbers (`1 ≤ n`, `1 ≤ k ≤ n`):
`S_n(k) = 2 * S_{n - 1}(k - 1) + ∑ p ∈ Icc k n, S_{n - 1}(p)`. -/
theorem refinedSchroder_rec {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    refinedSchroder n k =
      2 * refinedSchroder (n - 1) (k - 1) + ∑ p ∈ Finset.Icc k n, refinedSchroder (n - 1) p := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn; rw [_root_.Nat.add_sub_cancel]
  let S : Finset (List DelannoyStep) := (royalPaths (m + 1)).filter fun p ↦ royalReturnCount p = k
  let S0 : Finset (List DelannoyStep) := (royalPaths m).filter fun q ↦ royalReturnCount q = k - 1
  let sNE : Finset (List DelannoyStep) := S0.image (DelannoyStep.northEast :: ·)
  let sEN : Finset (List DelannoyStep) := S0.image fun q ↦ .east :: .north :: q
  let sDeep : Finset (List DelannoyStep) :=
    S.filter fun p ↦ p.head? = some .east ∧ (p.drop 1).head? ≠ some .north
  have hunion : S = sNE ∪ sEN ∪ sDeep := by
    ext p; simp only [Finset.mem_union]; constructor
    · intro hp; have hp' := Finset.mem_filter.mp hp
      have hpd := mem_delannoyPaths.mp (mem_royalPaths.mp hp'.1).1
      cases p with
      | nil => simp at hpd
      | cons s t =>
        have hne := isRoyalPrefix_cons_ne_north (mem_royalPaths.mp hp'.1).2
        cases s with
        | north => exact (hne rfl).elim
        | northEast =>
          left; left; exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
            ⟨cons_northEast_mem_royalPaths_iff.mp hp'.1,
              by have h := hp'.2; rw [royalReturnCount_cons_northEast] at h; omega⟩, rfl⟩
        | east =>
          cases t with
          | nil => simp at hpd
          | cons s₂ r =>
            by_cases hs₂ : s₂ = .north
            · subst hs₂; left; right; exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
                ⟨cons_east_cons_north_mem_royalPaths_iff.mp hp'.1,
                  by have h := hp'.2; rw [royalReturnCount_cons_east_cons_north] at h; omega⟩, rfl⟩
            · right; exact Finset.mem_filter.mpr ⟨hp, rfl, by simp [hs₂]⟩
    · rintro ((hNE | hEN) | hDeep)
      · rcases Finset.mem_image.mp hNE with ⟨q, hq, rfl⟩; rw [Finset.mem_filter] at hq ⊢
        exact ⟨cons_northEast_mem_royalPaths_iff.mpr hq.1,
          by rw [royalReturnCount_cons_northEast, hq.2]; omega⟩
      · rcases Finset.mem_image.mp hEN with ⟨q, hq, rfl⟩; rw [Finset.mem_filter] at hq ⊢
        exact ⟨cons_east_cons_north_mem_royalPaths_iff.mpr hq.1,
          by rw [royalReturnCount_cons_east_cons_north, hq.2]; omega⟩
      · exact (Finset.mem_filter.mp hDeep).1
  have hd1 : Disjoint sNE sEN := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hd2 : Disjoint (sNE ∪ sEN) sDeep := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rw [Finset.mem_filter] at h2; rcases Finset.mem_union.mp h1 with h | h <;>
    · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp at h2
  have hsNE_card : sNE.card = refinedSchroder m (k - 1) :=
    Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
  have hsEN_card : sEN.card = refinedSchroder m (k - 1) :=
    Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj (List.cons.inj h).2).2
  let T : Finset (List DelannoyStep) := (royalPaths m).filter fun s ↦ k ≤ royalReturnCount s
  have hDeep_card : sDeep.card = T.card := by
    refine Finset.card_bij'
      (fun p _ ↦ firstReturnP p ++ firstReturnQ p)
      (fun s _ ↦ .east :: (s.take (splitReturnLen s k) ++ .north :: s.drop (splitReturnLen s k)))
      ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hS, hhead, hdrop⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_mem, hpret⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr
        (let h := firstReturn_deep_mem_and_len hk1 hp_mem hpret hhead hdrop; ⟨h.1, h.2.1⟩)
    · intro s hs
      obtain ⟨hs_mem, hsk⟩ := Finset.mem_filter.mp hs
      obtain ⟨_, hlen2, _, _, i, _, _, hP, hQ, hQret⟩ := splitReturn_spec hk1 hs_mem hsk
      set P := s.take (splitReturnLen s k); set Q := s.drop (splitReturnLen s k)
      have hmem : .east :: (P ++ .north :: Q) ∈ royalPaths (m + 1) := by
        simpa [show i + 1 + (m - i) = m + 1 by omega] using
          east_append_north_mem_royalPaths hP hQ
      have hret : royalReturnCount (.east :: (P ++ .north :: Q)) = k := by
        rw [royalReturnCount_east_append_north hP hQ, hQret]; omega
      have hdrop : (P ++ .north :: Q).head? ≠ some .north := by
        cases hP_cases : P with
        | nil => have hlenP : P.length = 0 := by simp [hP_cases]
                 rw [List.length_take_of_le hlen2] at hlenP; omega
        | cons a P' =>
          simp only [List.cons_append, List.head?_cons]
          have hPr := (mem_royalPaths.mp hP).2; rw [hP_cases] at hPr
          simpa using isRoyalPrefix_cons_ne_north hPr
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, hret⟩, rfl, by simpa using hdrop⟩
    · intro p hp
      obtain ⟨hS, hhead, hdrop⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_mem, hpret⟩ := Finset.mem_filter.mp hS
      obtain ⟨_, _, hlen, heq⟩ := firstReturn_deep_mem_and_len hk1 hp_mem hpret hhead hdrop
      rw [hlen, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl, List.drop_left]
      exact heq.symm
    · intro s hs
      obtain ⟨hs_mem, hsk⟩ := Finset.mem_filter.mp hs
      obtain ⟨_, _, _, _, _, _, _, hP, hQ, _⟩ := splitReturn_spec hk1 hs_mem hsk
      set P := s.take (splitReturnLen s k); set Q := s.drop (splitReturnLen s k)
      have hidx := firstReturnIndex_east_append_north hP hQ
      change firstReturnP (.east :: (P ++ .north :: Q)) ++
        firstReturnQ (.east :: (P ++ .north :: Q)) = s
      rw [show firstReturnP (.east :: (P ++ .north :: Q)) = P by
        simp [firstReturnP, hidx, List.take_append_of_le_length le_rfl,
          List.take_of_length_le le_rfl],
        show firstReturnQ (.east :: (P ++ .north :: Q)) = Q by simp [firstReturnQ, hidx]]
      exact List.take_append_drop _ _
  have hT_sum : T.card = ∑ p ∈ Finset.Icc k (m + 1), refinedSchroder m p := by
    simp_rw [refinedSchroder_def]
    rw [Finset.card_eq_sum_card_fiberwise (f := royalReturnCount) (s := T)
      (t := Finset.Icc k (m + 1)) fun s hs ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hs
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨hs.2, (royalReturnCount_le hs.1).trans (_root_.Nat.le_succ m)⟩)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_Icc] at hp
    congr 1; ext s; simp only [T, Finset.mem_filter]
    exact ⟨fun ⟨⟨hs, _⟩, hsp⟩ ↦ ⟨hs, hsp⟩, fun ⟨hs, hsp⟩ ↦ ⟨⟨hs, hsp ▸ hp.1⟩, hsp⟩⟩
  change S.card = _
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    hsNE_card, hsEN_card, hDeep_card, hT_sum]; ring

/-- Diagonal refined Schröder number `S_n(n) = 2 ^ n` for all `n : ℕ`. -/
@[simp]
theorem refinedSchroder_self (n : ℕ) : refinedSchroder n n = 2 ^ n := by
  induction n with
  | zero => simp [refinedSchroder_zero_zero]
  | succ m ih =>
    rw [refinedSchroder_rec (_root_.Nat.succ_pos m) (_root_.Nat.succ_pos m) le_rfl,
      _root_.Nat.succ_sub_one, ih, Finset.Icc_self, Finset.sum_singleton,
      refinedSchroder_eq_zero_of_lt (_root_.Nat.lt_succ_self m), add_zero, pow_succ']

end FirstReturnBijection

section RefinedSchroderClosedForm

private noncomputable def largeSchroderSeriesInt : ℤ⟦X⟧ :=
  PowerSeries.largeSchroderSeries.map (_root_.Nat.castRingHom ℤ)

open PowerSeries in
private lemma largeSchroderSeriesInt_eq :
    largeSchroderSeriesInt =
      1 + PowerSeries.X * largeSchroderSeriesInt + PowerSeries.X * largeSchroderSeriesInt ^ 2 := by
  have h := congrArg (PowerSeries.map (_root_.Nat.castRingHom ℤ))
    largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simpa [largeSchroderSeriesInt] using h

private noncomputable def primitiveSchroderSeries : ℤ⟦X⟧ :=
  PowerSeries.X * (1 + largeSchroderSeriesInt)

private lemma one_sub_primitive_mul_largeSchroder :
    (1 - primitiveSchroderSeries) * largeSchroderSeriesInt = 1 := by
  have h := largeSchroderSeriesInt_eq; rw [primitiveSchroderSeries]; linear_combination h

private lemma one_sub_mul_sum_Icc_pow {R : Type*} [CommRing R] (r : R) (k N : ℕ)
    (hkN : k ≤ N + 1) :
    (1 - r) * ∑ p ∈ Finset.Icc k N, r ^ p = r ^ k - r ^ (N + 1) := by
  induction N with
  | zero =>
    rcases _root_.Nat.eq_or_lt_of_le hkN with h | h
    · rw [h, show Finset.Icc 1 0 = ∅ by simp]; simp
    · obtain rfl : k = 0 := by omega
      simp
  | succ m ih =>
    rcases eq_or_lt_of_le hkN with heq | hlt
    · rw [heq, show Finset.Icc (m + 2) (m + 1) = ∅ by simp]; simp
    · rw [Finset.sum_Icc_succ_top (by omega : k ≤ m + 1), mul_add, ih (by omega)]; ring

private lemma coeff_primitiveSchroderSeries_pow (n k : ℕ) :
    PowerSeries.coeff n (primitiveSchroderSeries ^ k) = (refinedSchroder n k : ℤ) := by
  induction n using _root_.Nat.strong_induction_on generalizing k with
  | _ n ih =>
    cases n with
    | zero =>
      cases k with
      | zero => simp
      | succ k =>
        have h0 : PowerSeries.constantCoeff primitiveSchroderSeries = 0 := by
          simp [primitiveSchroderSeries]
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, h0,
          zero_pow (_root_.Nat.succ_ne_zero k),
          refinedSchroder_zero_of_ne (_root_.Nat.succ_ne_zero k), _root_.Nat.cast_zero]
    | succ m =>
      cases k with
      | zero => simp [refinedSchroder_of_pos_zero (_root_.Nat.succ_pos m)]
      | succ j =>
        by_cases hm : m < j
        · rw [show primitiveSchroderSeries ^ (j + 1) =
              PowerSeries.X ^ (j + 1) * (1 + largeSchroderSeriesInt) ^ (j + 1) by
            rw [primitiveSchroderSeries, mul_pow], PowerSeries.coeff_X_pow_mul',
            ite_eq_right (by omega), refinedSchroder_eq_zero_of_lt (by omega), _root_.Nat.cast_zero]
        · let R := largeSchroderSeriesInt; let R₁ := primitiveSchroderSeries
          have htel : (1 - R₁) * ∑ p ∈ Finset.Icc (j + 1) (m + 1), R₁ ^ p =
              R₁ ^ (j + 1) - R₁ ^ (m + 2) :=
            one_sub_mul_sum_Icc_pow R₁ (j + 1) (m + 1) (by omega)
          have hmul : PowerSeries.X * ∑ p ∈ Finset.Icc (j + 1) (m + 1), R₁ ^ p =
              PowerSeries.X * R * R₁ ^ (j + 1) - PowerSeries.X * R * R₁ ^ (m + 2) := by
            have h1 := congrArg (PowerSeries.X * R * ·) htel
            rw [show PowerSeries.X * R * ((1 - R₁) * ∑ p ∈ Finset.Icc (j + 1) (m + 1), R₁ ^ p) =
                PowerSeries.X * ∑ p ∈ Finset.Icc (j + 1) (m + 1), R₁ ^ p by
              rw [← mul_assoc, mul_assoc PowerSeries.X, mul_comm R (1 - R₁),
                one_sub_primitive_mul_largeSchroder, mul_one]] at h1
            linear_combination h1
          have hR₁_step : 2 * PowerSeries.X + PowerSeries.X * R * R₁ = R₁ := by
            have h := largeSchroderSeriesInt_eq
            change R = 1 + PowerSeries.X * R + PowerSeries.X * R ^ 2 at h
            change 2 * PowerSeries.X + PowerSeries.X * R * (PowerSeries.X * (1 + R)) =
              PowerSeries.X * (1 + R)
            linear_combination -PowerSeries.X * h
          have hseries : R₁ ^ (j + 1) = 2 * PowerSeries.X * R₁ ^ j +
              PowerSeries.X * ∑ p ∈ Finset.Icc (j + 1) (m + 1), R₁ ^ p +
              PowerSeries.X * R * R₁ ^ (m + 2) := by
            linear_combination -R₁ ^ j * hR₁_step - hmul
          have hzero : PowerSeries.coeff (m + 1) (PowerSeries.X * R * R₁ ^ (m + 2)) = 0 := by
            rw [show PowerSeries.X * R * R₁ ^ (m + 2) =
                PowerSeries.X ^ (m + 3) * (R * (1 + R) ^ (m + 2)) by
              change PowerSeries.X * R * (PowerSeries.X * (1 + R)) ^ (m + 2) = _
              rw [mul_pow]; ring, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
          have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hseries
          rw [map_add, map_add, hzero, add_zero, show 2 * PowerSeries.X * R₁ ^ j =
              PowerSeries.X * ((2 : ℤ⟦X⟧) * R₁ ^ j) by ring,
            PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, map_sum,
            show (2 : ℤ⟦X⟧) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul] at hcoeff
          rw [hcoeff, ih m (_root_.Nat.lt_succ_self m) j,
            Finset.sum_congr rfl fun p _ ↦ ih m (_root_.Nat.lt_succ_self m) p]
          exact_mod_cast
            (refinedSchroder_rec (_root_.Nat.succ_pos m) (_root_.Nat.succ_pos j) (by omega)).symm

private noncomputable def geomSeriesInt : ℤ⟦X⟧ := PowerSeries.mk fun _ ↦ (1 : ℤ)

private lemma one_sub_X_mul_geomSeriesInt : (1 - PowerSeries.X) * geomSeriesInt = 1 := by
  ext n; cases n with
  | zero => simp [geomSeriesInt, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      ite_eq_right (_root_.Nat.succ_ne_zero k)]
    simp [geomSeriesInt]

private lemma derivative_geomSeriesInt : d⁄dX geomSeriesInt = geomSeriesInt ^ 2 := by
  have hd : d⁄dX ((1 - PowerSeries.X : ℤ⟦X⟧) * geomSeriesInt) = 0 := by
    rw [one_sub_X_mul_geomSeriesInt, PowerSeries.derivative_one]
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
    zero_sub, smul_eq_mul, smul_eq_mul, mul_neg_one] at hd
  have hmul := congrArg (geomSeriesInt * ·) hd
  rw [mul_zero] at hmul
  have h1 : geomSeriesInt * (1 - PowerSeries.X) = 1 := by
    rw [mul_comm]; exact one_sub_X_mul_geomSeriesInt
  linear_combination hmul - d⁄dX geomSeriesInt * h1

private lemma coeff_geomSeriesInt_pow (n r : ℕ) :
    PowerSeries.coeff r (geomSeriesInt ^ (n + 1)) = ((n + r).choose r : ℤ) := by
  induction n generalizing r with
  | zero => simp [geomSeriesInt]
  | succ n ih =>
    induction r with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, geomSeriesInt]
    | succ r ihr =>
      have hrel : (1 - PowerSeries.X) * geomSeriesInt ^ (n + 2) = geomSeriesInt ^ (n + 1) := by
        rw [pow_succ', ← mul_assoc, one_sub_X_mul_geomSeriesInt, one_mul]
      have hcoeff := congrArg (PowerSeries.coeff (r + 1)) hrel
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, ih (r + 1), ihr] at hcoeff
      have hpas : ((n + 1 + (r + 1)).choose (r + 1) : ℤ) =
          ((n + (r + 1)).choose (r + 1) : ℤ) + ((n + 1 + r).choose r : ℤ) := by
        have hnat := _root_.Nat.choose_succ_succ' (n + 1 + r) r
        rw [show n + 1 + r + 1 = n + 1 + (r + 1) by omega] at hnat
        nth_rw 2 [show n + 1 + r = n + (r + 1) by omega] at hnat
        exact_mod_cast hnat.trans (add_comm _ _)
      linarith

private lemma coeff_C_add_X_pow {R : Type*} [CommRing R] (c : R) (m j : ℕ) :
    PowerSeries.coeff j ((PowerSeries.C c + PowerSeries.X) ^ m) =
      if j ≤ m then (m.choose j : R) * c ^ (m - j) else 0 := by
  rw [add_comm, add_pow, map_sum]
  simp_rw [← map_pow PowerSeries.C, ← map_natCast PowerSeries.C, mul_assoc, ← map_mul PowerSeries.C,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
  by_cases hjm : j ≤ m
  · rw [ite_eq_left hjm, Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro r _ hrj
      by_cases hr : r ≤ j
      · simp [hr, show j - r ≠ 0 by omega]
      · simp [hr]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (_root_.Nat.lt_succ_of_le hjm)) hnot
  · rw [ite_eq_right hjm]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrm : r ≤ m := _root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hrj : r ≤ j
    · simp [hrj, show j - r ≠ 0 by omega]
    · simp [hrj]

/-- Division-free closed form for refined Schröder numbers (`1 ≤ k < n`):
`(n - k) * refinedSchroder n k = 2 ^ k * k * ∑ p ∈ Finset.Icc 1 (n - k),`
`(n - k).choose p * (n - 1 + p).choose (p - 1)`. -/
theorem mul_refinedSchroder_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (n - k) * refinedSchroder n k =
      2 ^ k * k * ∑ p ∈ Finset.Icc 1 (n - k), (n - k).choose p * (n - 1 + p).choose (p - 1) := by
  let Z : ℤ⟦X⟧ := PowerSeries.X * largeSchroderSeriesInt
  have hZ0 : PowerSeries.constantCoeff Z = 0 := by simp [Z]
  have hZs : PowerSeries.HasSubst Z := PowerSeries.HasSubst.of_constantCoeff_zero' hZ0
  have hLS : largeSchroderSeriesInt =
      1 + PowerSeries.X * largeSchroderSeriesInt + PowerSeries.X * largeSchroderSeriesInt ^ 2 :=
    largeSchroderSeriesInt_eq
  have hZ_eq : Z * (1 - Z) = PowerSeries.X * (1 + Z) := by
    dsimp only [Z]; linear_combination PowerSeries.X * hLS
  have hR₁_mul : primitiveSchroderSeries * (1 - Z) = 2 * PowerSeries.X := by
    dsimp only [primitiveSchroderSeries, Z]; linear_combination PowerSeries.X * hLS
  let φ : ℤ⟦X⟧ := (1 + PowerSeries.X) * geomSeriesInt
  have hφ0 : PowerSeries.constantCoeff φ = 1 := by simp [φ, geomSeriesInt]
  have hφ : IsUnit (PowerSeries.constantCoeff φ) := hφ0 ▸ isUnit_one
  let u : ℤ⟦X⟧ := geomSeriesInt.subst Z
  have hu_inv : (1 - Z) * u = 1 := by
    have h := congrArg (PowerSeries.substAlgHom hZs) one_sub_X_mul_geomSeriesInt
    simpa only [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] using h
  have hZ_lag : Z = PowerSeries.lagrangeSeries φ hφ := by
    refine (PowerSeries.eq_lagrangeSeries_iff φ hφ).mpr ⟨hZ0, ?_⟩
    have hφZ : φ.subst Z = (1 + Z) * u := by
      rw [← PowerSeries.coe_substAlgHom hZs, map_mul, map_add, map_one,
        PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom]
    rw [hφZ, ← mul_assoc, ← hZ_eq, mul_assoc, hu_inv, mul_one]
  have hR₁_eq : primitiveSchroderSeries = 2 * PowerSeries.X * u := by
    rw [← mul_one primitiveSchroderSeries, ← hu_inv, ← mul_assoc, hR₁_mul]
  set m := n - k
  have hm1 : 1 ≤ m := by omega
  have hn_eq : n = k + m := by omega
  have hpow : primitiveSchroderSeries ^ k =
      PowerSeries.C ((2 : ℤ) ^ k) * (PowerSeries.X ^ k * u ^ k) := by
    rw [hR₁_eq, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 by rfl, mul_assoc, mul_pow, mul_pow, ← map_pow]
  have hcoeff1 : (refinedSchroder n k : ℤ) = (2 : ℤ) ^ k * PowerSeries.coeff m (u ^ k) := by
    rw [← coeff_primitiveSchroderSeries_pow, hpow, PowerSeries.coeff_C_mul, hn_eq,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (_root_.Nat.le_add_right k m),
      _root_.Nat.add_sub_cancel_left]
  have hsubst_pow : (geomSeriesInt ^ k).subst Z = u ^ k := by
    rw [← PowerSeries.coe_substAlgHom hZs, map_pow, PowerSeries.coe_substAlgHom]
  have hLB := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ (geomSeriesInt ^ k) hφ (m - 1)
  rw [_root_.Nat.sub_add_cancel hm1, ← hZ_lag, hsubst_pow, nsmul_eq_mul] at hLB
  have hd_pow : d⁄dX (geomSeriesInt ^ k) = PowerSeries.C (k : ℤ) * geomSeriesInt ^ (k + 1) := by
    rw [PowerSeries.derivative_pow, derivative_geomSeriesInt, mul_assoc, ← pow_add,
      show k - 1 + 2 = k + 1 by omega, map_natCast]
  have hprod : d⁄dX (geomSeriesInt ^ k) * φ ^ m =
      PowerSeries.C (k : ℤ) * ((1 + PowerSeries.X) ^ m * geomSeriesInt ^ (n + 1)) := by
    dsimp only [φ]
    rw [hd_pow, mul_pow, mul_assoc]
    congr 1
    rw [mul_left_comm, ← pow_add, show k + 1 + m = n + 1 by omega]
  rw [hprod, PowerSeries.coeff_C_mul] at hLB
  have hconv : PowerSeries.coeff (m - 1) ((1 + PowerSeries.X) ^ m * geomSeriesInt ^ (n + 1)) =
      ∑ p ∈ Finset.Icc 1 m, (m.choose p : ℤ) * ((n - 1 + p).choose (p - 1) : ℤ) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      _root_.Nat.succ_eq_add_one, _root_.Nat.sub_add_cancel hm1]
    refine Finset.sum_bij (fun r _ ↦ m - r)
      (fun r hr ↦ Finset.mem_Icc.mpr
        ⟨by have := Finset.mem_range.mp hr; omega, _root_.Nat.sub_le m r⟩)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂; omega)
      (fun p hp ↦ ⟨m - p, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hp; omega),
        by rw [Finset.mem_Icc] at hp; omega⟩)
      fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    dsimp only
    have hc := by simpa only [map_one] using coeff_C_add_X_pow (1 : ℤ) m r
    rw [hc, ite_eq_left hr.le, one_pow, mul_one, coeff_geomSeriesInt_pow,
      ← _root_.Nat.choose_symm (_root_.Nat.sub_le m r), show m - (m - r) = r by omega,
      show n + (m - 1 - r) = n - 1 + (m - r) by omega,
      show m - 1 - r = m - r - 1 by omega]
  have hZ : ((n - k : ℕ) : ℤ) * (refinedSchroder n k : ℤ) = (2 ^ k * k : ℤ) *
      ∑ p ∈ Finset.Icc 1 (n - k), ((n - k).choose p : ℤ) * ((n - 1 + p).choose (p - 1) : ℤ) := by
    rw [hcoeff1, show (m : ℤ) * ((2 : ℤ) ^ k * PowerSeries.coeff m (u ^ k)) =
      (2 : ℤ) ^ k * ((m : ℤ) * PowerSeries.coeff m (u ^ k)) by ring, hLB, hconv]; ring
  exact_mod_cast hZ

/-- Closed formula for refined Schröder numbers (`1 ≤ k < n`):
`refinedSchroder n k =`
`2 ^ k * k * (∑ p ∈ Icc 1 (n - k), C(n - k, p) * C(n - 1 + p, p - 1)) / (n - k)`. -/
theorem refinedSchroder_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    refinedSchroder n k =
      2 ^ k * k * (∑ p ∈ Finset.Icc 1 (n - k), (n - k).choose p * (n - 1 + p).choose (p - 1)) /
        (n - k) := by
  rw [← mul_refinedSchroder_eq hk hkn, _root_.Nat.mul_div_cancel_left _ (by omega)]

end RefinedSchroderClosedForm

section ConcreteEvaluations

theorem refinedSchroder_one_one : refinedSchroder 1 1 = 2 := by simp

@[simp]
theorem refinedSchroder_two_one : refinedSchroder 2 1 = 2 := by
  rw [refinedSchroder_rec (by omega) le_rfl (by omega)]
  simp [Finset.sum_Icc_succ_top, refinedSchroder_eq_zero_of_lt]

theorem refinedSchroder_two_two : refinedSchroder 2 2 = 4 := by simp

private lemma rs_step {n k rhs : ℕ} (h : 2 * refinedSchroder (n - 1) (k - 1) +
      ∑ p ∈ Finset.Icc k n, refinedSchroder (n - 1) p = rhs)
    (hn : 1 ≤ n := by omega) (hk1 : 1 ≤ k := by omega) (hkn : k ≤ n := by omega) :
    refinedSchroder n k = rhs :=
  (refinedSchroder_rec hn hk1 hkn).trans h

/-- Concrete evaluations of `PaperLib.Combinatorics.refinedSchroder n k` for `1 ≤ k ≤ n ≤ 6`. -/
theorem refinedSchroder_table_le_six :
    refinedSchroder 1 1 = 2 ∧
    refinedSchroder 2 1 = 2 ∧ refinedSchroder 2 2 = 4 ∧
    refinedSchroder 3 1 = 6 ∧ refinedSchroder 3 2 = 8 ∧ refinedSchroder 3 3 = 8 ∧
    refinedSchroder 4 1 = 22 ∧ refinedSchroder 4 2 = 28 ∧
      refinedSchroder 4 3 = 24 ∧ refinedSchroder 4 4 = 16 ∧
    refinedSchroder 5 1 = 90 ∧ refinedSchroder 5 2 = 112 ∧ refinedSchroder 5 3 = 96 ∧
      refinedSchroder 5 4 = 64 ∧ refinedSchroder 5 5 = 32 ∧
    refinedSchroder 6 1 = 394 ∧ refinedSchroder 6 2 = 484 ∧ refinedSchroder 6 3 = 416 ∧
      refinedSchroder 6 4 = 288 ∧ refinedSchroder 6 5 = 160 ∧ refinedSchroder 6 6 = 64 := by
  have h0 := @refinedSchroder_eq_zero_of_lt
  have s32 : refinedSchroder 3 2 = 8 := rs_step (by simp [sum_Icc_succ_top, h0])
  have s31 : refinedSchroder 3 1 = 6 := rs_step (by simp [sum_Icc_succ_top, h0])
  have s43 : refinedSchroder 4 3 = 24 := rs_step (by simp [sum_Icc_succ_top, s32, h0])
  have s42 : refinedSchroder 4 2 = 28 := rs_step (by simp [sum_Icc_succ_top, s31, s32, h0])
  have s41 : refinedSchroder 4 1 = 22 := rs_step (by simp [sum_Icc_succ_top, s31, s32, h0])
  have s54 : refinedSchroder 5 4 = 64 := rs_step (by simp [sum_Icc_succ_top, s43, h0])
  have s53 : refinedSchroder 5 3 = 96 := rs_step (by simp [sum_Icc_succ_top, s42, s43, h0])
  have s52 : refinedSchroder 5 2 = 112 := rs_step (by simp [sum_Icc_succ_top, s41, s42, s43, h0])
  have s51 : refinedSchroder 5 1 = 90 := rs_step (by simp [sum_Icc_succ_top, s41, s42, s43, h0])
  have s65 : refinedSchroder 6 5 = 160 := rs_step (by simp [sum_Icc_succ_top, s54, h0])
  have s64 : refinedSchroder 6 4 = 288 := rs_step (by simp [sum_Icc_succ_top, s53, s54, h0])
  have s63 : refinedSchroder 6 3 = 416 := rs_step (by simp [sum_Icc_succ_top, s52, s53, s54, h0])
  have s62 : refinedSchroder 6 2 = 484 :=
    rs_step (by simp [sum_Icc_succ_top, s51, s52, s53, s54, h0])
  have s61 : refinedSchroder 6 1 = 394 :=
    rs_step (by simp [sum_Icc_succ_top, s51, s52, s53, s54, h0])
  exact ⟨by simp, by simp, by simp, s31, s32, by simp, s41, s42, s43, by simp,
    s51, s52, s53, s54, by simp, s61, s62, s63, s64, s65, by simp⟩

end ConcreteEvaluations

end Combinatorics

namespace Nat

section LargeSchroderIdentitiesAndAsymptotics

/-- Two-term-plus-convolution recurrence for large Schröder numbers (`2 ≤ n`):
`S_n = 3 * S_{n - 1} + ∑ k ∈ Icc 1 (n - 2), S_k * S_{n - k - 1}`. -/
theorem largeSchroder_rec_ge_two {n : ℕ} (hn : 2 ≤ n) :
    _root_.Nat.largeSchroder n =
      3 * _root_.Nat.largeSchroder (n - 1) +
        ∑ k ∈ Finset.Icc 1 (n - 2),
          _root_.Nat.largeSchroder k * _root_.Nat.largeSchroder (n - k - 1) := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    show m + 2 = (m + 1) + 1 by omega, _root_.Nat.largeSchroder_succ (m + 1),
    Finset.Iic_eq_Icc, _root_.Nat.bot_eq_zero, Finset.sum_Icc_succ_top (_root_.Nat.zero_le (m + 1)),
    _root_.Nat.sub_self, _root_.Nat.largeSchroder_zero, mul_one, ← Finset.Ico_succ_right_eq_Icc,
    Order.succ_eq_add_one, ← _root_.Nat.succ_eq_add_one,
    Finset.sum_eq_sum_Ico_succ_bot (_root_.Nat.succ_pos m),
    _root_.Nat.sub_zero, _root_.Nat.largeSchroder_zero, one_mul,
    show Finset.Ico (0 + 1) m.succ = Finset.Icc 1 m by
      ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  have hsum :
      ∑ k ∈ Finset.Icc 1 m, _root_.Nat.largeSchroder k * _root_.Nat.largeSchroder (m.succ - k) =
        ∑ k ∈ Finset.Icc 1 m,
          _root_.Nat.largeSchroder k * _root_.Nat.largeSchroder (m.succ + 1 - k - 1) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 2; omega
  rw [hsum]; ring

/-- Division-free binomial expansion of large Schröder numbers (`1 ≤ n`):
`n * Nat.largeSchroder n = ∑ k ∈ Finset.Icc 1 n, n.choose k * n.choose (k - 1) * 2 ^ k`. -/
theorem mul_largeSchroder_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) :
    n * _root_.Nat.largeSchroder n =
      ∑ k ∈ Finset.Icc 1 n, n.choose k * n.choose (k - 1) * 2 ^ k := by
  let R : ℚ⟦X⟧ := Combinatorics.largeSchroderSeriesInt.map (Int.castRingHom ℚ)
  have hR : R = 1 + PowerSeries.X * R + PowerSeries.X * R ^ 2 := by
    simpa only [R, map_add, map_one, map_mul, map_pow, PowerSeries.map_X] using
      congrArg (PowerSeries.map (Int.castRingHom ℚ)) Combinatorics.largeSchroderSeriesInt_eq
  let U : ℚ⟦X⟧ := R - 1
  have hU0 : PowerSeries.constantCoeff U = 0 := by
    rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]
    simp [Combinatorics.largeSchroderSeriesInt]
  let ψ : ℚ⟦X⟧ := (1 + PowerSeries.X) * (2 + PowerSeries.X)
  have hψ0 : PowerSeries.constantCoeff ψ = 2 := by
    dsimp only [ψ]
    rw [map_mul, map_add, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_X]
    norm_num
  have hψ : IsUnit (PowerSeries.constantCoeff ψ) := hψ0 ▸ isUnit_iff_ne_zero.mpr (by norm_num)
  have hU_eq : U = PowerSeries.lagrangeSeries ψ hψ := by
    refine (PowerSeries.eq_lagrangeSeries_iff ψ hψ).mpr ⟨hU0, ?_⟩
    have hUs : PowerSeries.HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero' hU0
    rw [show ψ.subst U = (1 + U) * (2 + U) by
      rw [← PowerSeries.coe_substAlgHom hUs, map_mul, map_add, map_add, map_one, map_ofNat,
        PowerSeries.coe_substAlgHom hUs, PowerSeries.subst_X hUs]]
    dsimp only [U]; linear_combination hR
  have hLB := PowerSeries.nsmul_coeff_succ_lagrangeSeries ψ hψ (n - 1)
  rw [_root_.Nat.sub_add_cancel hn, ← hU_eq, nsmul_eq_mul] at hLB
  have hLHS :
      ((n : ℕ) : ℚ) * PowerSeries.coeff n U = (n : ℚ) * (_root_.Nat.largeSchroder n : ℚ) := by
    simp [U, R, Combinatorics.largeSchroderSeriesInt, PowerSeries.coeff_one,
      ite_eq_right (by omega : n ≠ 0)]
  have hRHS : PowerSeries.coeff (n - 1) (ψ ^ n) =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℚ) * (n.choose (k - 1) : ℚ) * (2 : ℚ) ^ k := by
    dsimp only [ψ]
    rw [show ((1 + PowerSeries.X) * (2 + PowerSeries.X) : ℚ⟦X⟧) ^ n =
        (PowerSeries.C (1 : ℚ) + PowerSeries.X) ^ n *
          (PowerSeries.C (2 : ℚ) + PowerSeries.X) ^ n by
      rw [map_one, map_ofNat, mul_pow], PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, _root_.Nat.succ_eq_add_one,
      _root_.Nat.sub_add_cancel hn]
    refine Finset.sum_bij (fun a _ ↦ a + 1)
      (fun a ha ↦ Finset.mem_Icc.mpr ⟨_root_.Nat.succ_pos a, Finset.mem_range.mp ha⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩)
      fun a ha ↦ ?_
    rw [Finset.mem_range] at ha; dsimp only
    have hc1 := Combinatorics.coeff_C_add_X_pow (1 : ℚ) n a
    have hc2 := Combinatorics.coeff_C_add_X_pow (2 : ℚ) n (n - 1 - a)
    rw [hc1, hc2, ite_eq_left (by omega), ite_eq_left (by omega), one_pow, mul_one,
      ← _root_.Nat.choose_symm (by omega : a + 1 ≤ n), show n - (a + 1) = n - 1 - a by omega,
      show n - (n - 1 - a) = a + 1 by omega, _root_.Nat.add_sub_cancel]
    ring
  have hQ : ((n * _root_.Nat.largeSchroder n : ℕ) : ℚ) =
      ((∑ k ∈ Finset.Icc 1 n, n.choose k * n.choose (k - 1) * 2 ^ k : ℕ) : ℚ) := by
    push_cast; rw [← hLHS, hLB, hRHS]
  exact_mod_cast hQ

/-- Weighted Narayana expansion of large Schröder numbers (`1 ≤ n`):
`Nat.largeSchroder n = ∑ k ∈ Finset.Icc 1 n, PaperLib.Nat.narayanaNumber n k * 2 ^ k`. -/
theorem largeSchroder_eq_sum_narayana {n : ℕ} (hn : 1 ≤ n) :
    _root_.Nat.largeSchroder n = ∑ k ∈ Finset.Icc 1 n, narayanaNumber n k * 2 ^ k := by
  refine _root_.Nat.eq_of_mul_eq_mul_left hn ?_
  rw [mul_largeSchroder_eq_sum_choose hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [← mul_assoc, mul_narayanaNumber hk.1]

private lemma centralDelannoyNumber_eq_delannoyNumber (n : ℕ) :
    centralDelannoyNumber n = delannoyNumber n n := by
  have h1 : (centralDelannoyNumber n : ℤ) = Combinatorics.weightedDelannoy (1 : ℤ) 1 1 n n := by
    rw [← Combinatorics.centralWeightedDelannoy_def,
      Combinatorics.centralWeightedDelannoy_one_one_one]
  have h2 : Combinatorics.weightedDelannoy (1 : ℤ) 1 1 n n = (delannoyNumber n n : ℤ) := by
    rw [Combinatorics.weightedDelannoy_eq_sum_choose_mul_choose, delannoyNumber_def,
      _root_.Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  exact_mod_cast h1.trans h2

/-- Exact linear relation between large Schröder numbers and central Delannoy numbers (`1 ≤ n`):
`2 * (n + 1) * Nat.largeSchroder n + PaperLib.Nat.delannoyNumber (n - 1) (n - 1) =`
`3 * PaperLib.Nat.delannoyNumber n n`. -/
theorem two_mul_succ_mul_largeSchroder_eq {n : ℕ} (hn : 1 ≤ n) :
    2 * (n + 1) * _root_.Nat.largeSchroder n + delannoyNumber (n - 1) (n - 1) =
      3 * delannoyNumber n n := by
  let R : ℤ⟦X⟧ := Combinatorics.largeSchroderSeriesInt
  let G : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ (centralDelannoyNumber m : ℤ)
  let Q : ℤ⟦X⟧ := 1 - 6 * PowerSeries.X + PowerSeries.X ^ 2
  have hdisc : (1 - PowerSeries.X - 2 * PowerSeries.X * R) ^ 2 = Q := by
    dsimp only [Q]; linear_combination -4 * PowerSeries.X * Combinatorics.largeSchroderSeriesInt_eq
  have hG : Q * G ^ 2 = 1 := by
    simpa only [Q, G] using Combinatorics.centralDelannoyNumber_discSeries_mul_sq (R := ℤ)
  let S : ℤ⟦X⟧ := (1 - PowerSeries.X - 2 * PowerSeries.X * R) * G
  have hS2 : S ^ 2 = 1 := by
    rw [show S ^ 2 = (1 - PowerSeries.X - 2 * PowerSeries.X * R) ^ 2 * G ^ 2 by
      dsimp only [S]; ring, hdisc, hG]
  have hS1 : S = 1 := (sq_eq_one_iff.mp hS2).resolve_right fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    simp [S, G] at hc
  have hRG : 1 - PowerSeries.X - 2 * PowerSeries.X * R = Q * G := by
    have h1 : (1 - PowerSeries.X - 2 * PowerSeries.X * R) * (Q * G ^ 2) =
        1 - PowerSeries.X - 2 * PowerSeries.X * R := by rw [hG, mul_one]
    dsimp only [S] at hS1; linear_combination -h1 + (Q * G) * hS1
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  have hcoeff := congrArg (PowerSeries.coeff (m + 2)) hRG
  have hLHS : PowerSeries.coeff (m + 2) (1 - PowerSeries.X - 2 * PowerSeries.X * R) =
      -2 * (_root_.Nat.largeSchroder (m + 1) : ℤ) := by
    simp only [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega : m + 2 ≠ 0),
      PowerSeries.coeff_X, ite_eq_right (by omega : m + 2 ≠ 1), sub_zero, zero_sub]
    rw [show 2 * PowerSeries.X * R = PowerSeries.X * (PowerSeries.C 2 * R) by rw [map_ofNat]; ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp [R, Combinatorics.largeSchroderSeriesInt]
  have hRHS : PowerSeries.coeff (m + 2) (Q * G) =
      (centralDelannoyNumber (m + 2) : ℤ) -
        6 * (centralDelannoyNumber (m + 1) : ℤ) + (centralDelannoyNumber m : ℤ) := by
    have hsplit : Q * G = G - PowerSeries.C 6 * (PowerSeries.X * G) + PowerSeries.X ^ 2 * G := by
      dsimp only [Q]; rw [map_ofNat]; ring
    rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ m + 2), _root_.Nat.add_sub_cancel]
    simp [G]
  have hcomtet := congrArg (_root_.Nat.cast (R := ℤ)) (centralDelannoyNumber_comtet_recurrence m)
  push_cast at hcomtet
  have hZ : (2 * ((m : ℤ) + 2) * (_root_.Nat.largeSchroder (m + 1) : ℤ) +
      (centralDelannoyNumber m : ℤ)) = 3 * (centralDelannoyNumber (m + 1) : ℤ) := by
    linear_combination -((m : ℤ) + 2) * hcoeff + ((m : ℤ) + 2) * hLHS -
      ((m : ℤ) + 2) * hRHS - hcomtet
  simp only [centralDelannoyNumber_eq_delannoyNumber] at hZ
  exact_mod_cast hZ

/-- Flajolet–Sedgewick asymptotic equivalence for the large Schröder numbers:
`Nat.largeSchroder n ~ (√2 / (2 * √(π * (-4 + 3 * √2)))) * (3 + √8) ^ n / n ^ (3 / 2)`. -/
theorem largeSchroder_isEquivalent :
    (fun n : ℕ ↦ (_root_.Nat.largeSchroder n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (Real.sqrt 2 / (2 * Real.sqrt (Real.pi * (-4 + 3 * Real.sqrt 2)))) *
          (3 + Real.sqrt 8) ^ n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  let D : ℕ → ℝ := fun n ↦ (delannoyNumber n n : ℝ)
  let L : ℝ := 3 + 2 * Real.sqrt 2
  let c₀ : ℝ := 1 / (2 * Real.sqrt Real.pi * Real.sqrt (3 * Real.sqrt 2 - 4))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hp : 0 < 3 * Real.sqrt 2 - 4 := by
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by nlinarith : (4 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2)]
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp only [c₀]
    have := Real.sqrt_pos.mpr Real.pi_pos; have := Real.sqrt_pos.mpr hp; positivity
  have hL_pos : 0 < L := by positivity
  have hD : D ~[atTop] (fun n : ℕ ↦ c₀ / Real.sqrt (n : ℝ) * L ^ n) := by
    refine ((Combinatorics.isEquivalent_centralDelannoySum zero_lt_one
      (zero_lt_two (α := ℝ))).congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right ?_
    · dsimp only [D]
      rw [delannoyNumber_def, Combinatorics.centralDelannoySum_def, min_self, _root_.Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hb : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith
      have hc : Real.sqrt (3 * Real.sqrt 2 - 4) * (1 + Real.sqrt 2) = (2 : ℝ) ^ (1 / 4 : ℝ) :=
        (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
          rw [mul_pow, Real.sq_sqrt hp.le, hb, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; nlinarith
      dsimp only [c₀, L]
      rw [Real.sqrt_one, one_mul, pow_succ, pow_mul, hb, Real.sqrt_mul Real.pi_pos.le, ← hc]
      field_simp [(Real.sqrt_pos.mpr hp).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr (_root_.Nat.cast_pos.mpr hn)).ne',
        (by positivity : (0 : ℝ) < 1 + Real.sqrt 2).ne']
  have hratio : Tendsto (fun n : ℕ ↦ D (n + 1) / D n) atTop (𝓝 L) :=
    Combinatorics.tendsto_succ_div_of_isEquivalent_div_sqrt_mul_pow hc₀_ne hL_pos.ne' hD
  have hratio_inv : Tendsto (fun n : ℕ ↦ D (n - 1) / D n) atTop (𝓝 L⁻¹) := by
    refine ((hratio.inv₀ hL_pos.ne').comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, _root_.Nat.sub_add_cancel hn, inv_div]
  have hLinv : L⁻¹ = 3 - 2 * Real.sqrt 2 :=
    inv_eq_of_mul_eq_one_right (by dsimp only [L]; nlinarith)
  have hpref : Tendsto (fun n : ℕ ↦ (3 - D (n - 1) / D n) / 2) atTop (𝓝 (Real.sqrt 2)) := by
    have hlim := ((tendsto_const_nhds (x := (3 : ℝ))).sub hratio_inv).div_const 2
    rwa [hLinv, show (3 - (3 - 2 * Real.sqrt 2)) / 2 = Real.sqrt 2 by ring] at hlim
  have hpref_eq :
      (fun n : ℕ ↦ (3 - D (n - 1) / D n) / 2) ~[atTop] (fun _ : ℕ ↦ Real.sqrt 2) := by
    refine isEquivalent_of_tendsto_one ?_
    have hdiv := hpref.div_const (Real.sqrt 2)
    rw [div_self (Real.sqrt_pos.mpr zero_lt_two).ne'] at hdiv
    exact hdiv
  have hlin : (fun n : ℕ ↦ (n : ℝ) + 1) ~[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    IsEquivalent.refl.add_isLittleO
      ((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto tendsto_natCast_atTop_atTop)
  have hcomb := (hpref_eq.mul hD).div hlin
  refine (hcomb.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hrel : 2 * ((n : ℝ) + 1) * (_root_.Nat.largeSchroder n : ℝ) + D (n - 1) = 3 * D n := by
      dsimp only [D]; exact_mod_cast two_mul_succ_mul_largeSchroder_eq hn
    have hsub : 3 * D n - D (n - 1) = 2 * ((n : ℝ) + 1) * (_root_.Nat.largeSchroder n : ℝ) := by
      linarith
    have hDn : D n ≠ 0 := (_root_.Nat.cast_pos.mpr (delannoyNumber_pos n n)).ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Pi.div_apply, Pi.mul_apply]
    calc ((3 - D (n - 1) / D n) / 2 * D n) / ((n : ℝ) + 1)
        = (3 * D n - D (n - 1)) / (2 * ((n : ℝ) + 1)) := by field_simp [hDn, hn1]
      _ = (2 * ((n : ℝ) + 1) * (_root_.Nat.largeSchroder n : ℝ)) / (2 * ((n : ℝ) + 1)) := by
          rw [hsub]
      _ = (_root_.Nat.largeSchroder n : ℝ) := by field_simp [hn1]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := _root_.Nat.cast_pos.mpr hn
    have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
        Real.sqrt_sq zero_le_two]
    have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (n : ℝ) * (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hn_pos.ne']; norm_num
    have hsqpi : Real.sqrt (Real.pi * (-4 + 3 * Real.sqrt 2)) =
        Real.sqrt Real.pi * Real.sqrt (3 * Real.sqrt 2 - 4) := by
      rw [Real.sqrt_mul Real.pi_pos.le, show -4 + 3 * Real.sqrt 2 = 3 * Real.sqrt 2 - 4 by ring]
    dsimp only [c₀, L]; simp only [Pi.div_apply, Pi.mul_apply, hs8, hrpow, hsqpi]; ring

/-- Concrete evaluations of `Nat.largeSchroder n` for `0 ≤ n ≤ 6`. -/
theorem largeSchroder_table_le_six :
    _root_.Nat.largeSchroder 0 = 1 ∧ _root_.Nat.largeSchroder 1 = 2 ∧
      _root_.Nat.largeSchroder 2 = 6 ∧ _root_.Nat.largeSchroder 3 = 22 ∧
      _root_.Nat.largeSchroder 4 = 90 ∧ _root_.Nat.largeSchroder 5 = 394 ∧
      _root_.Nat.largeSchroder 6 = 1806 := by
  have h3 : _root_.Nat.largeSchroder 3 = 22 := by rw [largeSchroder_rec_ge_two (by omega)]; simp
  have h4 : _root_.Nat.largeSchroder 4 = 90 := by
    rw [largeSchroder_rec_ge_two (by omega)]; simp [sum_Icc_succ_top, h3]
  have h5 : _root_.Nat.largeSchroder 5 = 394 := by
    rw [largeSchroder_rec_ge_two (by omega)]; simp [sum_Icc_succ_top, h3, h4]
  have h6 : _root_.Nat.largeSchroder 6 = 1806 := by
    rw [largeSchroder_rec_ge_two (by omega)]; simp [sum_Icc_succ_top, h3, h4, h5]
  exact ⟨_root_.Nat.largeSchroder_zero, _root_.Nat.largeSchroder_one,
    _root_.Nat.largeSchroder_two, h3, h4, h5, h6⟩

end LargeSchroderIdentitiesAndAsymptotics

end Nat

end PaperLib

end
