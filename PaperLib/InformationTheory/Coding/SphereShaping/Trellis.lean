module

public import PaperLib.InformationTheory.Coding.Enumerative.Cover
public import PaperLib.InformationTheory.Coding.SphereShaping.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backward Energy Trellis Recursion and Enumerative Coding for Sphere Shaping

This module develops the backward dynamic-programming trellis recursion for state-constrained
sphere-shaping codebooks `PaperLib.InformationTheory.SphereShaping.energyShapedCodebook` and
bridges it to Cover's lexicographic enumerative coding and fixed-rate dyadic distribution matching:

1. **Backward trellis path-count recursion
   (`PaperLib.InformationTheory.SphereShaping.trellisCountAux`,
   `PaperLib.InformationTheory.SphereShaping.trellisCount`)**: dynamic programming computing the
   number `T_n^e` of admissible length-`(N - n)` continuations from trellis state `(n, e)` under
   step-energy constraint `P : ℕ → ℕ → Prop`, together with terminal, one-step recurrence,
   out-of-horizon, inadmissible-state vanishing, and stage-bounded monotonicity laws.
2. **Admissible continuation sets and Fundamental Trellis Counting Theorem
   (`PaperLib.InformationTheory.SphereShaping.trellisContinuationSet`,
   `PaperLib.InformationTheory.SphereShaping.trellisCount_eq_card_continuations`,
   `PaperLib.InformationTheory.SphereShaping.trellisCount_zero_zero_eq_card`)**: exact bijection
   between trellis paths from `(n, e)` and `trellisContinuationSet A N P n e`, specializing at
   `(0, 0)` to `trellisCount A N P 0 0 = (energyShapedCodebook A N P).card`.
3. **Bridge to Cover's enumerative coding and dyadic shaping
   (`PaperLib.InformationTheory.SphereShaping.finWordToListEmb`,
   `PaperLib.InformationTheory.SphereShaping.energyShapedListCodebook`,
   `PaperLib.InformationTheory.SphereShaping.trellisPrefixCount_eq`,
   `PaperLib.InformationTheory.SphereShaping.trellisRankEquiv`,
   `PaperLib.InformationTheory.SphereShaping.dyadicShapingEncoder`)**: list-codebook embedding
   into `List.finsetWordsOfLength A N`, exact prefix-count identity relating
   `prefixCount (energyShapedListCodebook A N P) (List.ofFn p ++ [a])` to
   `trellisCount A N P (n + 1) (finPartialEnergy p n + a ^ 2)`, lexicographic rank equivalence
   `energyShapedCodebook A N P ≃ Fin (trellisCount A N P 0 0)`, and order-preserving `k`-bit dyadic
   encoder `Fin (2 ^ k) ↪ energyShapedCodebook A N P`.
4. **Concrete witnesses**: verified backward trellis counts, root cardinalities, enumerative
   ranks, and dyadic encodings under standard Lean axioms.

## Main declarations

* `PaperLib.InformationTheory.SphereShaping.trellisCountAux`,
  `PaperLib.InformationTheory.SphereShaping.trellisCountAux_def`,
  `PaperLib.InformationTheory.SphereShaping.trellisCountAux_zero`,
  `PaperLib.InformationTheory.SphereShaping.trellisCountAux_succ`,
  `PaperLib.InformationTheory.SphereShaping.trellisCount`,
  `PaperLib.InformationTheory.SphereShaping.trellisCount_def`,
  `PaperLib.InformationTheory.SphereShaping.trellisCount_self`,
  `PaperLib.InformationTheory.SphereShaping.trellisCount_eq_of_lt`,
  `PaperLib.InformationTheory.SphereShaping.trellisCount_eq_zero_of_lt`,
  `PaperLib.InformationTheory.SphereShaping.trellisCount_eq_zero_of_not`,
  `PaperLib.InformationTheory.SphereShaping.trellisCount_mono`,
  `PaperLib.InformationTheory.SphereShaping.trellisCount_mono_alphabet`.
* `PaperLib.InformationTheory.SphereShaping.trellisContinuationSet`,
  `PaperLib.InformationTheory.SphereShaping.trellisContinuationSet_def`,
  `PaperLib.InformationTheory.SphereShaping.mem_trellisContinuationSet_iff`,
  `PaperLib.InformationTheory.SphereShaping.trellisContinuationSet_zero_zero`,
  `PaperLib.InformationTheory.SphereShaping.trellisCount_eq_card_continuations`,
  `PaperLib.InformationTheory.SphereShaping.trellisCount_zero_zero_eq_card`.
* `PaperLib.InformationTheory.SphereShaping.finWordToListEmb`,
  `PaperLib.InformationTheory.SphereShaping.finWordToListEmb_def`,
  `PaperLib.InformationTheory.SphereShaping.finWordToListEmb_apply`,
  `PaperLib.InformationTheory.SphereShaping.energyShapedListCodebook`,
  `PaperLib.InformationTheory.SphereShaping.energyShapedListCodebook_def`,
  `PaperLib.InformationTheory.SphereShaping.mem_energyShapedListCodebook_iff`,
  `PaperLib.InformationTheory.SphereShaping.energyShapedListCodebook_subset_finsetWordsOfLength`,
  `PaperLib.InformationTheory.SphereShaping.card_energyShapedListCodebook`,
  `PaperLib.InformationTheory.SphereShaping.trellisPrefixCount_eq`,
  `PaperLib.InformationTheory.SphereShaping.trellisRankEquiv`,
  `PaperLib.InformationTheory.SphereShaping.trellisRankEquiv_apply`,
  `PaperLib.InformationTheory.SphereShaping.list_ofFn_trellisRankEquiv_symm`,
  `PaperLib.InformationTheory.SphereShaping.trellisRankEquiv_lt_iff`,
  `PaperLib.InformationTheory.SphereShaping.dyadicShapingEncoder`,
  `PaperLib.InformationTheory.SphereShaping.dyadicShapingEncoder_def`,
  `PaperLib.InformationTheory.SphereShaping.trellisRankEquiv_dyadicShapingEncoder`,
  `PaperLib.InformationTheory.SphereShaping.dyadicShapingEncoder_lt_iff`,
  `PaperLib.InformationTheory.SphereShaping.mem_range_dyadicShapingEncoder_iff`.
-/

public section

open InformationTheory

namespace PaperLib.InformationTheory.SphereShaping

/-! ### 1. Backward Trellis Path-Count Recursion -/

section TrellisCount

/-- Auxiliary backward dynamic-programming recursion counting admissible length-`rem` suffix
paths starting from trellis stage `N - rem` and accumulated energy `e`. -/
def trellisCountAux (A : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (N : ℕ) :
    ℕ → ℕ → ℕ
  | 0, e => if P N e then 1 else 0
  | rem + 1, e =>
    if P (N - (rem + 1)) e then ∑ a ∈ A, trellisCountAux A P N rem (e + a ^ 2) else 0

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.trellisCountAux`. -/
theorem trellisCountAux_def (A : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (N rem e : ℕ) :
    trellisCountAux A P N rem e = match rem with
      | 0 => if P N e then 1 else 0
      | r + 1 =>
        if P (N - (r + 1)) e then ∑ a ∈ A, trellisCountAux A P N r (e + a ^ 2) else 0 := by
  cases rem <;> rfl

/-- Base case `rem = 0` of `PaperLib.InformationTheory.SphereShaping.trellisCountAux`. -/
@[simp, grind =]
theorem trellisCountAux_zero (A : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (N e : ℕ) :
    trellisCountAux A P N 0 e = if P N e then 1 else 0 := by
  rfl

/-- Inductive step `rem + 1` of `PaperLib.InformationTheory.SphereShaping.trellisCountAux`. -/
theorem trellisCountAux_succ (A : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (N rem e : ℕ) :
    trellisCountAux A P N (rem + 1) e =
      if P (N - (rem + 1)) e then ∑ a ∈ A, trellisCountAux A P N rem (e + a ^ 2) else 0 := by
  rfl

/-- Backward energy trellis path count `T_n^e` from state `(n, e)` to terminal stage `N`
over alphabet `A` and step-energy predicate `P` (totalized to `0` when `N < n`). -/
def trellisCount (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (n e : ℕ) : ℕ :=
  if n ≤ N then trellisCountAux A P N (N - n) e else 0

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.trellisCount`. -/
theorem trellisCount_def (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (n e : ℕ) :
    trellisCount A N P n e = if n ≤ N then trellisCountAux A P N (N - n) e else 0 := by
  rfl

/-- At the terminal stage `n = N`, `trellisCount A N P N e` is `1` if `P N e` holds and `0`
otherwise. -/
@[simp, grind =]
theorem trellisCount_self (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (e : ℕ) :
    trellisCount A N P N e = if P N e then 1 else 0 := by
  simp [trellisCount_def]

/-- Backward dynamic-programming recurrence for `trellisCount` at stage `n < N`. -/
theorem trellisCount_eq_of_lt (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    {n : ℕ} (hn : n < N) (e : ℕ) :
    trellisCount A N P n e =
      if P n e then ∑ a ∈ A, trellisCount A N P (n + 1) (e + a ^ 2) else 0 := by
  have hnN : n ≤ N := hn.le
  have hn1N : n + 1 ≤ N := hn
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  have hstage : N - ((N - (n + 1)) + 1) = n := by omega
  simp only [trellisCount_def, hnN, ↓reduceIte, hsub, trellisCountAux_succ, hstage]
  by_cases hP : P n e
  · simp only [hP, ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [hn1N, ↓reduceIte]
  · simp only [hP, ↓reduceIte]

/-- Outside the trellis horizon `N < n`, `trellisCount` vanishes identically. -/
theorem trellisCount_eq_zero_of_lt (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    {n : ℕ} (hn : N < n) (e : ℕ) :
    trellisCount A N P n e = 0 := by
  have hnot : ¬ n ≤ N := by omega
  simp only [trellisCount_def, hnot, ↓reduceIte]

/-- At any inadmissible state `(n, e)` where `¬ P n e`, `trellisCount A N P n e = 0`. -/
theorem trellisCount_eq_zero_of_not (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    {n e : ℕ} (hP : ¬ P n e) :
    trellisCount A N P n e = 0 := by
  rcases lt_trichotomy n N with hn | rfl | hn
  · simp only [trellisCount_eq_of_lt A N P hn e, hP, ↓reduceIte]
  · simp only [trellisCount_self, hP, ↓reduceIte]
  · exact trellisCount_eq_zero_of_lt A N P hn e

private lemma trellisCountAux_mono {A : Finset ℕ} {N : ℕ} {P Q : ℕ → ℕ → Prop}
    [DecidableRel P] [DecidableRel Q] (hPQ : ∀ m ≤ N, ∀ e', P m e' → Q m e') :
    ∀ (rem : ℕ), rem ≤ N → ∀ e, trellisCountAux A P N rem e ≤ trellisCountAux A Q N rem e
  | 0, _, e => by
    simp only [trellisCountAux_zero]
    split_ifs with hP hQ hQ
    · exact le_rfl
    · exact absurd (hPQ N le_rfl e hP) hQ
    · exact Nat.zero_le _
    · exact le_rfl
  | rem + 1, hrem, e => by
    simp only [trellisCountAux_succ]
    have hle : N - (rem + 1) ≤ N := Nat.sub_le N (rem + 1)
    split_ifs with hP hQ hQ
    · exact Finset.sum_le_sum fun a _ ↦
        trellisCountAux_mono hPQ rem (by omega) (e + a ^ 2)
    · exact absurd (hPQ (N - (rem + 1)) hle e hP) hQ
    · exact Nat.zero_le _
    · exact le_rfl

/-- Stage-bounded implication `P m e' → Q m e'` for `m ≤ N` implies
`trellisCount A N P n e ≤ trellisCount A N Q n e`. -/
theorem trellisCount_mono {A : Finset ℕ} {N : ℕ} {P Q : ℕ → ℕ → Prop}
    [DecidableRel P] [DecidableRel Q] (hPQ : ∀ m ≤ N, ∀ e', P m e' → Q m e')
    (n e : ℕ) :
    trellisCount A N P n e ≤ trellisCount A N Q n e := by
  rw [trellisCount_def, trellisCount_def]
  split_ifs
  · exact trellisCountAux_mono hPQ (N - n) (Nat.sub_le N n) e
  · exact le_rfl

private lemma trellisCountAux_mono_alphabet {A B : Finset ℕ} (hAB : A ⊆ B) (N : ℕ)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    ∀ (rem e : ℕ), trellisCountAux A P N rem e ≤ trellisCountAux B P N rem e
  | 0, _ => le_rfl
  | rem + 1, e => by
    simp only [trellisCountAux_succ]
    split_ifs
    · exact (Finset.sum_le_sum fun a _ ↦
        trellisCountAux_mono_alphabet hAB N P rem (e + a ^ 2)).trans
        (Finset.sum_le_sum_of_subset hAB)
    · exact le_rfl

/-- Monotonicity of `trellisCount` with respect to subset inclusion `A ⊆ B` of alphabets. -/
theorem trellisCount_mono_alphabet {A B : Finset ℕ} (hAB : A ⊆ B) (N : ℕ)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (n e : ℕ) :
    trellisCount A N P n e ≤ trellisCount B N P n e := by
  rw [trellisCount_def, trellisCount_def]
  split_ifs
  · exact trellisCountAux_mono_alphabet hAB N P (N - n) e
  · exact le_rfl

end TrellisCount

/-! ### 2. Admissible Continuation Sets and Fundamental Trellis Counting Theorem -/

section TrellisCounting

/-- Finite set of admissible length-`(N - n)` continuations `u : Fin (N - n) → ℕ` from trellis
state `(n, e)` whose coordinates belong to `A` and whose shifted partial energies
`e + finPartialEnergy u j` satisfy `P (n + j)` at every step `j : Fin (N - n + 1)`. -/
def trellisContinuationSet (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (n e : ℕ) : Finset (Fin (N - n) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (N - n) ↦ A).filter fun u ↦
    ∀ j : Fin (N - n + 1), P (n + (j : ℕ)) (e + finPartialEnergy u j)

/-- Definitional unfolding of
`PaperLib.InformationTheory.SphereShaping.trellisContinuationSet`. -/
theorem trellisContinuationSet_def (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] (n e : ℕ) :
    trellisContinuationSet A N P n e =
      (Fintype.piFinset fun _ : Fin (N - n) ↦ A).filter fun u ↦
        ∀ j : Fin (N - n + 1), P (n + (j : ℕ)) (e + finPartialEnergy u j) := by
  rfl

/-- Membership characterization of
`PaperLib.InformationTheory.SphereShaping.trellisContinuationSet`. -/
@[grind =]
theorem mem_trellisContinuationSet_iff {A : Finset ℕ} {N : ℕ} {P : ℕ → ℕ → Prop}
    [DecidableRel P] {n e : ℕ} {u : Fin (N - n) → ℕ} :
    u ∈ trellisContinuationSet A N P n e ↔
      (∀ k, u k ∈ A) ∧ ∀ j : Fin (N - n + 1), P (n + (j : ℕ)) (e + finPartialEnergy u j) := by
  simp [trellisContinuationSet_def]

/-- At the root state `(0, 0)`, `trellisContinuationSet A N P 0 0` coincides with
`energyShapedCodebook A N P`. -/
theorem trellisContinuationSet_zero_zero (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] :
    trellisContinuationSet A N P 0 0 = energyShapedCodebook A N P := by
  refine Finset.ext fun (w : Fin N → ℕ) ↦ ?_
  simp only [mem_trellisContinuationSet_iff, mem_energyShapedCodebook_iff, zero_add]
  rfl

private def stepFun {d₁ d₂ : ℕ} (hd : d₁ = d₂ + 1) (a : ℕ) (v : Fin d₂ → ℕ) :
    Fin d₁ → ℕ :=
  fun i ↦ if hi : (i : ℕ) = 0 then a else v ⟨(i : ℕ) - 1, by omega⟩

private def stepEmb {d₁ d₂ : ℕ} (hd : d₁ = d₂ + 1) (a : ℕ) :
    (Fin d₂ → ℕ) ↪ (Fin d₁ → ℕ) where
  toFun := stepFun hd a
  inj' v₁ v₂ h := funext fun k ↦ by
    have hk : (k : ℕ) < d₂ := k.isLt
    have hval := congrFun h ⟨(k : ℕ) + 1, by omega⟩
    have hne : (k : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [stepFun, hne, ↓reduceDIte, Nat.add_sub_cancel] at hval
    exact hval

private lemma stepEmb_zero {d₁ d₂ : ℕ} (hd : d₁ = d₂ + 1) (a : ℕ) (v : Fin d₂ → ℕ)
    (i : Fin d₁) (hi : (i : ℕ) = 0) :
    stepEmb hd a v i = a := by
  change stepFun hd a v i = a
  simp only [stepFun, hi, ↓reduceDIte]

private lemma stepEmb_succ {d₁ d₂ : ℕ} (hd : d₁ = d₂ + 1) (a : ℕ) (v : Fin d₂ → ℕ)
    (i : Fin d₁) (hi : (i : ℕ) ≠ 0) :
    stepEmb hd a v i = v ⟨(i : ℕ) - 1, by omega⟩ := by
  change stepFun hd a v i = v ⟨(i : ℕ) - 1, by omega⟩
  simp only [stepFun, hi, ↓reduceDIte]

private lemma stepEmb_eq_imp_fst {d₁ d₂ : ℕ} (hd : d₁ = d₂ + 1) {a₁ a₂ : ℕ}
    {v₁ v₂ : Fin d₂ → ℕ} (h : stepEmb hd a₁ v₁ = stepEmb hd a₂ v₂) :
    a₁ = a₂ := by
  have h0 := congrFun h ⟨0, by omega⟩
  simpa [stepEmb_zero hd a₁ v₁ ⟨0, by omega⟩ rfl,
    stepEmb_zero hd a₂ v₂ ⟨0, by omega⟩ rfl] using h0

private lemma finPartialEnergy_step {d₁ d₂ : ℕ} (hd : d₁ = d₂ + 1) (a : ℕ)
    (v : Fin d₂ → ℕ) (m : ℕ) :
    finPartialEnergy (stepEmb hd a v) (m + 1) = a ^ 2 + finPartialEnergy v m := by
  rw [finPartialEnergy_def, finPartialEnergy_def]
  let i₀ : Fin d₁ := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi₀ : (if (i₀ : ℕ) < m + 1 then (stepEmb hd a v i₀) ^ 2 else 0) = a ^ 2 := by
    have hstep0 : stepEmb hd a v i₀ = a := stepEmb_zero hd a v i₀ rfl
    simp [i₀, hstep0]
  rw [hi₀]
  congr 1
  refine Finset.sum_bij
    (fun (i : Fin d₁) hi ↦
      (⟨(i : ℕ) - 1, by
        have hne : (i : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hi_lt : (i : ℕ) < d₁ := i.isLt
        omega⟩ : Fin d₂))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    have hne₁ : (i₁ : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
    have hne₂ : (i₂ : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
    have hval : (i₁ : ℕ) - 1 = (i₂ : ℕ) - 1 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro k _
    have hk : (k : ℕ) < d₂ := k.isLt
    refine ⟨⟨(k : ℕ) + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro h
      have h0 : (k : ℕ) + 1 = 0 := (Fin.mk.injEq _ _ _ _).mp h
      omega
    · exact Fin.ext (by simp)
  · intro i hi
    have hne : (i : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hu_eq : stepEmb hd a v i = v ⟨(i : ℕ) - 1, by omega⟩ := stepEmb_succ hd a v i hne
    have hlt : (i : ℕ) < m + 1 ↔ (i : ℕ) - 1 < m := by omega
    rw [hu_eq]
    simp only [hlt]

private lemma card_trellisContinuationSet_aux (A : Finset ℕ) (N : ℕ)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    ∀ (rem n e : ℕ), n ≤ N → N - n = rem →
      (trellisContinuationSet A N P n e).card = trellisCountAux A P N rem e
  | 0, n, e, hn, hrem => by
    rw [trellisCountAux_zero]
    have hnN : n = N := by omega
    split_ifs with hP
    · refine Finset.card_eq_one.mpr ⟨fun _ ↦ 0, ?_⟩
      ext u
      rw [mem_trellisContinuationSet_iff, Finset.mem_singleton]
      constructor
      · intro _
        ext k
        exact absurd k.isLt (by omega)
      · rintro rfl
        refine ⟨fun k ↦ absurd k.isLt (by omega), fun j ↦ ?_⟩
        have hj0 : (j : ℕ) = 0 := by omega
        have he_eq : e + finPartialEnergy (fun _ : Fin (N - n) ↦ 0) j = e := by
          rw [hj0, finPartialEnergy_zero, add_zero]
        have hn_eq : n + (j : ℕ) = N := by omega
        rw [hn_eq, he_eq]
        exact hP
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_)
      rw [mem_trellisContinuationSet_iff] at hu
      have h0 := hu.2 ⟨0, Nat.zero_lt_succ _⟩
      simp only [finPartialEnergy_zero, add_zero] at h0
      rw [hnN] at h0
      exact hP h0
  | rem + 1, n, e, hn, hrem => by
    rw [trellisCountAux_succ]
    have hstage : N - (rem + 1) = n := by omega
    rw [hstage]
    split_ifs with hP
    · have hlt : n < N := by omega
      have hn1 : n + 1 ≤ N := hlt
      have hrem1 : N - (n + 1) = rem := by omega
      have hd : N - n = N - (n + 1) + 1 := by omega
      have hpart : trellisContinuationSet A N P n e =
          A.biUnion fun a ↦
            (trellisContinuationSet A N P (n + 1) (e + a ^ 2)).map (stepEmb hd a) := by
        ext u
        simp only [mem_trellisContinuationSet_iff, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨huA, huP⟩
          let a : ℕ := u ⟨0, by omega⟩
          let v : Fin (N - (n + 1)) → ℕ := fun k ↦ u ⟨(k : ℕ) + 1, by omega⟩
          have hstep_eq : stepEmb hd a v = u := by
            ext i
            have _hi_lt : (i : ℕ) < N - n := i.isLt
            by_cases hi : (i : ℕ) = 0
            · rw [stepEmb_zero hd a v i hi]
              exact congrArg u (Fin.ext hi.symm)
            · rw [stepEmb_succ hd a v i hi]
              refine congrArg u (Fin.ext ?_)
              change (i : ℕ) - 1 + 1 = (i : ℕ)
              omega
          refine ⟨a, huA ⟨0, by omega⟩, v, ⟨fun k ↦ huA ⟨(k : ℕ) + 1, by omega⟩, ?_⟩, hstep_eq⟩
          intro r
          have hr' := huP ⟨(r : ℕ) + 1, by omega⟩
          change P (n + ((r : ℕ) + 1)) (e + finPartialEnergy u ((r : ℕ) + 1)) at hr'
          have hpe : finPartialEnergy u ((r : ℕ) + 1) = a ^ 2 + finPartialEnergy v r := by
            rw [← hstep_eq]
            exact finPartialEnergy_step hd a v r
          have hadd_n : n + ((r : ℕ) + 1) = (n + 1) + (r : ℕ) := by omega
          have hadd_e :
              e + (a ^ 2 + finPartialEnergy v (r : ℕ)) =
                (e + a ^ 2) + finPartialEnergy v (r : ℕ) := by
            omega
          rw [hpe, hadd_n, hadd_e] at hr'
          exact hr'
        · rintro ⟨a, ha, v, ⟨hvA, hvP⟩, rfl⟩
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · by_cases hi : (i : ℕ) = 0
            · rw [stepEmb_zero hd a v i hi]
              exact ha
            · rw [stepEmb_succ hd a v i hi]
              exact hvA _
          · rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
            · rw [hj0, Nat.add_zero, finPartialEnergy_zero, Nat.add_zero]
              exact hP
            · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
              have hr_lt : r < N - (n + 1) + 1 := by omega
              have hrP : P ((n + 1) + r) ((e + a ^ 2) + finPartialEnergy v r) :=
                hvP ⟨r, hr_lt⟩
              have hpe : finPartialEnergy (stepEmb hd a v) (r + 1) =
                  a ^ 2 + finPartialEnergy v r :=
                finPartialEnergy_step hd a v r
              have hadd_n : n + (j : ℕ) = (n + 1) + r := by omega
              have hadd_e : e + finPartialEnergy (stepEmb hd a v) (j : ℕ) =
                  (e + a ^ 2) + finPartialEnergy v r := by
                rw [hr, hpe, Nat.add_assoc]
              rw [hadd_n, hadd_e]
              exact hrP
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.card_map, card_trellisContinuationSet_aux A N P rem (n + 1) (e + a ^ 2)
          hn1 hrem1]
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        rw [Finset.mem_map] at hu₁ hu₂
        obtain ⟨v₁, _, rfl⟩ := hu₁
        obtain ⟨v₂, _, hu₂⟩ := hu₂
        exact hne (stepEmb_eq_imp_fst hd hu₂).symm
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_)
      rw [mem_trellisContinuationSet_iff] at hu
      have h0 := hu.2 ⟨0, Nat.zero_lt_succ _⟩
      simp only [finPartialEnergy_zero, add_zero] at h0
      exact hP h0

/-- Fundamental Trellis Counting Theorem (suffix form): for every `n ≤ N` and `e : ℕ`,
`trellisCount A N P n e` equals `(trellisContinuationSet A N P n e).card`. -/
theorem trellisCount_eq_card_continuations (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] {n : ℕ} (hn : n ≤ N) (e : ℕ) :
    trellisCount A N P n e = (trellisContinuationSet A N P n e).card := by
  simp only [trellisCount_def, hn, ↓reduceIte]
  exact (card_trellisContinuationSet_aux A N P (N - n) n e hn rfl).symm

/-- Fundamental Trellis Counting Theorem (root form): `trellisCount A N P 0 0` equals the
cardinality `(energyShapedCodebook A N P).card` of the constrained codebook. -/
theorem trellisCount_zero_zero_eq_card (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] :
    trellisCount A N P 0 0 = (energyShapedCodebook A N P).card := by
  rw [trellisCount_eq_card_continuations A N P (Nat.zero_le N) 0,
    trellisContinuationSet_zero_zero]

end TrellisCounting

/-! ### 3. Bridge to Cover's Enumerative Coding and Dyadic Distribution Matching -/

section TrellisEnumerative

/-- Canonical embedding `List.ofFn : (Fin N → ℕ) ↪ List ℕ` mapping length-`N` symbol tuples to
lists of length `N`. -/
def finWordToListEmb (N : ℕ) : (Fin N → ℕ) ↪ List ℕ where
  toFun := List.ofFn
  inj' := List.ofFn_injective

/-- Definitional unfolding of
`PaperLib.InformationTheory.SphereShaping.finWordToListEmb`. -/
theorem finWordToListEmb_def (N : ℕ) :
    finWordToListEmb N = ⟨List.ofFn, List.ofFn_injective⟩ := by
  rfl

/-- Evaluation of `PaperLib.InformationTheory.SphereShaping.finWordToListEmb`. -/
@[simp, grind =]
theorem finWordToListEmb_apply (N : ℕ) (w : Fin N → ℕ) :
    finWordToListEmb N w = List.ofFn w := by
  rfl

/-- List-valued image of `energyShapedCodebook A N P` under `finWordToListEmb N`, used to
interface with Cover's enumerative coding over `List ℕ`. -/
def energyShapedListCodebook (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    Finset (List ℕ) :=
  (energyShapedCodebook A N P).map (finWordToListEmb N)

/-- Definitional unfolding of
`PaperLib.InformationTheory.SphereShaping.energyShapedListCodebook`. -/
theorem energyShapedListCodebook_def (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] :
    energyShapedListCodebook A N P = (energyShapedCodebook A N P).map (finWordToListEmb N) := by
  rfl

/-- Membership characterization of
`PaperLib.InformationTheory.SphereShaping.energyShapedListCodebook`. -/
@[grind =]
theorem mem_energyShapedListCodebook_iff {A : Finset ℕ} {N : ℕ} {P : ℕ → ℕ → Prop}
    [DecidableRel P] {x : List ℕ} :
    x ∈ energyShapedListCodebook A N P ↔
      ∃ w ∈ energyShapedCodebook A N P, List.ofFn w = x := by
  simp [energyShapedListCodebook_def]

/-- Every list codeword in `energyShapedListCodebook A N P` has length `N` and all letters in
`A`. -/
theorem energyShapedListCodebook_subset_finsetWordsOfLength
    (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    energyShapedListCodebook A N P ⊆ List.finsetWordsOfLength A N := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := mem_energyShapedListCodebook_iff.mp hx
  rw [List.mem_finsetWordsOfLength]
  refine ⟨List.length_ofFn, fun a ha ↦ ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
  exact (mem_energyShapedCodebook_iff.mp hw).1 k

/-- Mapping `energyShapedCodebook A N P` via `finWordToListEmb N` preserves cardinality. -/
@[simp, grind =]
theorem card_energyShapedListCodebook (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] :
    (energyShapedListCodebook A N P).card = (energyShapedCodebook A N P).card := by
  rw [energyShapedListCodebook_def, Finset.card_map]

private def joinWord {N n : ℕ} (p : Fin n → ℕ) (a : ℕ)
    (v : Fin (N - (n + 1)) → ℕ) : Fin N → ℕ :=
  fun i ↦
    if h1 : (i : ℕ) < n then p ⟨i, h1⟩
    else if h2 : (i : ℕ) = n then a
    else v ⟨(i : ℕ) - (n + 1), by omega⟩

private lemma list_ofFn_joinWord {N n : ℕ} (hn : n < N) (p : Fin n → ℕ) (a : ℕ)
    (v : Fin (N - (n + 1)) → ℕ) :
    List.ofFn (joinWord p a v) = (List.ofFn p ++ [a]) ++ List.ofFn v := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn]
  have hpa_len : (List.ofFn p ++ [a]).length = n + 1 := by simp
  rcases lt_trichotomy i n with h1 | rfl | h3
  · have hi_pa : i < (List.ofFn p ++ [a]).length := by omega
    have hi_p : i < (List.ofFn p).length := by simp [h1]
    rw [List.getElem_append_left hi_pa, List.getElem_append_left hi_p, List.getElem_ofFn]
    simp [joinWord, h1]
  · have hi_pa : i < (List.ofFn p ++ [a]).length := by omega
    have hp_le : (List.ofFn p).length ≤ i := by simp
    rw [List.getElem_append_left hi_pa, List.getElem_append_right hp_le]
    simp [joinWord]
  · have hpa_le : (List.ofFn p ++ [a]).length ≤ i := by omega
    rw [List.getElem_append_right hpa_le, List.getElem_ofFn]
    have hnot1 : ¬ i < n := by omega
    have hnot2 : i ≠ n := by omega
    simp only [joinWord, hnot1, ↓reduceDIte, hnot2]
    exact congrArg v (Fin.ext (by simp [hpa_len]))

private lemma finPartialEnergy_joinWord_of_le {N n : ℕ} (hn : n < N) (p : Fin n → ℕ)
    (a : ℕ) (v : Fin (N - (n + 1)) → ℕ) {m : ℕ} (hm : m ≤ n) :
    finPartialEnergy (joinWord p a v) m = finPartialEnergy p m := by
  rw [finPartialEnergy_def, finPartialEnergy_def]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ (i : ℕ) < n)]
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ (i : ℕ) < n),
        (if (i : ℕ) < m then (joinWord p a v i) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hni : ¬ (i : ℕ) < n := (Finset.mem_filter.mp hi).2
    have hnm : ¬ (i : ℕ) < m := by omega
    simp [hnm]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (i : Fin N) hi ↦ (⟨i, (Finset.mem_filter.mp hi).2⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k _ ↦ by
      have hk : (k : ℕ) < n := k.isLt
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
    fun i hi ↦ ?_
  have hin : (i : ℕ) < n := (Finset.mem_filter.mp hi).2
  simp [joinWord, hin]

private lemma finPartialEnergy_joinWord_of_ge {N n : ℕ} (hn : n < N) (p : Fin n → ℕ)
    (a : ℕ) (v : Fin (N - (n + 1)) → ℕ) {m : ℕ} (hm : n + 1 ≤ m) :
    finPartialEnergy (joinWord p a v) m =
      (finPartialEnergy p n + a ^ 2) + finPartialEnergy v (m - (n + 1)) := by
  rw [finPartialEnergy_def]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ (i : ℕ) < n + 1)]
  have hlow :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < n + 1),
        (if (i : ℕ) < m then (joinWord p a v i) ^ 2 else 0) =
      finPartialEnergy p n + a ^ 2 := by
    have hcongr :
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < n + 1),
          (if (i : ℕ) < m then (joinWord p a v i) ^ 2 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < n + 1),
          (joinWord p a v i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin1 : (i : ℕ) < n + 1 := (Finset.mem_filter.mp hi).2
      have him : (i : ℕ) < m := by omega
      simp [him]
    rw [hcongr]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < n + 1)) (fun i : Fin N ↦ (i : ℕ) < n)]
    congr 1
    · rw [finPartialEnergy_self p]
      refine Finset.sum_bij (fun (i : Fin N) hi ↦
          (⟨i, (Finset.mem_filter.mp hi).2⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ by
          have hk : (k : ℕ) < n := k.isLt
          have hlt_n1 : ((⟨k, by omega⟩ : Fin N) : ℕ) < n + 1 := by
            change (k : ℕ) < n + 1
            omega
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hlt_n1⟩, hk⟩, rfl⟩)
        fun i hi ↦ ?_
      have hin : (i : ℕ) < n := (Finset.mem_filter.mp hi).2
      simp [joinWord, hin]
    · have hsing :
          (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < n + 1)).filter
            (fun i : Fin N ↦ ¬ (i : ℕ) < n) = {⟨n, hn⟩} := by
        ext i
        have _hi_lt : (i : ℕ) < N := i.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hsing, Finset.sum_singleton]
      simp [joinWord]
  have hhigh :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ (i : ℕ) < n + 1),
        (if (i : ℕ) < m then (joinWord p a v i) ^ 2 else 0) =
      finPartialEnergy v (m - (n + 1)) := by
    rw [finPartialEnergy_def]
    refine Finset.sum_bij
      (fun (i : Fin N) hi ↦
        (⟨(i : ℕ) - (n + 1), by
          have hni : ¬ (i : ℕ) < n + 1 := (Finset.mem_filter.mp hi).2
          have _hi_lt : (i : ℕ) < N := i.isLt
          omega⟩ : Fin (N - (n + 1))))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have h1 : ¬ (i₁ : ℕ) < n + 1 := (Finset.mem_filter.mp hi₁).2
        have h2 : ¬ (i₂ : ℕ) < n + 1 := (Finset.mem_filter.mp hi₂).2
        have hv : (i₁ : ℕ) - (n + 1) = (i₂ : ℕ) - (n + 1) := congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun j _ ↦ by
        have hj : (j : ℕ) < N - (n + 1) := j.isLt
        have hnot_lt : ¬ ((⟨(n + 1) + j, by omega⟩ : Fin N) : ℕ) < n + 1 := by
          change ¬ (n + 1) + (j : ℕ) < n + 1
          omega
        exact ⟨⟨(n + 1) + j, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_lt⟩, Fin.ext (by simp)⟩)
      fun i hi ↦ ?_
    have hni : ¬ (i : ℕ) < n + 1 := (Finset.mem_filter.mp hi).2
    have hnot1 : ¬ (i : ℕ) < n := by omega
    have hnot2 : (i : ℕ) ≠ n := by omega
    have hjw : joinWord p a v i = v ⟨(i : ℕ) - (n + 1), by omega⟩ := by
      simp [joinWord, hnot1, hnot2]
    have hlt : (i : ℕ) < m ↔ (i : ℕ) - (n + 1) < m - (n + 1) := by omega
    rw [hjw]
    simp only [hlt]
  rw [hlow, hhigh]

/-- Prefix-count identity: for any admissible prefix `p : Fin n → ℕ` (`n < N`) over `A` and any
next symbol `a ∈ A`, the number of codewords in `energyShapedListCodebook A N P` beginning with
`List.ofFn p ++ [a]` equals `trellisCount A N P (n + 1) (finPartialEnergy p n + a ^ 2)`. -/
theorem trellisPrefixCount_eq (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    {n : ℕ} (hn : n < N) {p : Fin n → ℕ} (hpA : ∀ k, p k ∈ A)
    (hpP : ∀ j : Fin (n + 1), P j (finPartialEnergy p j)) {a : ℕ} (ha : a ∈ A) :
    prefixCount (energyShapedListCodebook A N P) (List.ofFn p ++ [a]) =
      trellisCount A N P (n + 1) (finPartialEnergy p n + a ^ 2) := by
  rw [trellisCount_eq_card_continuations A N P hn (finPartialEnergy p n + a ^ 2),
    prefixCount_def]
  symm
  refine Finset.card_bij (fun v _ ↦ (List.ofFn p ++ [a]) ++ List.ofFn v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvA, hvP⟩ := mem_trellisContinuationSet_iff.mp hv
    rw [Finset.mem_filter]
    refine ⟨mem_energyShapedListCodebook_iff.mpr ⟨joinWord p a v, ?_,
      list_ofFn_joinWord hn p a v⟩, List.prefix_append _ _⟩
    rw [mem_energyShapedCodebook_iff]
    refine ⟨fun i ↦ ?_, fun m ↦ ?_⟩
    · by_cases h1 : (i : ℕ) < n
      · simp [joinWord, h1, hpA]
      · by_cases h2 : (i : ℕ) = n
        · simp [joinWord, h2, ha]
        · simp [joinWord, h1, h2, hvA]
    · have hm_lt : (m : ℕ) < N + 1 := m.isLt
      rcases le_or_gt (m : ℕ) n with hm | hm
      · rw [finPartialEnergy_joinWord_of_le hn p a v hm]
        exact hpP ⟨m, by omega⟩
      · have hm1 : n + 1 ≤ (m : ℕ) := hm
        rw [finPartialEnergy_joinWord_of_ge hn p a v hm1]
        have hr_lt : (m : ℕ) - (n + 1) < N - (n + 1) + 1 := by omega
        have hrP :
            P ((n + 1) + ((m : ℕ) - (n + 1)))
              ((finPartialEnergy p n + a ^ 2) + finPartialEnergy v ((m : ℕ) - (n + 1))) :=
          hvP ⟨(m : ℕ) - (n + 1), hr_lt⟩
        have hm_eq : (n + 1) + ((m : ℕ) - (n + 1)) = (m : ℕ) := by omega
        rwa [hm_eq] at hrP
  · intro v₁ _ v₂ _ heq
    exact List.ofFn_injective (List.append_cancel_left heq)
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hx_mem, suf, hsuf⟩ := hx
    obtain ⟨w, hw, rfl⟩ := mem_energyShapedListCodebook_iff.mp hx_mem
    obtain ⟨hwA, hwP⟩ := mem_energyShapedCodebook_iff.mp hw
    let v : Fin (N - (n + 1)) → ℕ := fun j ↦ w ⟨(n + 1) + (j : ℕ), by omega⟩
    have hw_eq : joinWord p a v = w := by
      ext i
      have hi_lt : (i : ℕ) < N := i.isLt
      by_cases h1 : (i : ℕ) < n
      · have hi_lhs : (i : ℕ) < ((List.ofFn p ++ [a]) ++ suf).length := by
          rw [hsuf, List.length_ofFn]
          exact hi_lt
        have hi_pa : (i : ℕ) < (List.ofFn p ++ [a]).length := by simp; omega
        have hi_p : (i : ℕ) < (List.ofFn p).length := by simp [h1]
        have hget : ((List.ofFn p ++ [a]) ++ suf)[(i : ℕ)]'hi_lhs = w i := by
          simp only [hsuf, List.getElem_ofFn, Fin.eta]
        rw [List.getElem_append_left hi_pa, List.getElem_append_left hi_p,
          List.getElem_ofFn] at hget
        simp [joinWord, h1, hget]
      · by_cases h2 : (i : ℕ) = n
        · have hi_lhs : (i : ℕ) < ((List.ofFn p ++ [a]) ++ suf).length := by
            rw [hsuf, List.length_ofFn]
            exact hi_lt
          have hi_pa : (i : ℕ) < (List.ofFn p ++ [a]).length := by simp; omega
          have hp_le : (List.ofFn p).length ≤ (i : ℕ) := by simp [h2]
          have hget : ((List.ofFn p ++ [a]) ++ suf)[(i : ℕ)]'hi_lhs = w i := by
            simp only [hsuf, List.getElem_ofFn, Fin.eta]
          rw [List.getElem_append_left hi_pa, List.getElem_append_right hp_le] at hget
          have hidx0 : (i : ℕ) - (List.ofFn p).length = 0 := by simp [h2]
          simp only [hidx0, List.getElem_singleton] at hget
          simp [joinWord, h2, hget]
        · have hi_eq : (⟨(n + 1) + ((i : ℕ) - (n + 1)), by omega⟩ : Fin N) = i := by
            apply Fin.ext
            change (n + 1) + ((i : ℕ) - (n + 1)) = (i : ℕ)
            omega
          simp [joinWord, h1, h2, v, hi_eq]
    refine ⟨v, mem_trellisContinuationSet_iff.mpr ⟨fun j ↦ hwA _, fun r ↦ ?_⟩, ?_⟩
    · have _hr_lt : (r : ℕ) < N - (n + 1) + 1 := r.isLt
      have hm_lt : (n + 1) + (r : ℕ) < N + 1 := by omega
      have hmP := hwP ⟨(n + 1) + (r : ℕ), hm_lt⟩
      rw [← hw_eq, finPartialEnergy_joinWord_of_ge hn p a v (by simp)] at hmP
      simpa using hmP
    · rw [← list_ofFn_joinWord hn p a v, hw_eq]

/-- Enumerative rank bijection `energyShapedCodebook A N P ≃ Fin (trellisCount A N P 0 0)`
induced by Cover's lexicographic order isomorphism on `energyShapedListCodebook A N P`. -/
def trellisRankEquiv (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    energyShapedCodebook A N P ≃ Fin (trellisCount A N P 0 0) :=
  let toListEquiv : energyShapedCodebook A N P ≃ energyShapedListCodebook A N P :=
    { toFun := fun w ↦ ⟨List.ofFn w.1, mem_energyShapedListCodebook_iff.mpr ⟨w.1, w.2, rfl⟩⟩
      invFun := fun x ↦
        ⟨fun i ↦ x.1[i.1]'(by
          obtain ⟨w, _, hw⟩ := mem_energyShapedListCodebook_iff.mp x.2
          rw [← hw, List.length_ofFn]
          exact i.isLt), by
          obtain ⟨w, hw, hw_eq⟩ := mem_energyShapedListCodebook_iff.mp x.2
          have hweq :
              (fun i : Fin N ↦ x.1[i.1]'(by rw [← hw_eq, List.length_ofFn]; exact i.isLt)) =
                w := by
            ext i
            simp [← hw_eq]
          rwa [hweq]⟩
      left_inv := fun w ↦ by ext i; simp
      right_inv := fun x ↦ by
        ext1
        obtain ⟨w, _, hw_eq⟩ := mem_energyShapedListCodebook_iff.mp x.2
        simp [← hw_eq] }
  toListEquiv.trans
    ((coverRankOrderIso
        (energyShapedListCodebook_subset_finsetWordsOfLength A N P)).toEquiv.trans
      (Fin.castOrderIso (by
        rw [card_energyShapedListCodebook, trellisCount_zero_zero_eq_card])).toEquiv)

/-- Forward evaluation of `trellisRankEquiv A N P` equals `coverIndex` on
`energyShapedListCodebook A N P`. -/
@[simp, grind =]
theorem trellisRankEquiv_apply (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (w : energyShapedCodebook A N P) :
    (trellisRankEquiv A N P w : ℕ) =
      coverIndex A (energyShapedListCodebook A N P) (List.ofFn w.1) := by
  rw [trellisRankEquiv, Equiv.trans_apply, Equiv.trans_apply]
  simp only [OrderIso.coe_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
    coverRankOrderIso_apply]
  rfl

/-- Inverse evaluation of `trellisRankEquiv A N P` corresponds to `coverDecodeWords` on
`energyShapedListCodebook A N P`. -/
theorem list_ofFn_trellisRankEquiv_symm (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] (r : Fin (trellisCount A N P 0 0)) :
    List.ofFn ((trellisRankEquiv A N P).symm r : Fin N → ℕ) =
      coverDecodeWords A (energyShapedListCodebook A N P) N (r : ℕ) := by
  rw [trellisRankEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply]
  set x := (coverRankOrderIso
    (energyShapedListCodebook_subset_finsetWordsOfLength A N P)).symm
    ((Fin.castOrderIso (by
      rw [card_energyShapedListCodebook, trellisCount_zero_zero_eq_card])).symm r)
  have hx_mem : (x : List ℕ) ∈ energyShapedListCodebook A N P := x.2
  obtain ⟨w, _, hw_eq⟩ := mem_energyShapedListCodebook_iff.mp hx_mem
  have hlen : (x : List ℕ).length = N := by rw [← hw_eq, List.length_ofFn]
  have hof :
      List.ofFn (fun i : Fin N ↦ (x : List ℕ)[i.1]'(by rw [hlen]; exact i.isLt)) =
        (x : List ℕ) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    simp
  change List.ofFn (fun i : Fin N ↦ (x : List ℕ)[i.1]'(by rw [hlen]; exact i.isLt)) = _
  rw [hof]
  simp [x, coverRankOrderIso_symm_apply]

/-- `trellisRankEquiv A N P` strictly preserves lexicographic order on `List.ofFn`. -/
theorem trellisRankEquiv_lt_iff (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (u v : energyShapedCodebook A N P) :
    trellisRankEquiv A N P u < trellisRankEquiv A N P v ↔ List.ofFn u.1 < List.ofFn v.1 := by
  have hsub := energyShapedListCodebook_subset_finsetWordsOfLength A N P
  have hu : List.ofFn u.1 ∈ energyShapedListCodebook A N P :=
    mem_energyShapedListCodebook_iff.mpr ⟨u.1, u.2, rfl⟩
  have hv : List.ofFn v.1 ∈ energyShapedListCodebook A N P :=
    mem_energyShapedListCodebook_iff.mpr ⟨v.1, v.2, rfl⟩
  rw [Fin.lt_def, trellisRankEquiv_apply, trellisRankEquiv_apply]
  exact coverIndex_lt_iff hsub hu hv

/-- Fixed-rate `k`-bit dyadic sphere-shaping encoder embedding `Fin (2 ^ k)` into
`energyShapedCodebook A N P` whenever `2 ^ k ≤ trellisCount A N P 0 0`. -/
def dyadicShapingEncoder (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    {k : ℕ} (hk : 2 ^ k ≤ trellisCount A N P 0 0) :
    Fin (2 ^ k) ↪ energyShapedCodebook A N P :=
  (Fin.castLEEmb hk).trans (trellisRankEquiv A N P).symm.toEmbedding

/-- Definitional unfolding of
`PaperLib.InformationTheory.SphereShaping.dyadicShapingEncoder`. -/
theorem dyadicShapingEncoder_def (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] {k : ℕ} (hk : 2 ^ k ≤ trellisCount A N P 0 0)
    (r : Fin (2 ^ k)) :
    dyadicShapingEncoder A N P hk r = (trellisRankEquiv A N P).symm (Fin.castLE hk r) := by
  rfl

/-- Applying `trellisRankEquiv` to the output of `dyadicShapingEncoder` recovers the input
dyadic index `r`. -/
@[grind =]
theorem trellisRankEquiv_dyadicShapingEncoder (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] {k : ℕ} (hk : 2 ^ k ≤ trellisCount A N P 0 0)
    (r : Fin (2 ^ k)) :
    (trellisRankEquiv A N P (dyadicShapingEncoder A N P hk r) : ℕ) = r := by
  rw [dyadicShapingEncoder_def, Equiv.apply_symm_apply, Fin.val_castLE]

/-- `dyadicShapingEncoder A N P hk` strictly preserves lexicographic order on `List.ofFn`. -/
theorem dyadicShapingEncoder_lt_iff (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] {k : ℕ} (hk : 2 ^ k ≤ trellisCount A N P 0 0)
    (r₁ r₂ : Fin (2 ^ k)) :
    List.ofFn (dyadicShapingEncoder A N P hk r₁).1 <
      List.ofFn (dyadicShapingEncoder A N P hk r₂).1 ↔ r₁ < r₂ := by
  rw [← trellisRankEquiv_lt_iff, Fin.lt_def, trellisRankEquiv_dyadicShapingEncoder,
    trellisRankEquiv_dyadicShapingEncoder, Fin.lt_def]

/-- The range of `dyadicShapingEncoder A N P hk` is the lexicographically initial subcodebook
of codewords with rank `< 2 ^ k`. -/
theorem mem_range_dyadicShapingEncoder_iff (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] {k : ℕ} (hk : 2 ^ k ≤ trellisCount A N P 0 0)
    (w : energyShapedCodebook A N P) :
    w ∈ Set.range (dyadicShapingEncoder A N P hk) ↔ (trellisRankEquiv A N P w : ℕ) < 2 ^ k := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [trellisRankEquiv_dyadicShapingEncoder]
    exact r.isLt
  · intro hlt
    refine ⟨⟨trellisRankEquiv A N P w, hlt⟩, ?_⟩
    rw [dyadicShapingEncoder_def]
    apply (trellisRankEquiv A N P).injective
    rw [Equiv.apply_symm_apply]
    ext
    rfl

end TrellisEnumerative

/-! ### 4. Concrete Finite-Alphabet Trellis Witnesses -/

section Witnesses

/-- Two-step trellis witness over `A = {1, 3}` and `N = 2`: `Emax = 10` yields
`trellisCount = 3` (and `essCodebook` cardinality `3`), whereas `Emax = 2` yields
`trellisCount = 1` (and `essCodebook` cardinality `1`). -/
private theorem trellis_two_step_witness :
    let A : Finset ℕ := {1, 3}
    trellisCount A 2 (essStatePred 10) 0 0 = 3 ∧
      (essCodebook A 2 10).card = 3 ∧
      trellisCount A 2 (essStatePred 2) 0 0 = 1 ∧
      (essCodebook A 2 2).card = 1 := by
  decide

/-- Three-step trellis and dyadic-encoder witness over `oddAmplitudeAlphabet 2 = {1, 3}`,
`N = 3`, and `Emax = 11`: exact backward trellis counts `T_3^3 = T_3^{11} = 1`, `T_2^2 = 2`,
`T_2^{10} = 1`, `T_1^1 = 3`, `T_1^9 = 1`, root cardinality `T_0^0 = 4`, and lexicographic ranks
under `trellisRankEquiv`. -/
private theorem trellis_three_step_witness :
    let A := oddAmplitudeAlphabet 2
    let P := essStatePred 11
    trellisCount A 3 P 3 3 = 1 ∧
      trellisCount A 3 P 3 11 = 1 ∧
      trellisCount A 3 P 2 2 = 2 ∧
      trellisCount A 3 P 2 10 = 1 ∧
      trellisCount A 3 P 1 1 = 3 ∧
      trellisCount A 3 P 1 9 = 1 ∧
      trellisCount A 3 P 0 0 = 4 ∧
      (essCodebook A 3 11).card = 4 ∧
      coverIndex A (energyShapedListCodebook A 3 P) [1, 1, 1] = 0 ∧
      coverIndex A (energyShapedListCodebook A 3 P) [1, 1, 3] = 1 ∧
      coverIndex A (energyShapedListCodebook A 3 P) [1, 3, 1] = 2 ∧
      coverIndex A (energyShapedListCodebook A 3 P) [3, 1, 1] = 3 := by
  decide

end Witnesses

end PaperLib.InformationTheory.SphereShaping
