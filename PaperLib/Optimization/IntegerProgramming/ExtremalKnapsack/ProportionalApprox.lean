module

public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.Basic
public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.Structure
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proportional Approximation Algorithms for Extremal Knapsack

Greedy, sorted-prefix, bounded-enumeration, and FPTAS approximation algorithms for proportional
minimum-cost maximal knapsack packing (`v = w`), proportional maximum-profit minimal knapsack
cover (`v = w`), and unit-value extremal knapsack instances.

## Main declarations

- **Greedy scans & unit-value `n`-approximation**: `Optimization.greedyPack`,
  `Optimization.greedyPack_def`, `Optimization.greedyPack_zero`,
  `Optimization.isMaximalPacking_greedyPack`, `Optimization.greedyCover`,
  `Optimization.greedyCover_def`, `Optimization.greedyCover_zero`,
  `Optimization.isMinimalCover_greedyCover`, `Optimization.unit_maximalPacking_nonempty`,
  `Optimization.one_le_card_of_isMaximalPacking`,
  `Optimization.isPackApprox_unit_of_isMaximalPacking`,
  `Optimization.isPackApprox_greedyPack_unit`, `Optimization.unit_minimalCover_nonempty`,
  `Optimization.one_le_card_of_isMinimalCover`,
  `Optimization.isCoverApprox_unit_of_isMinimalCover`,
  `Optimization.isCoverApprox_greedyCover_unit`.
- **Rank-order helpers & Max Greedy for proportional MaxMin-Cov**: `Optimization.rankLt`,
  `Optimization.rankLt_def`, `Optimization.rankLt_props`, `Optimization.sortRank`,
  `Optimization.sortRank_def`, `Optimization.sortRank_lt`, `Optimization.sortRank_strict`,
  `Optimization.sortInv`, `Optimization.sortInv_def`, `Optimization.sortInv_spec`,
  `Optimization.sortRank_eq_iff_eq_sortInv`, `Optimization.sortInv_injective`,
  `Optimization.maxGreedy`, `Optimization.maxGreedy_def`, `Optimization.maxGreedy_zero`,
  `Optimization.maxGreedy_zero_threshold`, `Optimization.isMinimalCover_maxGreedy`,
  `Optimization.card_maxGreedy_pos`, `Optimization.totalWeight_maxGreedy_ge_frac`,
  `Optimization.isCoverApprox_frac_maxGreedy`, `Optimization.isCoverApprox_two_maxGreedy`,
  `Optimization.maxGreedy_antitone`, `Optimization.tightMaxGreedy_witness`.
- **Proportional MinMax-Pack (`4/3`-approx & FPTAS for LBP)**: `Optimization.betterPack`,
  `Optimization.betterPack_def`, `Optimization.fourThirdsCand`,
  `Optimization.fourThirdsCand_def`, `Optimization.lbpFourThirdsApprox`,
  `Optimization.lbpFourThirdsApprox_def`, `Optimization.lbpFourThirdsApprox_eq_foldl`,
  `Optimization.lbpFourThirdsApprox_zero`, `Optimization.isMaximalPacking_lbpFourThirdsApprox`,
  `Optimization.isPackApprox_lbpFourThirdsApprox`, `Optimization.valLe`,
  `Optimization.valLe_def`, `Optimization.optBest`, `Optimization.optBest_def`,
  `Optimization.fptasDP`, `Optimization.fptasDP_def`, `Optimization.fptasDP_zero`,
  `Optimization.fptasDP_succ`, `Optimization.fptasDP_length`, `Optimization.fptasDP_spec`,
  `Optimization.fptasOuterStep`, `Optimization.fptasOuterStep_def`, `Optimization.lbpFPTAS`,
  `Optimization.lbpFPTAS_def`, `Optimization.lbpFPTAS_eq_foldl`, `Optimization.lbpFPTAS_zero`,
  `Optimization.isMaximalPacking_lbpFPTAS`, `Optimization.isPackApprox_lbpFPTAS`.
-/

public section

namespace Optimization

/-! ### Section 1: Greedy Scans and Unit-Value `n`-Approximation -/

section GreedyAndUnit

/-- Greedy forward insertion scan over `Fin n`: inserts each item `i` in index order whenever
`totalWeight w acc + w i ≤ c`. -/
def greedyPack {n : ℕ} (w : Fin n → ℕ) (c : ℕ) : Finset (Fin n) :=
  (List.finRange n).foldl
    (fun acc i ↦ if totalWeight w acc + w i ≤ c then insert i acc else acc) ∅

/-- Definitional unfolding lemma for `Optimization.greedyPack`. -/
lemma greedyPack_def {n : ℕ} (w : Fin n → ℕ) (c : ℕ) :
    greedyPack w c = (List.finRange n).foldl
      (fun acc i ↦ if totalWeight w acc + w i ≤ c then insert i acc else acc) ∅ := by
  unfold greedyPack; rfl

/-- On zero items, `greedyPack` returns `∅`. -/
@[simp, grind =] lemma greedyPack_zero (w : Fin 0 → ℕ) (c : ℕ) : greedyPack w c = ∅ := by
  simp [greedyPack_def]

private lemma foldl_greedyPack_spec {n : ℕ} (w : Fin n → ℕ) (c : ℕ) :
    ∀ (L : List (Fin n)) (acc : Finset (Fin n)), totalWeight w acc ≤ c →
      let res := L.foldl (fun s i ↦ if totalWeight w s + w i ≤ c then insert i s else s) acc
      acc ⊆ res ∧ totalWeight w res ≤ c ∧ ∀ j ∈ L, j ∉ res → c < totalWeight w res + w j := by
  intro L; induction L with
  | nil => exact fun acc h ↦ ⟨Finset.Subset.rfl, h, fun _ hj ↦ by simp at hj⟩
  | cons i L ih =>
    intro acc hacc; dsimp only [List.foldl_cons]
    let acc' := if totalWeight w acc + w i ≤ c then insert i acc else acc
    have hsub' : acc ⊆ acc' := by
      dsimp only [acc']; split_ifs <;> [exact Finset.subset_insert i acc; exact Finset.Subset.rfl]
    have hacc' : totalWeight w acc' ≤ c := by
      dsimp only [acc']; split_ifs with hle
      · by_cases hi : i ∈ acc
        · rwa [Finset.insert_eq_of_mem hi]
        · rwa [totalWeight_insert w hi, add_comm]
      · exact hacc
    obtain ⟨hsub, hres, hex⟩ := ih acc' hacc'
    refine ⟨hsub'.trans hsub, hres, fun j hj hjres ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl | hjL
    · have : c < totalWeight w acc + w j := by
        by_contra hle; rw [not_lt] at hle
        exact hjres (hsub (by dsimp only [acc']; rw [ite_eq_left hle]; simp))
      have := totalWeight_subset_le w (hsub'.trans hsub); dsimp only [acc'] at this; omega
    · exact hex j hjL hjres

/-- For every `w : Fin n → ℕ` and `c : ℕ`, `greedyPack w c` produces a maximal packing for `c`. -/
theorem isMaximalPacking_greedyPack {n : ℕ} (w : Fin n → ℕ) (c : ℕ) :
    IsMaximalPacking w c (greedyPack w c) := by
  have h := foldl_greedyPack_spec w c (List.finRange n) ∅ (by simp)
  rw [greedyPack_def]; exact ⟨h.2.1, fun j hj ↦ h.2.2 j (List.mem_finRange j) hj⟩

/-- Greedy deletion scan over `Fin n`: starting from `Finset.univ`, removes each item `i` in index
order whenever `d ≤ totalWeight w (acc.erase i)`. -/
def greedyCover {n : ℕ} (w : Fin n → ℕ) (d : ℕ) : Finset (Fin n) :=
  (List.finRange n).foldl
    (fun acc i ↦ if d ≤ totalWeight w (acc.erase i) then acc.erase i else acc) Finset.univ

/-- Definitional unfolding lemma for `Optimization.greedyCover`. -/
lemma greedyCover_def {n : ℕ} (w : Fin n → ℕ) (d : ℕ) :
    greedyCover w d = (List.finRange n).foldl
      (fun acc i ↦ if d ≤ totalWeight w (acc.erase i) then acc.erase i else acc) Finset.univ := by
  unfold greedyCover; rfl

/-- On zero items, `greedyCover` returns `∅`. -/
@[simp, grind =] lemma greedyCover_zero (w : Fin 0 → ℕ) (d : ℕ) : greedyCover w d = ∅ := by
  simp [greedyCover_def]

private lemma foldl_greedyCover_spec {n : ℕ} (w : Fin n → ℕ) (d : ℕ) :
    ∀ (L : List (Fin n)) (acc : Finset (Fin n)), d ≤ totalWeight w acc →
      let res := L.foldl (fun s i ↦ if d ≤ totalWeight w (s.erase i) then s.erase i else s) acc
      res ⊆ acc ∧ d ≤ totalWeight w res ∧ ∀ j ∈ L, j ∈ res → totalWeight w (res.erase j) < d := by
  intro L; induction L with
  | nil => exact fun acc h ↦ ⟨Finset.Subset.rfl, h, fun _ hj ↦ by simp at hj⟩
  | cons i L ih =>
    intro acc hacc; dsimp only [List.foldl_cons]
    let acc' := if d ≤ totalWeight w (acc.erase i) then acc.erase i else acc
    have hsub' : acc' ⊆ acc := by
      dsimp only [acc']; split_ifs <;> [exact Finset.erase_subset i acc; exact Finset.Subset.rfl]
    have hacc' : d ≤ totalWeight w acc' := by dsimp only [acc']; split_ifs <;> assumption
    obtain ⟨hsub, hres, hmin⟩ := ih acc' hacc'
    refine ⟨hsub.trans hsub', hres, fun j hj hjres ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl | hjL
    · have hlt : totalWeight w (acc.erase j) < d := by
        by_contra hle; rw [not_lt] at hle
        exact Finset.notMem_erase j acc (by
          have hm := hsub hjres; dsimp only [acc'] at hm; rwa [ite_eq_left hle] at hm)
      exact lt_of_le_of_lt
        (totalWeight_subset_le w (Finset.erase_subset_erase j (hsub.trans hsub'))) hlt
    · exact hmin j hjL hjres

/-- Whenever `d ≤ totalWeight w Finset.univ`, `greedyCover w d` returns a minimal cover
for `d`. -/
theorem isMinimalCover_greedyCover {n : ℕ} (w : Fin n → ℕ) (d : ℕ)
    (hd : d ≤ totalWeight w Finset.univ) : IsMinimalCover w d (greedyCover w d) := by
  have h := foldl_greedyCover_spec w d (List.finRange n) Finset.univ hd
  rw [greedyCover_def]; exact ⟨h.2.1, fun j hj ↦ h.2.2 j (List.mem_finRange j) hj⟩

/-- Under nontrivial capacity (`∃ i, w i ≤ c`), every maximal packing `P` is nonempty. -/
theorem unit_maximalPacking_nonempty {ι : Type*} (w : ι → ℕ) {c : ℕ} (hex : ∃ i, w i ≤ c)
    {P : Finset ι} (hP : IsMaximalPacking w c P) : P.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hP
  obtain ⟨i, hi⟩ := hex; have := hP.2 i (Finset.notMem_empty i); simp at this; omega

/-- Under nontrivial capacity (`∃ i, w i ≤ c`), every maximal packing `P` satisfies
`1 ≤ (P.card : ℝ)`. -/
theorem one_le_card_of_isMaximalPacking {ι : Type*} (w : ι → ℕ) {c : ℕ} (hex : ∃ i, w i ≤ c)
    {P : Finset ι} (hP : IsMaximalPacking w c P) : (1 : ℝ) ≤ (P.card : ℝ) := by
  exact_mod_cast Finset.one_le_card.mpr (unit_maximalPacking_nonempty w hex hP)

/-- For unit costs `v = fun _ ↦ 1` and `∃ i, w i ≤ c`, every maximal packing `P` is an
`(Fintype.card ι)`-approximation for `optMinMaxPack`. -/
theorem isPackApprox_unit_of_isMaximalPacking {ι : Type*} [Fintype ι] (w : ι → ℕ) {c : ℕ}
    (hex : ∃ i, w i ≤ c) {P : Finset ι} (hP : IsMaximalPacking w c P) :
    IsPackApprox w (fun _ ↦ (1 : ℝ)) c (Fintype.card ι) P := by
  refine (isPackApprox_iff _ _ _ _ _).mpr ⟨hP, ?_⟩
  have hopt : (1 : ℝ) ≤ optMinMaxPack w (fun _ ↦ (1 : ℝ)) c := by
    rw [optMinMaxPack_def]; refine le_csInf ⟨_, P, hP, rfl⟩ fun _ ⟨Q, hQ, hx⟩ ↦ ?_
    rw [← hx, totalValue_def]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact one_le_card_of_isMaximalPacking w hex hQ
  have hval : totalValue (fun _ ↦ (1 : ℝ)) P ≤ (Fintype.card ι : ℝ) := by
    rw [totalValue_def]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_univ P
  nlinarith [show (0 : ℝ) ≤ (Fintype.card ι : ℝ) from Nat.cast_nonneg _]

/-- For unit costs `v = fun _ ↦ 1` and `∃ i, w i ≤ c`, `greedyPack w c` is an
`n`-approximation. -/
theorem isPackApprox_greedyPack_unit {n : ℕ} (w : Fin n → ℕ) {c : ℕ} (hex : ∃ i, w i ≤ c) :
    IsPackApprox w (fun _ ↦ (1 : ℝ)) c n (greedyPack w c) := by
  simpa using isPackApprox_unit_of_isMaximalPacking w hex (isMaximalPacking_greedyPack w c)

/-- Under positive threshold `0 < d`, every minimal cover `C` is nonempty. -/
theorem unit_minimalCover_nonempty {ι : Type*} [DecidableEq ι] (w : ι → ℕ) {d : ℕ} (hd0 : 0 < d)
    {C : Finset ι} (hC : IsMinimalCover w d C) : C.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hC
  have := hC.1; rw [totalWeight_empty] at this; omega

/-- Under positive threshold `0 < d`, every minimal cover `C` has `1 ≤ (C.card : ℝ)`. -/
theorem one_le_card_of_isMinimalCover {ι : Type*} [DecidableEq ι] (w : ι → ℕ) {d : ℕ}
    (hd0 : 0 < d) {C : Finset ι} (hC : IsMinimalCover w d C) : (1 : ℝ) ≤ (C.card : ℝ) := by
  exact_mod_cast Finset.one_le_card.mpr (unit_minimalCover_nonempty w hd0 hC)

/-- For unit profits `v = fun _ ↦ 1` and `0 < d`, every minimal cover `C` is an
`(Fintype.card ι)`-approximation for `optMaxMinCover`. -/
theorem isCoverApprox_unit_of_isMinimalCover {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
    {d : ℕ} (hd0 : 0 < d) {C : Finset ι} (hC : IsMinimalCover w d C) :
    IsCoverApprox w (fun _ ↦ (1 : ℝ)) d (Fintype.card ι) C := by
  refine (isCoverApprox_iff _ _ _ _ _).mpr ⟨hC, ?_⟩
  have hopt : optMaxMinCover w (fun _ ↦ (1 : ℝ)) d ≤ (Fintype.card ι : ℝ) := by
    rw [optMaxMinCover_def]; refine csSup_le ⟨_, C, hC, rfl⟩ fun _ ⟨Q, _, hx⟩ ↦ ?_
    rw [← hx, totalValue_def]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_univ Q
  have hCcard : (1 : ℝ) ≤ totalValue (fun _ ↦ (1 : ℝ)) C := by
    rw [totalValue_def]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact one_le_card_of_isMinimalCover w hd0 hC
  nlinarith [show (0 : ℝ) ≤ (Fintype.card ι : ℝ) from Nat.cast_nonneg _]

/-- For unit profits `v = fun _ ↦ 1` and `0 < d ≤ totalWeight w Finset.univ`, `greedyCover w d` is
an `n`-approximate minimal cover. -/
theorem isCoverApprox_greedyCover_unit {n : ℕ} (w : Fin n → ℕ) {d : ℕ} (hd0 : 0 < d)
    (hd : d ≤ totalWeight w Finset.univ) :
    IsCoverApprox w (fun _ ↦ (1 : ℝ)) d n (greedyCover w d) := by
  simpa using isCoverApprox_unit_of_isMinimalCover w hd0 (isMinimalCover_greedyCover w d hd)

end GreedyAndUnit

/-! ### Section 2: Rank-Order Sorting and Max Greedy for Proportional MaxMin-Cov -/

section MaxGreedy

/-- Strict stable weight order on `Fin n`: ascending when `asc = true`, descending otherwise,
breaking ties by smaller index. -/
def rankLt (asc : Bool) {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) : Bool :=
  if asc then decide (w a < w b ∨ (w a = w b ∧ a < b))
  else decide (w b < w a ∨ (w b = w a ∧ a < b))

/-- Definitional unfolding lemma for `Optimization.rankLt`. -/
lemma rankLt_def (asc : Bool) {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) :
    rankLt asc w a b =
      if asc then decide (w a < w b ∨ (w a = w b ∧ a < b))
      else decide (w b < w a ∨ (w b = w a ∧ a < b)) := by
  unfold rankLt; rfl

/-- Irreflexivity, transitivity, trichotomy, and weight monotonicity of `Optimization.rankLt`. -/
lemma rankLt_props (asc : Bool) {n : ℕ} (w : Fin n → ℕ) :
    (∀ a, rankLt asc w a a = false) ∧
    (∀ {a b c}, rankLt asc w a b = true → rankLt asc w b c = true → rankLt asc w a c = true) ∧
    (∀ a b, a = b ∨ rankLt asc w a b = true ∨ rankLt asc w b a = true) ∧
    (∀ {a b}, rankLt asc w a b = true → if asc then w a ≤ w b else w b ≤ w a) :=
  ⟨fun a ↦ by cases asc <;> simp [rankLt],
    fun hab hbc ↦ by cases asc <;> simp only [rankLt, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq, Fin.lt_def] at hab hbc ⊢ <;> omega,
    fun a b ↦ by cases asc <;> simp only [rankLt, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq, Fin.ext_iff, Fin.lt_def] <;> omega,
    fun h ↦ by cases asc <;> simp only [rankLt, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at h ⊢ <;> omega⟩

/-- Stable rank of item `i : Fin n` under `Optimization.rankLt asc w`. -/
def sortRank (asc : Bool) {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j ↦ rankLt asc w j i = true).card

/-- Definitional unfolding lemma for `Optimization.sortRank`. -/
lemma sortRank_def (asc : Bool) {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    sortRank asc w i = (Finset.univ.filter fun j ↦ rankLt asc w j i = true).card := by
  unfold sortRank; rfl

/-- Strict upper bound `sortRank asc w i < n`. -/
lemma sortRank_lt (asc : Bool) {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    sortRank asc w i < n := by
  refine (Finset.card_lt_card
    (Finset.ssubset_univ_iff.mpr fun heq ↦ ?_)).trans_eq (Fintype.card_fin n)
  have hi : i ∈ Finset.univ.filter (fun j ↦ rankLt asc w j i = true) :=
    heq.symm ▸ Finset.mem_univ i
  rw [Finset.mem_filter] at hi
  exact Bool.false_ne_true (((rankLt_props asc w).1 i).symm.trans hi.2)

/-- Strict order monotonicity of `Optimization.sortRank` with respect to `Optimization.rankLt`. -/
lemma sortRank_strict (asc : Bool) {n : ℕ} (w : Fin n → ℕ) {a b : Fin n}
    (hab : rankLt asc w a b = true) : sortRank asc w a < sortRank asc w b :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rankLt_props asc w).2.1 (Finset.mem_filter.mp hj).2
      hab⟩, fun heq ↦ by
    have ha : a ∈ Finset.univ.filter (fun j ↦ rankLt asc w j b = true) := by simp [hab]
    rw [← heq] at ha; simp [(rankLt_props asc w).1] at ha⟩)

private def sortRankFin (asc : Bool) {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : Fin n :=
  ⟨sortRank asc w i, sortRank_lt asc w i⟩

private lemma sortRankFin_injective (asc : Bool) {n : ℕ} (w : Fin n → ℕ) :
    Function.Injective (sortRankFin asc w) := fun a b hab ↦ by
  rcases (rankLt_props asc w).2.2.1 a b with rfl | h | h
  exacts [rfl, absurd (congrArg Fin.val hab) (ne_of_lt (sortRank_strict asc w h)),
    absurd (congrArg Fin.val hab).symm (ne_of_lt (sortRank_strict asc w h))]

/-- Inverse stable sorting lookup: returns the unique item `i : Fin n` with
`sortRank asc w i = r.1`. -/
def sortInv (asc : Bool) {n : ℕ} (w : Fin n → ℕ) (r : Fin n) : Fin n :=
  (List.finRange n).foldl (fun acc i ↦ if sortRank asc w i = r.1 then i else acc) r

/-- Definitional unfolding lemma for `Optimization.sortInv`. -/
lemma sortInv_def (asc : Bool) {n : ℕ} (w : Fin n → ℕ) (r : Fin n) :
    sortInv asc w r =
      (List.finRange n).foldl (fun acc i ↦ if sortRank asc w i = r.1 then i else acc) r := by
  unfold sortInv; rfl

/-- `sortInv asc w r` has stable rank `r.1`. -/
lemma sortInv_spec (asc : Bool) {n : ℕ} (w : Fin n → ℕ) (r : Fin n) :
    sortRank asc w (sortInv asc w r) = r.1 := by
  obtain ⟨i₀, hi₀⟩ := (Finite.injective_iff_bijective.mp (sortRankFin_injective asc w)).2 r
  have hfold : ∀ (L : List (Fin n)) (init : Fin n), (i₀ ∈ L ∨ sortRank asc w init = r.1) →
      sortRank asc w (L.foldl (fun acc i ↦ if sortRank asc w i = r.1 then i else acc) init) =
        r.1 := by
    intro L; induction L with
    | nil => exact fun _ h ↦ h.resolve_left (by simp)
    | cons a L ih =>
      intro init h; rw [List.foldl_cons]; refine ih _ ?_
      rcases h with ha | hi
      · rcases List.mem_cons.mp ha with rfl | hmem
        · right; have h0 : sortRank asc w i₀ = r.1 := congrArg Fin.val hi₀
          rw [ite_eq_left h0]; exact h0
        · exact Or.inl hmem
      · right; split_ifs <;> assumption
  exact hfold (List.finRange n) r (Or.inl (List.mem_finRange i₀))

/-- Characterization of `sortRank asc w i = r.1` via `i = sortInv asc w r`. -/
theorem sortRank_eq_iff_eq_sortInv (asc : Bool) {n : ℕ} (w : Fin n → ℕ) (i r : Fin n) :
    sortRank asc w i = r.1 ↔ i = sortInv asc w r :=
  ⟨fun h ↦ sortRankFin_injective asc w (Fin.ext (h.trans (sortInv_spec asc w r).symm)),
    fun h ↦ h ▸ sortInv_spec asc w r⟩

/-- Injectivity of `Optimization.sortInv asc w`. -/
theorem sortInv_injective (asc : Bool) {n : ℕ} (w : Fin n → ℕ) :
    Function.Injective (sortInv asc w) :=
  fun r₁ r₂ h ↦ Fin.ext (by rw [← sortInv_spec asc w r₁, h, sortInv_spec asc w r₂])

private def sortEquiv (asc : Bool) {n : ℕ} (w : Fin n → ℕ) : Fin n ≃ Fin n :=
  ⟨sortRankFin asc w, sortInv asc w,
    fun i ↦ sortRankFin_injective asc w (Fin.ext (sortInv_spec asc w (sortRankFin asc w i))),
    fun r ↦ Fin.ext (sortInv_spec asc w r)⟩

private lemma sortEquiv_mono {n : ℕ} (w : Fin n → ℕ) :
    Monotone (w ∘ (sortEquiv true w).symm) := by
  intro r₁ r₂ hr; rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · refine (rankLt_props true w).2.2.2 ?_
    rcases (rankLt_props true w).2.2.1 (sortInv true w r₁) (sortInv true w r₂) with heq | h | h
    · have h1 := sortInv_spec true w r₁; rw [heq, sortInv_spec] at h1; omega
    · exact h
    · have h2 := sortRank_strict true w h; rw [sortInv_spec, sortInv_spec] at h2
      rw [Fin.lt_def] at hlt; omega

private lemma weight_le_totalWeight_of_mem {n : ℕ} (w : Fin n → ℕ) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) : w i ≤ totalWeight w S := by
  have h := totalWeight_subset_le w (Finset.singleton_subset_iff.mpr hi)
  rwa [totalWeight_singleton] at h

private lemma totalValue_nat_eq_totalWeight {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) :
    totalValue (fun i ↦ (w i : ℝ)) S = (totalWeight w S : ℝ) := by
  simp [totalWeight_def, totalValue_def]

/-- Max Greedy algorithm for proportional maximum-profit minimal knapsack cover (`v = w`):
selects every item `i` whose predecessors in nonincreasing weight order (ties broken by smaller
index) have total weight strictly less than `d`. -/
def maxGreedy {n : ℕ} (w : Fin n → ℕ) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    totalWeight w (Finset.univ.filter fun j : Fin n ↦ w i < w j ∨ (w i = w j ∧ j < i)) < d

/-- Definitional unfolding lemma for `Optimization.maxGreedy`. -/
lemma maxGreedy_def {n : ℕ} (w : Fin n → ℕ) (d : ℕ) :
    maxGreedy w d = Finset.univ.filter fun i : Fin n ↦
      totalWeight w (Finset.univ.filter fun j : Fin n ↦ w i < w j ∨ (w i = w j ∧ j < i)) < d := by
  unfold maxGreedy; rfl

/-- On zero items, `maxGreedy` returns `∅`. -/
@[simp, grind =] lemma maxGreedy_zero (w : Fin 0 → ℕ) (d : ℕ) : maxGreedy w d = ∅ := by
  simp [maxGreedy_def]

/-- For threshold `d = 0`, `maxGreedy` returns `∅`. -/
@[simp, grind =] lemma maxGreedy_zero_threshold {n : ℕ} (w : Fin n → ℕ) : maxGreedy w 0 = ∅ := by
  ext i; simp [maxGreedy_def]

private lemma mem_maxGreedy_iff {n : ℕ} (w : Fin n → ℕ) (d : ℕ) (i : Fin n) :
    i ∈ maxGreedy w d ↔
      totalWeight w (Finset.univ.filter fun j ↦ rankLt false w j i = true) < d := by
  simp [maxGreedy_def, rankLt]

private lemma maxGreedy_props {n : ℕ} (w : Fin n → ℕ) {d : ℕ}
    (hd : d ≤ totalWeight w Finset.univ) :
    IsMinimalCover w d (maxGreedy w d) ∧ ∀ a ∈ maxGreedy w d, ∀ b ∉ maxGreedy w d, w b ≤ w a := by
  set C := maxGreedy w d; obtain ⟨_, htr, htri, hwt⟩ := rankLt_props false w
  have hord : ∀ a ∈ C, ∀ b ∉ C, rankLt false w a b = true := fun a ha b hb ↦ by
    rw [mem_maxGreedy_iff] at ha hb; rcases htri a b with rfl | hab | hba
    exacts [absurd ha hb, hab, by
      have := totalWeight_subset_le w (S := Finset.univ.filter fun k ↦ rankLt false w k b = true)
        (T := Finset.univ.filter fun k ↦ rankLt false w k a = true) fun k hk ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr (Finset.mem_filter.mp hk).2 hba⟩
      omega]
  have hcov : d ≤ totalWeight w C := by
    by_contra hlt; rw [not_le] at hlt
    have hne : (Finset.univ \ C).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      rw [Finset.Subset.antisymm (Finset.subset_univ _)
        (Finset.sdiff_eq_empty_iff_subset.mp hemp)] at hlt; omega
    obtain ⟨b, hbmem, hbmin⟩ := Finset.exists_mem_eq_inf' hne (sortRank false w)
    have hsub : (Finset.univ.filter fun j ↦ rankLt false w j b = true) ⊆ C := fun j hj ↦ by
      by_contra hjC; have h1 := sortRank_strict false w (Finset.mem_filter.mp hj).2
      have h2 := Finset.inf'_le (sortRank false w) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjC⟩)
      rw [hbmin] at h2; omega
    have := totalWeight_subset_le w hsub
    exact (Finset.mem_sdiff.mp hbmem).2 ((mem_maxGreedy_iff w d b).mpr (by omega))
  refine ⟨⟨hcov, fun j hjC ↦ ?_⟩, fun a ha b hb ↦ by simpa using hwt (hord a ha b hb)⟩
  obtain ⟨a, haC, hamax⟩ := Finset.exists_mem_eq_sup' ⟨j, hjC⟩ (sortRank false w)
  have hsub_a : C.erase a ⊆ Finset.univ.filter fun k ↦ rankLt false w k a = true := fun k hk ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases htri k a with rfl | h1 | h2
    · exact absurd rfl (Finset.mem_erase.mp hk).1
    · exact h1
    · have h1 := sortRank_strict false w h2
      have h3 := Finset.le_sup' (sortRank false w) (Finset.mem_erase.mp hk).2
      rw [hamax] at h3; omega
  have ha_er := lt_of_le_of_lt (totalWeight_subset_le w hsub_a) ((mem_maxGreedy_iff w d a).mp haC)
  have hwa_le : w a ≤ w j := by
    rcases htri j a with rfl | h1 | h2
    · exact le_rfl
    · simpa using hwt h1
    · have h1 := sortRank_strict false w h2
      have h3 := Finset.le_sup' (sortRank false w) hjC; rw [hamax] at h3; omega
  rw [totalWeight_erase w hjC]; rw [totalWeight_erase w haC] at ha_er
  have hwj := weight_le_totalWeight_of_mem w hjC; have hwa := weight_le_totalWeight_of_mem w haC
  omega

/-- Whenever `d ≤ totalWeight w Finset.univ`, `maxGreedy w d` returns a minimal cover for `d`. -/
theorem isMinimalCover_maxGreedy {n : ℕ} (w : Fin n → ℕ) (d : ℕ)
    (hd : d ≤ totalWeight w Finset.univ) : IsMinimalCover w d (maxGreedy w d) :=
  (maxGreedy_props w hd).1

/-- When `0 < d ≤ totalWeight w Finset.univ`, `maxGreedy w d` is nonempty (`0 < card`). -/
theorem card_maxGreedy_pos {n : ℕ} (w : Fin n → ℕ) {d : ℕ} (hd0 : 0 < d)
    (hd : d ≤ totalWeight w Finset.univ) : 0 < (maxGreedy w d).card :=
  Finset.card_pos.mpr (unit_minimalCover_nonempty w hd0 (isMinimalCover_maxGreedy w d hd))

/-- Parametric approximation bound for `maxGreedy`: when `d ≤ totalWeight w Finset.univ` and
`t := (maxGreedy w d).card` is positive,
`optMaxMinCover w (fun i ↦ (w i : ℝ)) d * t / (t + 1) ≤ totalWeight w (maxGreedy w d)`. -/
theorem totalWeight_maxGreedy_ge_frac {n : ℕ} (w : Fin n → ℕ) {d : ℕ}
    (hd : d ≤ totalWeight w Finset.univ) (ht : 0 < (maxGreedy w d).card) :
    optMaxMinCover w (fun i ↦ (w i : ℝ)) d * ((maxGreedy w d).card : ℝ) /
        ((maxGreedy w d).card + 1 : ℝ) ≤ (totalWeight w (maxGreedy w d) : ℝ) := by
  set C := maxGreedy w d; set t := C.card
  obtain ⟨Copt, hCopt, hvopt⟩ := exists_isMinimalCover_eq_optMaxMinCoverNat w w d hd
  have hnat : t * optMaxMinCoverNat w w d ≤ (t + 1) * totalWeight w C := by
    rw [← hvopt]; change t * totalWeight w Copt ≤ (t + 1) * totalWeight w C
    by_cases hcard : Copt.card ≤ t
    · have hleC : totalWeight w Copt ≤ totalWeight w C := by
        by_cases hTC : (Copt \ C).Nonempty
        · have hCT : (C \ Copt).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
            have hc := Finset.card_sdiff_add_card_inter Copt C
            rw [Finset.inter_comm,
              Finset.inter_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp hemp)] at hc
            have := Finset.card_pos.mpr hTC; omega
          obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' hCT w
          have h1 : totalWeight w (Copt \ C) ≤ (Copt \ C).card * w a₀ := by
            rw [totalWeight_def]; simpa [Finset.sum_const] using
              Finset.sum_le_sum (s := Copt \ C) (f := w) (g := fun _ ↦ w a₀) fun b hb ↦
                (maxGreedy_props w hd).2 a₀
                  (Finset.mem_sdiff.mp ha₀).1 b (Finset.mem_sdiff.mp hb).2
          have h2 : (C \ Copt).card * w a₀ ≤ totalWeight w (C \ Copt) := by
            rw [totalWeight_def]; simpa [Finset.sum_const] using
              Finset.sum_le_sum (s := C \ Copt) (f := fun _ ↦ w a₀) (g := w)
                fun a ha ↦ hmin ▸ Finset.inf'_le w ha
          have hT := Finset.card_sdiff_add_card_inter Copt C
          have hC := Finset.card_sdiff_add_card_inter C Copt; rw [Finset.inter_comm] at hC
          have := le_trans h1 (le_trans (Nat.mul_le_mul_right (w a₀) (by omega)) h2)
          have hspT := Finset.sum_sdiff (f := w) (Finset.inter_subset_left (s₁ := Copt) (s₂ := C))
          have hspC := Finset.sum_sdiff (f := w) (Finset.inter_subset_left (s₁ := C) (s₂ := Copt))
          rw [Finset.sdiff_inter_self_left] at hspT hspC; rw [Finset.inter_comm C Copt] at hspC
          change totalWeight w (Copt \ C) + totalWeight w (Copt ∩ C) = totalWeight w Copt at hspT
          change totalWeight w (C \ Copt) + totalWeight w (Copt ∩ C) = totalWeight w C at hspC
          omega
        · exact totalWeight_subset_le w
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hTC))
      exact (Nat.mul_le_mul_left t hleC).trans (Nat.mul_le_mul_right _ (Nat.le_succ t))
    · obtain ⟨j₀, hj₀, hj₀min⟩ :=
        Finset.exists_mem_eq_inf' (s := Copt) (Finset.card_pos.mp (by omega)) w
      have hlow : (t + 1) * w j₀ ≤ totalWeight w Copt := by
        rw [totalWeight_def]
        have hle' : Copt.card * w j₀ ≤ ∑ i ∈ Copt, w i := by
          simpa [Finset.sum_const] using Finset.sum_le_sum (s := Copt) (f := fun _ ↦ w j₀)
            (g := w) fun k hk ↦ hj₀min ▸ Finset.inf'_le w hk
        exact (Nat.mul_le_mul_right _ (by omega : t + 1 ≤ Copt.card)).trans hle'
      have her : totalWeight w Copt - w j₀ < d := by
        simpa [totalWeight_erase w hj₀] using hCopt.2 j₀ hj₀
      have hwle := weight_le_totalWeight_of_mem w hj₀
      have hdle : d ≤ totalWeight w C := (isMinimalCover_maxGreedy w d hd).1
      have h1 : totalWeight w Copt ≤ totalWeight w C + w j₀ := by omega
      nlinarith
  rw [← natCast_optMaxMinCoverNat w w d hd]
  have hnat_r : ((t * optMaxMinCoverNat w w d : ℕ) : ℝ) ≤
      (((t + 1) * totalWeight w C : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hnat_r
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)).mpr (by linarith)

/-- Parametric `((t + 1) / t)`-approximation theorem for `maxGreedy` in `IsCoverApprox`. -/
theorem isCoverApprox_frac_maxGreedy {n : ℕ} (w : Fin n → ℕ) {d : ℕ}
    (hd : d ≤ totalWeight w Finset.univ) (ht : 0 < (maxGreedy w d).card) :
    IsCoverApprox w (fun i ↦ (w i : ℝ)) d
      (((maxGreedy w d).card + 1 : ℝ) / (maxGreedy w d).card) (maxGreedy w d) := by
  refine (isCoverApprox_iff _ _ _ _ _).mpr ⟨isMinimalCover_maxGreedy w d hd, ?_⟩
  have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (maxGreedy w d).card + 1)).mp
    (totalWeight_maxGreedy_ge_frac w hd ht)
  rw [totalValue_nat_eq_totalWeight]
  calc optMaxMinCover w (fun i ↦ (w i : ℝ)) d
      ≤ ((totalWeight w (maxGreedy w d) : ℝ) * ((maxGreedy w d).card + 1)) /
          (maxGreedy w d).card := (le_div_iff₀ (Nat.cast_pos.mpr ht)).mpr hmul
    _ = ((maxGreedy w d).card + 1 : ℝ) / (maxGreedy w d).card *
          (totalWeight w (maxGreedy w d) : ℝ) := by ring

/-- Factor-`2` approximation theorem for `maxGreedy` on proportional MaxMin-Cov (`v = w`). -/
theorem isCoverApprox_two_maxGreedy {n : ℕ} (w : Fin n → ℕ) {d : ℕ}
    (hd : d ≤ totalWeight w Finset.univ) :
    IsCoverApprox w (fun i ↦ (w i : ℝ)) d 2 (maxGreedy w d) := by
  by_cases hd0 : d = 0
  · subst hd0; refine (isCoverApprox_iff _ _ _ _ _).mpr ⟨isMinimalCover_maxGreedy w 0 hd, ?_⟩
    obtain ⟨C, hC, hv⟩ := exists_isMinimalCover_eq_optMaxMinCover w (fun i ↦ (w i : ℝ)) 0 hd
    obtain rfl : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have := hC.2 j hj; omega
    rw [← hv, maxGreedy_zero_threshold, totalValue_empty]; norm_num
  · have ht : 0 < (maxGreedy w d).card := card_maxGreedy_pos w (Nat.pos_of_ne_zero hd0) hd
    have hfrac := (isCoverApprox_iff _ _ _ _ _).mp (isCoverApprox_frac_maxGreedy w hd ht)
    refine (isCoverApprox_iff _ _ _ _ _).mpr ⟨hfrac.1, hfrac.2.trans ?_⟩
    have ht1 : (1 : ℝ) ≤ (maxGreedy w d).card := by exact_mod_cast ht
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr ht)).mpr (by linarith))
      (totalValue_nonneg (fun i ↦ Nat.cast_nonneg (w i)) _)

/-- When `w` is already antitone and `0 < d ≤ totalWeight w Finset.univ`, `maxGreedy w d`
selects the shortest nonempty prefix `Finset.univ.filter (· ≤ t₀)` covering `d`. -/
theorem maxGreedy_antitone {n : ℕ} {w : Fin n → ℕ} (hw : Antitone w) {d : ℕ} (hd0 : 0 < d)
    (hd : d ≤ totalWeight w Finset.univ) :
    ∃ t₀ : Fin n, maxGreedy w d = Finset.univ.filter (fun i : Fin n ↦ i ≤ t₀) ∧
      d ≤ totalWeight w (Finset.univ.filter (fun i : Fin n ↦ i ≤ t₀)) ∧
      ∀ j < t₀, totalWeight w (Finset.univ.filter (fun i : Fin n ↦ i ≤ j)) < d := by
  have hiff : ∀ i : Fin n, i ∈ maxGreedy w d ↔ totalWeight w (prefixFin i) < d := fun i ↦ by
    rw [mem_maxGreedy_iff]
    have hset : (Finset.univ.filter fun j ↦ rankLt false w j i = true) = prefixFin i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prefixFin, rankLt,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      refine ⟨fun h ↦ h.elim (fun hlt ↦ by
          by_contra hle; exact absurd (hw (not_lt.mp hle)) (by omega)) And.right,
        fun hj ↦ (eq_or_lt_of_le (hw (le_of_lt hj))).elim (fun e ↦ Or.inr ⟨e, hj⟩) Or.inl⟩
    rw [hset]
  have hne : (maxGreedy w d).Nonempty := Finset.card_pos.mp (card_maxGreedy_pos w hd0 hd)
  set t₀ := (maxGreedy w d).max' hne
  have hdown : ∀ a b : Fin n, a ≤ b → b ∈ maxGreedy w d → a ∈ maxGreedy w d := fun a b hab hb ↦ by
    rw [hiff] at hb ⊢
    exact lt_of_le_of_lt (totalWeight_subset_le w fun k hk ↦
      mem_prefixFin.mpr (lt_of_lt_of_le (mem_prefixFin.mp hk) hab)) hb
  have heq : maxGreedy w d = Finset.univ.filter (fun i : Fin n ↦ i ≤ t₀) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.le_max' _ i, fun hi ↦ hdown i t₀ hi (Finset.max'_mem _ hne)⟩
  refine ⟨t₀, heq, by have := (isMinimalCover_maxGreedy w d hd).1; rwa [heq] at this,
    fun j hj ↦ ?_⟩
  have hpw := (hiff ⟨j.1 + 1, lt_of_le_of_lt (Fin.lt_def.mp hj) t₀.2⟩).mp
    (hdown _ t₀ (Fin.mk_le_mk.mpr (Fin.lt_def.mp hj)) (Finset.max'_mem _ hne))
  refine lt_of_le_of_lt (le_of_eq (congrArg (totalWeight w) ?_)) hpw
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prefixFin,
    Fin.le_def, Fin.lt_def]; omega

/-- Asymptotic tightness family for `maxGreedy`: for every `N ≥ 3` on `w = ![N, N - 1, N - 1]`
and `d = N`, `maxGreedy w N` picks `{0}` of weight `N`, whereas `{1, 2}` is a minimal cover of
weight `2 * N - 2`, showing the approximation ratio approaches `2` as `N → ∞`. -/
theorem tightMaxGreedy_witness {N : ℕ} (hN : 3 ≤ N) :
    let w : Fin 3 → ℕ := ![N, N - 1, N - 1]
    Antitone w ∧ IsMinimalCover w N (maxGreedy w N) ∧ maxGreedy w N = {0} ∧
    totalWeight w (maxGreedy w N) = N ∧ IsMinimalCover w N {1, 2} ∧
    totalWeight w {1, 2} = 2 * N - 2 ∧
    (2 * N - 2 : ℝ) ≤ optMaxMinCover w (fun i ↦ (w i : ℝ)) N := by
  intro w
  have hwanti : Antitone w := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢
  have hsum_ge : N ≤ totalWeight w Finset.univ := by
    simp [totalWeight_def, Fin.sum_univ_three, w]; omega
  obtain ⟨t₀, ht₀_eq, _, ht₀_lt⟩ := maxGreedy_antitone hwanti (by omega) hsum_ge
  have ht₀_0 : t₀ = 0 := by
    by_contra hne; have hlt0 := ht₀_lt 0 (Fin.pos_of_ne_zero hne)
    rw [show Finset.univ.filter (fun i : Fin 3 ↦ i ≤ 0) = {0} by ext i; fin_cases i <;> simp,
      totalWeight_singleton] at hlt0; simp [w] at hlt0
  have hmax_eq : maxGreedy w N = {0} := by rw [ht₀_eq, ht₀_0]; ext i; fin_cases i <;> simp
  have h12w : totalWeight w {1, 2} = 2 * N - 2 := by
    rw [totalWeight_insert w (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      totalWeight_singleton]; simp [w]; omega
  have h12 : IsMinimalCover w N {1, 2} := (isMinimalCover_iff _ _ _).mpr ⟨by omega, fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hj2
    · rw [Finset.erase_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
        totalWeight_singleton]; simp [w]; omega
    · rw [Finset.mem_singleton.mp hj2, show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by
        ext i; fin_cases i <;> simp, totalWeight_singleton]; simp [w]; omega⟩
  have hopt_ge : (2 * N - 2 : ℝ) ≤ optMaxMinCover w (fun i ↦ (w i : ℝ)) N := by
    have hle := le_optMaxMinCover_of_isMinimalCover w (fun i ↦ (w i : ℝ)) N h12
    rw [totalValue_nat_eq_totalWeight, h12w, Nat.cast_sub (by omega)] at hle
    push_cast at hle; linarith
  exact ⟨hwanti, isMinimalCover_maxGreedy w N hsum_ge, hmax_eq,
    by rw [hmax_eq, totalWeight_singleton]; rfl, h12, h12w, hopt_ge⟩

end MaxGreedy

/-! ### Section 3: Proportional MinMax-Pack (`4/3`-Approximation and FPTAS for LBP) -/

section ProportionalPackingApprox

/-- Replaces maximal-packing candidate `best` with `cand` when `cand` is a maximal packing
for `c` of strictly smaller total weight. -/
def betterPack {n : ℕ} (w : Fin n → ℕ) (c : ℕ)
    (best cand : Finset (Fin n)) : Finset (Fin n) :=
  if totalWeight w cand ≤ c ∧ (∀ j ∉ cand, c < totalWeight w cand + w j) ∧
      totalWeight w cand < totalWeight w best then cand else best

/-- Definitional unfolding lemma for `Optimization.betterPack`. -/
lemma betterPack_def {n : ℕ} (w : Fin n → ℕ) (c : ℕ) (best cand : Finset (Fin n)) :
    betterPack w c best cand =
      if totalWeight w cand ≤ c ∧ (∀ j ∉ cand, c < totalWeight w cand + w j) ∧
          totalWeight w cand < totalWeight w best then cand else best := by
  unfold betterPack; rfl

private lemma betterPack_spec {n : ℕ} (w : Fin n → ℕ) (c : ℕ) (best cand : Finset (Fin n))
    (hbest : IsMaximalPacking w c best) :
    IsMaximalPacking w c (betterPack w c best cand) ∧
    totalWeight w (betterPack w c best cand) ≤ totalWeight w best ∧
    (IsMaximalPacking w c cand →
      totalWeight w (betterPack w c best cand) ≤ totalWeight w cand) := by
  dsimp only [betterPack]; split_ifs with h
  · exact ⟨⟨h.1, h.2.1⟩, le_of_lt h.2.2, fun _ ↦ le_rfl⟩
  · refine ⟨hbest, le_rfl, fun hc ↦ ?_⟩; by_contra hlt; exact h ⟨hc.1, hc.2, not_le.mp hlt⟩

private lemma foldl_betterPack_spec {α : Type*} {n : ℕ} (w : Fin n → ℕ) (c : ℕ)
    (cand : α → Finset (Fin n)) :
    ∀ (L : List α) (init : Finset (Fin n)), IsMaximalPacking w c init →
      let res := L.foldl (fun best t ↦ betterPack w c best (cand t)) init
      IsMaximalPacking w c res ∧ totalWeight w res ≤ totalWeight w init ∧
      ∀ t ∈ L, IsMaximalPacking w c (cand t) → totalWeight w res ≤ totalWeight w (cand t) := by
  intro L; induction L with
  | nil => exact fun init h ↦ ⟨h, le_rfl, fun _ ht ↦ by simp at ht⟩
  | cons a L ih =>
    intro init hinit; rw [List.foldl_cons]
    have hst := betterPack_spec w c init (cand a) hinit; obtain ⟨h1, h2, h3⟩ := ih _ hst.1
    refine ⟨h1, h2.trans hst.2.1, fun t ht hc ↦ ?_⟩
    rcases List.mem_cons.mp ht with rfl | hm
    exacts [h2.trans (hst.2.2 hc), h3 t hm hc]

/-- `4/3`-approximation for the Lazy Bureaucrat Problem (`v = w`): takes the minimum-weight
maximal packing among `greedyPack w c` and all nondecreasing first-excluded candidates with at
most three suffix items. -/
def lbpFourThirdsApprox {n : ℕ} (w : Fin n → ℕ) (c : ℕ) : Finset (Fin n) :=
  let rank (i : Fin n) :=
    (Finset.univ.filter fun j : Fin n ↦ w j < w i ∨ (w j = w i ∧ j < i)).card
  let B₁ := n + 1; let B₃ := B₁ * B₁ * B₁
  (List.range (n * B₁ ^ 3)).foldl (fun best t ↦
    let k₀ := t / B₃; let rem := t % B₃
    let cand := Finset.univ.filter fun i : Fin n ↦
      let r := rank i
      r < k₀ ∨ (k₀ < r ∧ (r = rem / (B₁ * B₁) ∨ r = (rem / B₁) % B₁ ∨ r = rem % B₁))
    if totalWeight w cand ≤ c ∧ (∀ j ∉ cand, c < totalWeight w cand + w j) ∧
        totalWeight w cand < totalWeight w best then cand else best) (greedyPack w c)

/-- Definitional unfolding lemma for `Optimization.lbpFourThirdsApprox`. -/
lemma lbpFourThirdsApprox_def {n : ℕ} (w : Fin n → ℕ) (c : ℕ) :
    lbpFourThirdsApprox w c =
      let rank (i : Fin n) :=
        (Finset.univ.filter fun j : Fin n ↦ w j < w i ∨ (w j = w i ∧ j < i)).card
      let B₁ := n + 1; let B₃ := B₁ * B₁ * B₁
      (List.range (n * B₁ ^ 3)).foldl (fun best t ↦
        let k₀ := t / B₃; let rem := t % B₃
        let cand := Finset.univ.filter fun i : Fin n ↦
          let r := rank i
          r < k₀ ∨ (k₀ < r ∧ (r = rem / (B₁ * B₁) ∨ r = (rem / B₁) % B₁ ∨ r = rem % B₁))
        if totalWeight w cand ≤ c ∧ (∀ j ∉ cand, c < totalWeight w cand + w j) ∧
            totalWeight w cand < totalWeight w best then cand else best) (greedyPack w c) := by
  unfold lbpFourThirdsApprox; rfl

/-- On zero items, `lbpFourThirdsApprox` returns `∅`. -/
@[simp, grind =] lemma lbpFourThirdsApprox_zero (w : Fin 0 → ℕ) (c : ℕ) :
    lbpFourThirdsApprox w c = ∅ := by simp [lbpFourThirdsApprox_def]

/-- Candidate packing decoded from mixed-radix index `t`: all items of ascending rank `< k₀`
together with up to three suffix items of rank `> k₀` encoded in base `n + 1`. -/
def fourThirdsCand {n : ℕ} (w : Fin n → ℕ) (t : ℕ) : Finset (Fin n) :=
  let B₁ := n + 1; let B₃ := B₁ * B₁ * B₁; let k₀ := t / B₃; let rem := t % B₃
  Finset.univ.filter fun i : Fin n ↦
    let r := sortRank true w i
    r < k₀ ∨ (k₀ < r ∧ (r = rem / (B₁ * B₁) ∨ r = (rem / B₁) % B₁ ∨ r = rem % B₁))

/-- Definitional unfolding lemma for `Optimization.fourThirdsCand`. -/
lemma fourThirdsCand_def {n : ℕ} (w : Fin n → ℕ) (t : ℕ) :
    fourThirdsCand w t =
      let B₁ := n + 1; let B₃ := B₁ * B₁ * B₁; let k₀ := t / B₃; let rem := t % B₃
      Finset.univ.filter fun i : Fin n ↦
        let r := sortRank true w i
        r < k₀ ∨ (k₀ < r ∧ (r = rem / (B₁ * B₁) ∨ r = (rem / B₁) % B₁ ∨ r = rem % B₁)) := by
  unfold fourThirdsCand; rfl

/-- Fold form of `Optimization.lbpFourThirdsApprox` using `betterPack` and `fourThirdsCand`. -/
lemma lbpFourThirdsApprox_eq_foldl {n : ℕ} (w : Fin n → ℕ) (c : ℕ) :
    lbpFourThirdsApprox w c =
      (List.range (n * (n + 1) ^ 3)).foldl
        (fun best t ↦ betterPack w c best (fourThirdsCand w t)) (greedyPack w c) := by
  unfold lbpFourThirdsApprox betterPack fourThirdsCand sortRank rankLt; rfl

/-- For all `w : Fin n → ℕ` and `c : ℕ`, `lbpFourThirdsApprox w c` returns a maximal packing. -/
theorem isMaximalPacking_lbpFourThirdsApprox {n : ℕ} (w : Fin n → ℕ) (c : ℕ) :
    IsMaximalPacking w c (lbpFourThirdsApprox w c) :=
  (foldl_betterPack_spec w c (fourThirdsCand w) _ _ (isMaximalPacking_greedyPack w c)).1

private lemma greedyPack_eq_univ_of_sum_le {n : ℕ} (w : Fin n → ℕ) {c : ℕ}
    (hc : totalWeight w Finset.univ ≤ c) : greedyPack w c = Finset.univ := by
  by_contra hne
  obtain ⟨j, hj⟩ : (Finset.univ \ greedyPack w c).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hne (Finset.Subset.antisymm (Finset.subset_univ _) (Finset.sdiff_eq_empty_iff_subset.mp h))
  have hjnot := (Finset.mem_sdiff.mp hj).2
  have hgt := (isMaximalPacking_greedyPack w c).2 j hjnot
  have hsub := totalWeight_subset_le w (Finset.subset_univ (insert j (greedyPack w c)))
  rw [totalWeight_insert w hjnot] at hsub; omega

private lemma totalWeight_image_equiv {n : ℕ} (w : Fin n → ℕ) (σ : Fin n ≃ Fin n)
    (Q : Finset (Fin n)) : totalWeight w (Q.image σ) = totalWeight (w ∘ σ) Q := by
  simp [totalWeight_def, Finset.sum_image (fun a _ b _ hab ↦ σ.injective hab)]

private lemma isMaximalPacking_image_equiv {n : ℕ} (w : Fin n → ℕ) (σ : Fin n ≃ Fin n)
    (c : ℕ) (Q : Finset (Fin n)) :
    IsMaximalPacking w c (Q.image σ) ↔ IsMaximalPacking (w ∘ σ) c Q := by
  rw [isMaximalPacking_iff, isMaximalPacking_iff, totalWeight_image_equiv]
  refine ⟨fun ⟨hle, hex⟩ ↦ ⟨hle, fun j hj ↦ hex (σ j) fun h ↦ ?_⟩,
      fun ⟨hle, hex⟩ ↦ ⟨hle, fun j hj ↦ ?_⟩⟩
  · obtain ⟨r, hr, hrj⟩ := Finset.mem_image.mp h; exact hj (σ.injective hrj ▸ hr)
  · simpa using hex (σ.symm j) fun h ↦ hj (Finset.mem_image.mpr ⟨_, h, σ.apply_symm_apply j⟩)

private lemma optPack_decomp {n : ℕ} {w : Fin n → ℕ} {c : ℕ} {P : Finset (Fin n)}
    (hP : IsMaximalPacking w c P) (hPun : P ≠ Finset.univ) :
    let σ := (sortEquiv true w).symm; let Q := P.image σ.symm
    ∃ k₀ : Fin n, k₀ ∉ Q ∧ prefixFin k₀ ⊆ Q ∧ Q.image σ = P ∧
      let pref := (prefixFin k₀).image (sortInv true w)
      let T := (Q ∩ suffixFin k₀).image σ
      totalWeight w P = totalWeight w pref + totalWeight w T ∧
      c < totalWeight w P + w (σ k₀) ∧ ∀ y ∈ T, w (σ k₀) ≤ w y := by
  intro σ Q; have hP_eq : Q.image σ = P := by ext x; simp [Q]
  have hQne : Q ≠ Finset.univ := fun h ↦ hPun (by
    have h1 := congrArg (Finset.image σ) h
    have h3 : (Finset.univ : Finset (Fin n)).image σ = Finset.univ := by
      ext x; exact ⟨fun _ ↦ Finset.mem_univ _,
        fun _ ↦ Finset.mem_image.mpr ⟨σ.symm x, Finset.mem_univ _, σ.apply_symm_apply x⟩⟩
    rwa [hP_eq, h3] at h1)
  obtain ⟨k₀, ⟨hk₀_not, hk₀_sub⟩, _⟩ := existsUnique_firstExcluded hQne
  have hQdec := (isMaximalPacking_iff_firstExcluded (sortEquiv_mono w) c hk₀_sub hk₀_not).mp
    (by rwa [← isMaximalPacking_image_equiv w σ c Q, hP_eq])
  set pref := (prefixFin k₀).image (sortInv true w); set T := (Q ∩ suffixFin k₀).image σ
  have hdisj : Disjoint pref T := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨r₂, hr₂, hr⟩ := Finset.mem_image.mp hx2
    have := σ.injective hr; subst this
    have := mem_prefixFin.mp hr₁; have := mem_suffixFin.mp (Finset.mem_inter.mp hr₂).2; omega
  have hun : pref ∪ T = P := by
    rw [show pref = (prefixFin k₀).image σ from rfl, ← Finset.image_union, ← hP_eq]; congr 1
    ext r; simp only [Finset.mem_union, mem_prefixFin, Finset.mem_inter, mem_suffixFin]
    refine ⟨by rintro (hr | ⟨hr, _⟩) <;>
        [exact hk₀_sub (mem_prefixFin.mpr hr); exact hr], fun hr ↦ ?_⟩
    rcases lt_trichotomy r k₀ with h | rfl | h
    exacts [Or.inl h, absurd hr hk₀_not, Or.inr ⟨hr, h⟩]
  have hp1 : prefixWeight (w ∘ σ) k₀ = totalWeight w pref := by
    rw [prefixWeight_def, ← totalWeight_image_equiv]; rfl
  have ht1 : totalWeight (w ∘ σ) (Q ∩ suffixFin k₀) = totalWeight w T := by
    rw [← totalWeight_image_equiv]
  have hPw : totalWeight w P = totalWeight w pref + totalWeight w T := by
    rw [← hun, totalWeight_union_disjoint w hdisj]
  have hQlt : c < totalWeight w pref + w (σ k₀) + totalWeight w T := by
    have h1 := hQdec.1; rw [hp1, ht1] at h1; exact h1
  exact ⟨k₀, hk₀_not, hk₀_sub, hP_eq, hPw, by omega,
    fun y hy ↦ by obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
                  exact sortEquiv_mono w (le_of_lt (mem_suffixFin.mp (Finset.mem_inter.mp hr).2))⟩

private lemma exists_triple_of_card_le_three {n : ℕ} (S : Finset (Fin n)) (hcard : S.card ≤ 3) :
    ∃ a b e : ℕ, a ≤ n ∧ b ≤ n ∧ e ≤ n ∧ ∀ r : Fin n, r ∈ S ↔ r.1 = a ∨ r.1 = b ∨ r.1 = e := by
  rcases Nat.le_iff_lt_or_eq.mp hcard with hlt | h3
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hlt2 | h2
    · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hlt1 | h1
      · obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by omega)
        exact ⟨n, n, n, le_rfl, le_rfl, le_rfl, fun r ↦ by simp; omega⟩
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨x.1, n, n, le_of_lt x.2, le_rfl, le_rfl, fun r ↦ by simp [Fin.ext_iff]; omega⟩
    · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
      exact ⟨x.1, y.1, n, le_of_lt x.2, le_of_lt y.2, le_rfl,
        fun r ↦ by simp [Fin.ext_iff]; omega⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨y, z, _, hyz⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hx, h3])
    rw [show S = insert x {y, z} by rw [← hyz, Finset.insert_erase hx]]
    exact ⟨x.1, y.1, z.1, le_of_lt x.2, le_of_lt y.2, le_of_lt z.2, fun r ↦ by simp [Fin.ext_iff]⟩

private lemma base3_decode (B₁ k₀ a b e : ℕ) (ha : a < B₁) (hb : b < B₁) (he : e < B₁) :
    let B₃ := B₁ * B₁ * B₁; let t := k₀ * B₃ + (a * (B₁ * B₁) + b * B₁ + e)
    t / B₃ = k₀ ∧ (t % B₃) / (B₁ * B₁) = a ∧ ((t % B₃) / B₁) % B₁ = b ∧ (t % B₃) % B₁ = e := by
  intro B₃ t; have hB₁ : 0 < B₁ := by omega
  have hrem : a * (B₁ * B₁) + b * B₁ + e < B₃ := by dsimp only [B₃]; nlinarith
  have hbe : b * B₁ + e < B₁ * B₁ := by nlinarith
  have hmod : t % B₃ = a * (B₁ * B₁) + b * B₁ + e := by
    dsimp only [t]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  refine ⟨by
      dsimp only [t]
      rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem, add_zero],
    by rw [hmod, show a * (B₁ * B₁) + b * B₁ + e = (B₁ * B₁) * a + (b * B₁ + e) by ring,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hbe, add_zero],
    by rw [hmod, show a * (B₁ * B₁) + b * B₁ + e = B₁ * (a * B₁ + b) + e by ring,
      Nat.mul_add_div hB₁, Nat.div_eq_of_lt he, add_zero, show a * B₁ + b = B₁ * a + b by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hb],
    by rw [hmod, show a * (B₁ * B₁) + b * B₁ + e = B₁ * (a * B₁ + b) + e by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt he]⟩

/-- When all item weights are positive, `lbpFourThirdsApprox w c` is a `(4/3)`-approximate
maximal packing for proportional MinMax-Pack (`v = w`). -/
theorem isPackApprox_lbpFourThirdsApprox {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (c : ℕ) :
    IsPackApprox w (fun i ↦ (w i : ℝ)) c (4 / 3 : ℝ) (lbpFourThirdsApprox w c) := by
  refine (isPackApprox_iff _ _ _ _ _).mpr ⟨isMaximalPacking_lbpFourThirdsApprox w c, ?_⟩
  obtain ⟨Popt, hPopt, hvopt⟩ := exists_isMaximalPacking_eq_optMinMaxPackNat w w hw c
  rw [← natCast_optMinMaxPackNat w w hw c, ← hvopt, totalValue_nat_eq_totalWeight]
  have hvalopt : ((totalValue w Popt : ℕ) : ℝ) = (totalWeight w Popt : ℝ) := by
    simp [totalWeight_def, totalValue_def]
  rw [hvalopt]
  suffices hnat : 3 * totalWeight w (lbpFourThirdsApprox w c) ≤ 4 * totalWeight w Popt by
    have hr : ((3 * totalWeight w (lbpFourThirdsApprox w c) : ℕ) : ℝ) ≤
        ((4 * totalWeight w Popt : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hr; linarith
  have hfold := foldl_betterPack_spec w c (fourThirdsCand w) (List.range (n * (n + 1) ^ 3))
    (greedyPack w c) (isMaximalPacking_greedyPack w c)
  have hlbp : lbpFourThirdsApprox w c = (List.range (n * (n + 1) ^ 3)).foldl
      (fun best t ↦ betterPack w c best (fourThirdsCand w t)) (greedyPack w c) := rfl
  rw [hlbp]; dsimp only at hfold
  by_cases hPun : Popt = Finset.univ
  · have hle := hfold.2.1.trans (le_of_eq (congrArg (totalWeight w)
      ((greedyPack_eq_univ_of_sum_le w (hPun ▸ hPopt.1)).trans hPun.symm)))
    exact (Nat.mul_le_mul_left 3 hle).trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4))
  · obtain ⟨k₀, hk₀_not, hk₀_sub, hPopt_eq, hPwt, hQlt, hT_ge⟩ := optPack_decomp hPopt hPun
    set σ := (sortEquiv true w).symm; set Qopt := Popt.image σ.symm
    by_cases hsmall : 4 * w (σ k₀) ≤ c
    · have hres_c := hfold.2.1.trans (isMaximalPacking_greedyPack w c).1; omega
    · set S := Qopt ∩ suffixFin k₀; set T := S.image σ
      have hS_card : S.card ≤ 3 := by
        have h1 : S.card * w (σ k₀) ≤ totalWeight w T := by
          rw [← Finset.card_image_of_injective S σ.injective, totalWeight_def]
          simpa using Finset.sum_le_sum hT_ge
        have h2 : totalWeight w T ≤ c := by have := hPopt.1; omega
        have := hw (σ k₀); nlinarith
      obtain ⟨a, b, e, ha, hb, he, hS_iff⟩ := exists_triple_of_card_le_three S hS_card
      set B₁ := n + 1; set B₃ := B₁ * B₁ * B₁; set t := k₀.1 * B₃ + (a * (B₁ * B₁) + b * B₁ + e)
      obtain ⟨ht_div, ha_div, hb_div, he_mod⟩ :=
        base3_decode B₁ k₀.1 a b e (by omega) (by omega) (by omega)
      have ht_mem : t ∈ List.range (n * (n + 1) ^ 3) := by
        rw [List.mem_range]; dsimp only [t]
        calc k₀.1 * B₃ + (a * (B₁ * B₁) + b * B₁ + e)
            < (k₀.1 + 1) * B₃ := by dsimp only [B₃, B₁]; nlinarith
          _ ≤ n * B₃ := Nat.mul_le_mul_right B₃ k₀.2
          _ = n * (n + 1) ^ 3 := by simp [B₃, B₁, pow_succ]
      have hcand_eq : fourThirdsCand w t = Popt := by
        rw [← hPopt_eq]; ext i
        simp only [fourThirdsCand, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        change (sortRank true w i < t / B₃ ∨ t / B₃ < sortRank true w i ∧
            (sortRank true w i = t % B₃ / (B₁ * B₁) ∨ sortRank true w i = t % B₃ / B₁ % B₁ ∨
              sortRank true w i = t % B₃ % B₁)) ↔ _
        rw [ht_div, ha_div, hb_div, he_mod]
        refine ⟨?_, fun ⟨r, hr, hri⟩ ↦ ?_⟩
        · rintro (hr | ⟨_, hrS⟩)
          · exact ⟨sortRankFin true w i, hk₀_sub (mem_prefixFin.mpr (Fin.mk_lt_mk.mpr hr)),
              (sortEquiv true w).left_inv i⟩
          · exact ⟨sortRankFin true w i,
              (Finset.mem_inter.mp ((hS_iff (sortRankFin true w i)).mpr hrS)).1,
              (sortEquiv true w).left_inv i⟩
        · subst hri
          have hrk : sortRank true w (σ r) = r.1 := sortInv_spec true w r
          rw [hrk]
          rcases lt_trichotomy r k₀ with hlt | rfl | hgt
          exacts [Or.inl hlt, absurd hr hk₀_not,
            Or.inr ⟨hgt, (hS_iff r).mp (Finset.mem_inter.mpr ⟨hr, mem_suffixFin.mpr hgt⟩)⟩]
      have hres_le := hfold.2.2 t ht_mem (by rw [hcand_eq]; exact hPopt)
      rw [hcand_eq] at hres_le; omega

/-- Direction-parameterized order comparison: `a ≤ b` when `isMin = true`, `b ≤ a` otherwise. -/
def valLe (isMin : Bool) (a b : ℕ) : Prop := if isMin then a ≤ b else b ≤ a

/-- Definitional unfolding lemma for `Optimization.valLe`. -/
lemma valLe_def (isMin : Bool) (a b : ℕ) :
    valLe isMin a b ↔ if isMin then a ≤ b else b ≤ a := Iff.rfl

/-- Selects the better of two optional subset DP candidates by total `w`-weight (minimizing when
`isMin = true`, maximizing when `isMin = false`). -/
def optBest {n : ℕ} (isMin : Bool) (w : Fin n → ℕ)
    (a b : Option (Finset (Fin n))) : Option (Finset (Fin n)) :=
  match a, b with
  | none, y => y | x, none => x
  | some sx, some sy =>
    if (if isMin then totalWeight w sx ≤ totalWeight w sy
        else totalWeight w sy ≤ totalWeight w sx) then some sx else some sy

/-- Definitional unfolding lemma for `Optimization.optBest`. -/
lemma optBest_def {n : ℕ} (isMin : Bool) (w : Fin n → ℕ) (a b : Option (Finset (Fin n))) :
    optBest isMin w a b =
      match a, b with
      | none, y => y | x, none => x
      | some sx, some sy =>
        if (if isMin then totalWeight w sx ≤ totalWeight w sy
            else totalWeight w sy ≤ totalWeight w sx) then some sx else some sy := by
  cases a <;> cases b <;> rfl

/-- Scaled-weight 1D DP table over suffix items `ord (n - m), ..., ord (n - 1)` tracking optimal
subsets per bucket `s ≤ hi` (minimizing `w`-weight when `isMin`, maximizing otherwise). -/
def fptasDP {n : ℕ} (isMin : Bool) (w' w : Fin n → ℕ) (ord : Fin n → Fin n)
    (hi : ℕ) : ℕ → List (Option (Finset (Fin n)))
  | 0 => some ∅ :: List.replicate hi none
  | m + 1 =>
    let prev := fptasDP isMin w' w ord hi m
    if hm : m < n then
      let idx := ord ⟨n - 1 - m, by omega⟩
      (List.range (hi + 1)).map fun s ↦
        let take := if w' idx ≤ s then (prev.getD (s - w' idx) none).map (insert idx) else none
        optBest isMin w (prev.getD s none) take
    else prev

/-- Definitional unfolding lemma for `Optimization.fptasDP`. -/
lemma fptasDP_def {n : ℕ} (isMin : Bool) (w' w : Fin n → ℕ) (ord : Fin n → Fin n) (hi m : ℕ) :
    fptasDP isMin w' w ord hi m =
      match m with
      | 0 => some ∅ :: List.replicate hi none
      | m' + 1 =>
        let prev := fptasDP isMin w' w ord hi m'
        if hm : m' < n then
          let idx := ord ⟨n - 1 - m', by omega⟩
          (List.range (hi + 1)).map fun s ↦
            let take := if w' idx ≤ s then
              (prev.getD (s - w' idx) none).map (insert idx) else none
            optBest isMin w (prev.getD s none) take
        else prev := by
  cases m <;> rfl

/-- Base-layer evaluation of `Optimization.fptasDP` at `m = 0`. -/
@[simp, grind =]
lemma fptasDP_zero {n : ℕ} (isMin : Bool) (w' w : Fin n → ℕ) (ord : Fin n → Fin n) (hi : ℕ) :
    fptasDP isMin w' w ord hi 0 = some ∅ :: List.replicate hi none := by
  rw [fptasDP_def]

/-- Inductive step evaluation of `Optimization.fptasDP` at `m + 1`. -/
lemma fptasDP_succ {n : ℕ} (isMin : Bool) (w' w : Fin n → ℕ) (ord : Fin n → Fin n)
    (hi m : ℕ) :
    fptasDP isMin w' w ord hi (m + 1) =
      let prev := fptasDP isMin w' w ord hi m
      if hm : m < n then
        let idx := ord ⟨n - 1 - m, by omega⟩
        (List.range (hi + 1)).map fun s ↦
          let take := if w' idx ≤ s then
            (prev.getD (s - w' idx) none).map (insert idx) else none
          optBest isMin w (prev.getD s none) take
      else prev := by
  rw [fptasDP_def]

/-- Single outer pivot step of `Optimization.lbpFPTAS` at first-excluded rank `k₀`. -/
def fptasOuterStep {n : ℕ} (w : Fin n → ℕ) (c kInv : ℕ)
    (best : Finset (Fin n)) (k₀ : Fin n) : Finset (Fin n) :=
  let K := max 1 kInv; let Wmax := 8 * (K + 1) * K * K; let ord := sortInv true w
  let pref := (prefixFin k₀).image ord; let wk₀ := w (ord k₀)
  if totalWeight w pref ≤ c ∧ c < (K + 1) * wk₀ then
    let scale := max 1 ((wk₀ - 1) / (4 * K * K)); let w' (i : Fin n) := w i / scale
    let step (b : Finset (Fin n)) (cell : Option (Finset (Fin n))) :=
      match cell with | none => b | some S => betterPack w c b (pref ∪ S)
    let b1 := (fptasDP true w' w ord Wmax (n - 1 - k₀.1)).foldl step best
    (fptasDP false w' w ord Wmax (n - 1 - k₀.1)).foldl step b1
  else best

/-- Definitional unfolding lemma for `Optimization.fptasOuterStep`. -/
lemma fptasOuterStep_def {n : ℕ} (w : Fin n → ℕ) (c kInv : ℕ)
    (best : Finset (Fin n)) (k₀ : Fin n) :
    fptasOuterStep w c kInv best k₀ =
      let K := max 1 kInv; let Wmax := 8 * (K + 1) * K * K; let ord := sortInv true w
      let pref := (prefixFin k₀).image ord; let wk₀ := w (ord k₀)
      if totalWeight w pref ≤ c ∧ c < (K + 1) * wk₀ then
        let scale := max 1 ((wk₀ - 1) / (4 * K * K)); let w' (i : Fin n) := w i / scale
        let step (b : Finset (Fin n)) (cell : Option (Finset (Fin n))) :=
          match cell with | none => b | some S => betterPack w c b (pref ∪ S)
        let b1 := (fptasDP true w' w ord Wmax (n - 1 - k₀.1)).foldl step best
        (fptasDP false w' w ord Wmax (n - 1 - k₀.1)).foldl step b1
      else best := by
  unfold fptasOuterStep; rfl

/-- FPTAS for the Lazy Bureaucrat Problem (`v = w`): given capacity `c` and inverse accuracy
parameter `kInv` (representing `ε = 1 / max 1 kInv`), returns a maximal packing `P` via 1D
scaled-weight dynamic programming tracking lightest and heaviest subsets per bucket. -/
def lbpFPTAS {n : ℕ} (w : Fin n → ℕ) (c kInv : ℕ) : Finset (Fin n) :=
  (List.finRange n).foldl (fptasOuterStep w c kInv) (greedyPack w c)

/-- Definitional unfolding lemma for `Optimization.lbpFPTAS`. -/
lemma lbpFPTAS_def {n : ℕ} (w : Fin n → ℕ) (c kInv : ℕ) :
    lbpFPTAS w c kInv =
      (List.finRange n).foldl (fun best k₀ ↦
        let K := max 1 kInv; let Wmax := 8 * (K + 1) * K * K; let ord := sortInv true w
        let pref := (prefixFin k₀).image ord; let wk₀ := w (ord k₀)
        if totalWeight w pref ≤ c ∧ c < (K + 1) * wk₀ then
          let scale := max 1 ((wk₀ - 1) / (4 * K * K)); let w' (i : Fin n) := w i / scale
          let step (b : Finset (Fin n)) (cell : Option (Finset (Fin n))) :=
            match cell with | none => b | some S => betterPack w c b (pref ∪ S)
          let b1 := (fptasDP true w' w ord Wmax (n - 1 - k₀.1)).foldl step best
          (fptasDP false w' w ord Wmax (n - 1 - k₀.1)).foldl step b1
        else best) (greedyPack w c) := by
  unfold lbpFPTAS fptasOuterStep; rfl

/-- Fold form of `Optimization.lbpFPTAS` over `List.finRange n` using `fptasOuterStep`. -/
lemma lbpFPTAS_eq_foldl {n : ℕ} (w : Fin n → ℕ) (c kInv : ℕ) :
    lbpFPTAS w c kInv =
      (List.finRange n).foldl (fptasOuterStep w c kInv) (greedyPack w c) := by
  unfold lbpFPTAS; rfl

/-- On zero items, `lbpFPTAS` returns `∅`. -/
@[simp, grind =] lemma lbpFPTAS_zero (w : Fin 0 → ℕ) (c kInv : ℕ) : lbpFPTAS w c kInv = ∅ := by
  simp [lbpFPTAS_def]

/-- Exact table length `hi + 1` of `Optimization.fptasDP`. -/
lemma fptasDP_length {n : ℕ} (isMin : Bool) (w' w : Fin n → ℕ) (ord : Fin n → Fin n)
    (hi m : ℕ) : (fptasDP isMin w' w ord hi m).length = hi + 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [fptasDP_succ]; dsimp only; split_ifs <;> simp [ih]

private lemma optBest_spec {n : ℕ} (isMin : Bool) (w' w : Fin n → ℕ) (s : ℕ)
    (suff suff0 : Finset (Fin n)) (idx : Fin n) (hsuff : suff = insert idx suff0)
    (sc tc : Option (Finset (Fin n)))
    (hsc : match sc with
      | none => ¬ ∃ S ⊆ suff0, totalWeight w' S = s
      | some S => S ⊆ suff0 ∧ totalWeight w' S = s ∧
        ∀ T ⊆ suff0, totalWeight w' T = s → valLe isMin (totalWeight w S) (totalWeight w T))
    (htc : match tc with
      | none => ∀ T ⊆ suff, idx ∈ T → totalWeight w' T ≠ s
      | some S => S ⊆ suff ∧ totalWeight w' S = s ∧
        ∀ T ⊆ suff, idx ∈ T → totalWeight w' T = s →
          valLe isMin (totalWeight w S) (totalWeight w T)) :
    match optBest isMin w sc tc with
    | none => ¬ ∃ S ⊆ suff, totalWeight w' S = s
    | some S => S ⊆ suff ∧ totalWeight w' S = s ∧
      ∀ T ⊆ suff, totalWeight w' T = s → valLe isMin (totalWeight w S) (totalWeight w T) := by
  have hns : ∀ {T : Finset (Fin n)}, T ⊆ suff → idx ∉ T → T ⊆ suff0 := fun hT hnot j hj ↦
    (Finset.mem_insert.mp (hsuff ▸ hT hj)).resolve_left fun e ↦ by subst e; exact hnot hj
  have htr : ∀ {a b e}, valLe isMin a b → valLe isMin b e → valLe isMin a e := fun h1 h2 ↦ by
    cases isMin <;> simp only [valLe, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  rcases sc with _ | Sa <;> rcases tc with _ | Sb <;> simp only [optBest]
  · rintro ⟨S, hS, hSw⟩
    by_cases hm : idx ∈ S <;> [exact htc S hS hm hSw; exact hsc ⟨S, hns hS hm, hSw⟩]
  · exact ⟨htc.1, htc.2.1, fun T hT hwT ↦ by
      by_cases hm : idx ∈ T <;> [exact htc.2.2 T hT hm hwT; exact absurd ⟨T, hns hT hm, hwT⟩ hsc]⟩
  · exact ⟨hsc.1.trans (hsuff ▸ Finset.subset_insert _ _), hsc.2.1, fun T hT hwT ↦ by
      by_cases hm : idx ∈ T <;> [exact absurd hwT (htc T hT hm); exact hsc.2.2 T (hns hT hm) hwT]⟩
  · by_cases hcmp : valLe isMin (totalWeight w Sa) (totalWeight w Sb)
    · have hcond : (if isMin then totalWeight w Sa ≤ totalWeight w Sb
          else totalWeight w Sb ≤ totalWeight w Sa) := by
        cases isMin <;> simp only [valLe_def, Bool.false_eq_true, ↓reduceIte] at hcmp ⊢ <;>
          exact hcmp
      rw [ite_eq_left hcond]
      refine ⟨hsc.1.trans (hsuff ▸ Finset.subset_insert _ _), hsc.2.1, fun T hT hwT ↦ ?_⟩
      by_cases hm : idx ∈ T
      · exact htr hcmp (htc.2.2 T hT hm hwT)
      · exact hsc.2.2 T (hns hT hm) hwT
    · have hcond : ¬ (if isMin then totalWeight w Sa ≤ totalWeight w Sb
          else totalWeight w Sb ≤ totalWeight w Sa) := by
        cases isMin <;> simp only [valLe_def, Bool.false_eq_true, ↓reduceIte] at hcmp ⊢ <;>
          exact hcmp
      rw [ite_eq_right hcond]; refine ⟨htc.1, htc.2.1, fun T hT hwT ↦ ?_⟩
      by_cases hm : idx ∈ T
      · exact htc.2.2 T hT hm hwT
      · have hle : valLe isMin (totalWeight w Sb) (totalWeight w Sa) := by
          cases isMin <;> simp only [valLe, Bool.false_eq_true, ↓reduceIte] at hcmp ⊢ <;> omega
        exact htr hle (hsc.2.2 T (hns hT hm) hwT)

/-- Correctness invariant for `Optimization.fptasDP`: for `m ≤ n` and `s ≤ hi`, slot `s` holds
`none` iff no subset of the last `m` sorted items has scaled weight `s`, and `some S` iff `S` is
an optimal (lightest if `isMin`, heaviest otherwise) such subset with scaled weight `s`. -/
theorem fptasDP_spec {n : ℕ} (isMin : Bool) (w' w : Fin n → ℕ) (ord : Fin n → Fin n)
    (hord : Function.Injective ord) (hi : ℕ) :
    ∀ m ≤ n, ∀ s ≤ hi,
      let suff : Finset (Fin n) := (Finset.univ.filter fun r : Fin n ↦ n - m ≤ r.1).image ord
      match (fptasDP isMin w' w ord hi m).getD s none with
      | none => ¬ ∃ S ⊆ suff, totalWeight w' S = s
      | some S => S ⊆ suff ∧ totalWeight w' S = s ∧
        ∀ T ⊆ suff, totalWeight w' T = s → valLe isMin (totalWeight w S) (totalWeight w T) := by
  intro m hm; induction m with
  | zero =>
    intro s _ suff
    have hsuff : suff = ∅ := by simp [suff, show ∀ r : Fin n, ¬ n ≤ r.1 by intro r; omega]
    cases s with
    | zero =>
      simp only [fptasDP_zero, List.getD_cons_zero, hsuff, Finset.subset_empty, totalWeight_empty,
        true_and]; intro T rfl _; cases isMin <;> simp [valLe]
    | succ s' =>
      have hnone : (some (∅ : Finset (Fin n)) :: List.replicate hi none).getD (s' + 1) none =
          none := by
        rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split_ifs <;> rfl
      simp only [fptasDP_zero, hnone, hsuff, Finset.subset_empty, exists_eq_left,
        totalWeight_empty]
      omega
  | succ m ih =>
    intro s hs suff; have hmn : m < n := by omega
    let kf : Fin n := ⟨n - 1 - m, by omega⟩; let idx := ord kf
    let suff0 : Finset (Fin n) := (Finset.univ.filter fun r : Fin n ↦ n - m ≤ r.1).image ord
    have hsuff_eq : suff = insert idx suff0 := by
      ext x; simp only [suff, suff0, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, idx, kf]
      refine ⟨fun ⟨r, hr, hrx⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases he : r.1 = n - 1 - m
        · exact Or.inl (hrx ▸ congrArg ord (Fin.ext he))
        · exact Or.inr ⟨r, by omega, hrx⟩
      · rcases h with rfl | ⟨r, hr, hrx⟩
        · exact ⟨⟨n - 1 - m, by omega⟩, by dsimp only; omega, rfl⟩
        · exact ⟨r, by omega, hrx⟩
    have hnot_idx : idx ∉ suff0 := fun h ↦ by
      obtain ⟨r, hr, hre⟩ := Finset.mem_image.mp h
      have := congrArg Fin.val (hord hre); rw [Finset.mem_filter] at hr; dsimp only [kf] at this
      omega
    have hns : ∀ {T : Finset (Fin n)}, T ⊆ suff → idx ∉ T → T ⊆ suff0 := fun hT hnot j hj ↦
      (Finset.mem_insert.mp (hsuff_eq ▸ hT hj)).resolve_left fun e ↦ by subst e; exact hnot hj
    have hget : (fptasDP isMin w' w ord hi (m + 1)).getD s none =
        optBest isMin w ((fptasDP isMin w' w ord hi m).getD s none)
          (if w' idx ≤ s then ((fptasDP isMin w' w ord hi m).getD (s - w' idx) none).map
            (insert idx) else none) := by
      rw [fptasDP_succ, dite_eq_left hmn, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega)]
      simp only [List.getElem_range, Option.map_some, Option.getD_some, idx, kf]
    rw [hget]
    refine optBest_spec isMin w' w s suff suff0 idx hsuff_eq _ _ (ih (by omega) s hs) ?_
    by_cases hws : w' idx ≤ s
    · rw [ite_eq_left hws]; have hp := ih (by omega) (s - w' idx) (by omega); dsimp only at hp
      cases hcell : (fptasDP isMin w' w ord hi m).getD (s - w' idx) none with
      | none =>
        rw [hcell] at hp; intro T hT hmem hwT
        exact hp ⟨T.erase idx,
          hns ((Finset.erase_subset idx T).trans hT) (Finset.notMem_erase _ _),
          by rw [totalWeight_erase w' hmem, hwT]⟩
      | some S =>
        rw [hcell] at hp; obtain ⟨hSsub, hSw', hSopt⟩ := hp
        have hnot : idx ∉ S := fun h ↦ hnot_idx (hSsub h)
        refine ⟨Finset.insert_subset_iff.mpr ⟨hsuff_eq ▸ Finset.mem_insert_self _ _,
          hSsub.trans (hsuff_eq ▸ Finset.subset_insert _ _)⟩,
          by rw [totalWeight_insert w' hnot, hSw']; omega, fun T hT hmem hwT ↦ ?_⟩
        have ho := hSopt (T.erase idx) (hns ((Finset.erase_subset idx T).trans hT)
          (Finset.notMem_erase _ _)) (by rw [totalWeight_erase w' hmem, hwT])
        have hTe := totalWeight_erase w hmem; have hSi := totalWeight_insert w hnot
        have hle := weight_le_totalWeight_of_mem w hmem
        cases isMin <;> simp only [valLe, Bool.false_eq_true, ↓reduceIte] at ho ⊢ <;> omega
    · rw [ite_eq_right hws]; intro T _ hmem hwT
      have := weight_le_totalWeight_of_mem w' hmem; omega

private lemma foldl_optPack_spec {n : ℕ} (w : Fin n → ℕ) (c : ℕ) (pref : Finset (Fin n)) :
    ∀ (L : List (Option (Finset (Fin n)))) (init : Finset (Fin n)), IsMaximalPacking w c init →
      let res := L.foldl (fun b cell ↦ match cell with
        | none => b | some S => betterPack w c b (pref ∪ S)) init
      IsMaximalPacking w c res ∧ totalWeight w res ≤ totalWeight w init ∧
      ∀ S, some S ∈ L → IsMaximalPacking w c (pref ∪ S) →
        totalWeight w res ≤ totalWeight w (pref ∪ S) := by
  intro L; induction L with
  | nil => exact fun init h ↦ ⟨h, le_rfl, fun _ hm ↦ by simp at hm⟩
  | cons hd tl ih =>
    intro init hinit; rw [List.foldl_cons]; rcases hd with _ | S0
    · obtain ⟨h1, h2, h3⟩ := ih init hinit
      exact ⟨h1, h2, fun _ hm ↦ (List.mem_cons.mp hm).elim (by simp) (h3 _)⟩
    · have hb := betterPack_spec w c init (pref ∪ S0) hinit; obtain ⟨h1, h2, h3⟩ := ih _ hb.1
      refine ⟨h1, h2.trans hb.2.1, fun S hm hmax ↦ ?_⟩
      rcases List.mem_cons.mp hm with heq | htl
      · cases heq; exact h2.trans (hb.2.2 hmax)
      · exact h3 S htl hmax

private lemma fptas_outer_spec {n : ℕ} (w : Fin n → ℕ) (c kInv : ℕ) :
    let K := max 1 kInv; let Wmax := 8 * (K + 1) * K * K; let ord := sortInv true w
    ∀ (L : List (Fin n)) (init : Finset (Fin n)), IsMaximalPacking w c init →
      let res := L.foldl (fptasOuterStep w c kInv) init
      IsMaximalPacking w c res ∧ totalWeight w res ≤ totalWeight w init ∧
      ∀ k₀ ∈ L, let pref := (prefixFin k₀).image ord; let wk₀ := w (ord k₀)
        totalWeight w pref ≤ c → c < (K + 1) * wk₀ →
        let w' (i : Fin n) := w i / max 1 ((wk₀ - 1) / (4 * K * K))
        ∀ isMin : Bool, ∀ S, some S ∈ fptasDP isMin w' w ord Wmax (n - 1 - k₀.1) →
          IsMaximalPacking w c (pref ∪ S) → totalWeight w res ≤ totalWeight w (pref ∪ S) := by
  intro K Wmax ord L; induction L with
  | nil => exact fun init h ↦ ⟨h, le_rfl, fun _ hk ↦ by simp at hk⟩
  | cons a L ih =>
    intro init hinit; rw [List.foldl_cons]
    have hstep : IsMaximalPacking w c (fptasOuterStep w c kInv init a) ∧
        totalWeight w (fptasOuterStep w c kInv init a) ≤ totalWeight w init := by
      dsimp only [fptasOuterStep]; split_ifs
      · let w'a : Fin n → ℕ := fun i ↦ w i / max 1 ((w (ord a) - 1) / (4 * K * K))
        have h1 := foldl_optPack_spec w c ((prefixFin a).image ord)
          (fptasDP true w'a w ord Wmax (n - 1 - a.1)) init hinit
        have h2 := foldl_optPack_spec w c ((prefixFin a).image ord)
          (fptasDP false w'a w ord Wmax (n - 1 - a.1)) _ h1.1
        exact ⟨h2.1, h2.2.1.trans h1.2.1⟩
      · exact ⟨hinit, le_rfl⟩
    obtain ⟨h1, h2, h3⟩ := ih _ hstep.1
    refine ⟨h1, h2.trans hstep.2, fun k₀ hk₀ hple hlt isMin S hmem hmax ↦ ?_⟩
    rcases List.mem_cons.mp hk₀ with rfl | htl
    · refine h2.trans ?_; dsimp only [fptasOuterStep]; rw [ite_eq_left ⟨hple, hlt⟩]
      let w'k : Fin n → ℕ := fun i ↦ w i / max 1 ((w (ord k₀) - 1) / (4 * K * K))
      have ha1 := foldl_optPack_spec w c ((prefixFin k₀).image ord)
        (fptasDP true w'k w ord Wmax (n - 1 - k₀.1)) init hinit
      have ha2 := foldl_optPack_spec w c ((prefixFin k₀).image ord)
        (fptasDP false w'k w ord Wmax (n - 1 - k₀.1)) _ ha1.1
      cases isMin <;> [exact ha2.2.2 S hmem hmax; exact ha2.2.1.trans (ha1.2.2 S hmem hmax)]
    · exact h3 k₀ htl hple hlt isMin S hmem hmax

private lemma fptas_scale_bounds {K wk₀ c s : ℕ} (hK : 1 ≤ K) (hwk : 0 < wk₀)
    (hlt_c : c < (K + 1) * wk₀) (hs : s = max 1 ((wk₀ - 1) / (4 * K * K))) :
    0 < s ∧ (∀ t, s * t ≤ c → t ≤ 8 * (K + 1) * K * K) ∧
    (s = 1 ∨ 4 * K * K * s ≤ wk₀ - 1 ∧ wk₀ ≤ 4 * K * K * (s + 1)) := by
  have h4K : 0 < 4 * K * K := by positivity
  have hs_pos : 0 < s := by subst hs; positivity
  have hcas : s = 1 ∨ 4 * K * K * s ≤ wk₀ - 1 ∧ wk₀ ≤ 4 * K * K * (s + 1) := by
    by_cases h0 : (wk₀ - 1) / (4 * K * K) = 0
    · left; rw [hs, h0]; rfl
    · right
      have heq : s = (wk₀ - 1) / (4 * K * K) := by
        rw [hs]; exact max_eq_right (Nat.pos_of_ne_zero h0)
      have h1 : 4 * K * K * s ≤ wk₀ - 1 := by rw [heq]; exact Nat.mul_div_le _ _
      have h2 := Nat.lt_mul_div_succ (wk₀ - 1) h4K; rw [← heq] at h2; exact ⟨h1, by omega⟩
  refine ⟨hs_pos, fun t hst ↦ ?_, hcas⟩
  rcases hcas with h1 | ⟨_, h2⟩
  · have hq1 : (wk₀ - 1) / (4 * K * K) ≤ 1 := by
      have := le_max_right 1 ((wk₀ - 1) / (4 * K * K)); omega
    have hlt1 := Nat.lt_mul_div_succ (wk₀ - 1) h4K
    have hwk_le : wk₀ ≤ 8 * K * K := by
      have hmul := Nat.mul_le_mul_left (4 * K * K) (Nat.add_le_add_right hq1 1)
      have hring : 4 * K * K * (1 + 1) = 8 * K * K := by ring
      omega
    have hc_lt : c < 8 * (K + 1) * K * K := by
      have := Nat.mul_le_mul_left (K + 1) hwk_le
      have : (K + 1) * (8 * K * K) = 8 * (K + 1) * K * K := by ring
      omega
    rw [h1, one_mul] at hst; omega
  · have hwk_le : wk₀ ≤ 8 * K * K * s := by
      have h2' := Nat.mul_le_mul_left (4 * K * K) (show s + 1 ≤ 2 * s by omega)
      have : 4 * K * K * (2 * s) = 8 * K * K * s := by ring
      omega
    have hmul : (K + 1) * wk₀ ≤ s * (8 * (K + 1) * K * K) := by
      have := Nat.mul_le_mul_left (K + 1) hwk_le
      have : (K + 1) * (8 * K * K * s) = s * (8 * (K + 1) * K * K) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left (by omega) hs_pos

private lemma fptas_bucket_gap {n : ℕ} {w : Fin n → ℕ} {K wk₀ c s : ℕ} {S T : Finset (Fin n)}
    (hK : 1 ≤ K) (hs_pos : 0 < s) (hq_le : 4 * K * K * s ≤ wk₀ - 1)
    (hq_hi : wk₀ ≤ 4 * K * K * (s + 1)) (hlt_c : c < (K + 1) * wk₀) (hT_le : totalWeight w T ≤ c)
    (hS_ge : ∀ y ∈ S, wk₀ ≤ w y) (hSw' : totalWeight (fun i ↦ w i / s) S =
      totalWeight (fun i ↦ w i / s) T) : totalWeight w S ≤ totalWeight w T + 2 * K * s := by
  have hsum_div : s * totalWeight (fun i ↦ w i / s) T ≤ totalWeight w T := by
    rw [totalWeight_def, totalWeight_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_div_le (w i) s
  have h1 : totalWeight w S ≤ s * totalWeight (fun i ↦ w i / s) S + S.card * (s - 1) := by
    rw [totalWeight_def, totalWeight_def, Finset.mul_sum]
    have hpt : ∀ y ∈ S, w y ≤ s * (w y / s) + (s - 1) := fun y _ ↦ by
      have := Nat.div_add_mod (w y) s; have := Nat.mod_lt (w y) hs_pos; omega
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum hpt
  have hScard : S.card ≤ 2 * K := by
    by_cases hs2 : 2 ≤ s
    · have hdiv_ge : 4 * K * K ≤ wk₀ / s := (Nat.le_div_iff_mul_le hs_pos).mpr (by omega)
      have hcw : S.card * (4 * K * K) ≤ totalWeight (fun i ↦ w i / s) T := by
        rw [← hSw']; refine (Nat.mul_le_mul_left _ hdiv_ge).trans ?_
        rw [totalWeight_def]; simpa [Finset.sum_const] using
          Finset.sum_le_sum (s := S) (f := fun _ ↦ wk₀ / s) (g := fun i ↦ w i / s)
            fun y hy ↦ Nat.div_le_div_right (hS_ge y hy)
      have hst1 : S.card * s * (4 * K * K) ≤ totalWeight w T := by
        have h' := Nat.mul_le_mul_right s hcw
        have : S.card * s * (4 * K * K) = S.card * (4 * K * K) * s := by ring
        have : s * totalWeight (fun i ↦ w i / s) T = totalWeight (fun i ↦ w i / s) T * s :=
          mul_comm _ _
        omega
      have hst2 : totalWeight w T < (K + 1) * (s + 1) * (4 * K * K) := by
        have h' := Nat.mul_le_mul_left (K + 1) hq_hi
        have : (K + 1) * (4 * K * K * (s + 1)) = (K + 1) * (s + 1) * (4 * K * K) := by ring
        omega
      have hlt_s : S.card * s < (K + 1) * (s + 1) :=
        Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hst1 hst2)
      have hst3 : (K + 1) * (s + 1) ≤ (2 * K + 1) * s := by nlinarith
      have := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt_s hst3); omega
    · have h1s : s = 1 := by omega
      have hSeq : totalWeight w S = totalWeight w T := by simpa [totalWeight_def, h1s] using hSw'
      have hcw0 : S.card * wk₀ ≤ totalWeight w S := by
        rw [totalWeight_def]; simpa [Finset.sum_const] using
          Finset.sum_le_sum (s := S) (f := fun _ ↦ wk₀) (g := w) hS_ge
      nlinarith
  have hsc_gap : S.card * (s - 1) ≤ 2 * K * s :=
    (Nat.mul_le_mul_right _ hScard).trans (Nat.mul_le_mul_left _ (Nat.sub_le s 1))
  rw [hSw'] at h1; omega

/-- For all `w : Fin n → ℕ` and `c, kInv : ℕ`, `lbpFPTAS w c kInv` returns a maximal packing. -/
theorem isMaximalPacking_lbpFPTAS {n : ℕ} (w : Fin n → ℕ) (c kInv : ℕ) :
    IsMaximalPacking w c (lbpFPTAS w c kInv) :=
  (fptas_outer_spec w c kInv (List.finRange n) (greedyPack w c)
    (isMaximalPacking_greedyPack w c)).1

/-- FPTAS guarantee for the Lazy Bureaucrat Problem (`v = w`): when all weights are positive and
`kInv ≥ 1`, `lbpFPTAS w c kInv` is a `(1 + (kInv : ℝ)⁻¹)`-approximate maximal packing. -/
theorem isPackApprox_lbpFPTAS {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (c : ℕ)
    {kInv : ℕ} (hk : 1 ≤ kInv) :
    IsPackApprox w (fun i ↦ (w i : ℝ)) c (1 + (kInv : ℝ)⁻¹) (lbpFPTAS w c kInv) := by
  refine (isPackApprox_iff _ _ _ _ _).mpr ⟨isMaximalPacking_lbpFPTAS w c kInv, ?_⟩
  obtain ⟨Popt, hPopt, hvopt⟩ := exists_isMaximalPacking_eq_optMinMaxPackNat w w hw c
  rw [← natCast_optMinMaxPackNat w w hw c, ← hvopt, totalValue_nat_eq_totalWeight]
  have hvalopt : ((totalValue w Popt : ℕ) : ℝ) = (totalWeight w Popt : ℝ) := by
    simp [totalWeight_def, totalValue_def]
  rw [hvalopt]
  suffices hnat : kInv * totalWeight w (lbpFPTAS w c kInv) ≤ (kInv + 1) * totalWeight w Popt by
    have hr : ((kInv * totalWeight w (lbpFPTAS w c kInv) : ℕ) : ℝ) ≤
        (((kInv + 1) * totalWeight w Popt : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    have hkpos : (0 : ℝ) < (kInv : ℝ) := by exact_mod_cast (by omega : 0 < kInv)
    push_cast at hr
    have hmul : (totalWeight w (lbpFPTAS w c kInv) : ℝ) * kInv ≤
        (1 + (kInv : ℝ)⁻¹) * totalWeight w Popt * kInv := by
      have : (1 + (kInv : ℝ)⁻¹) * totalWeight w Popt * kInv =
          (kInv + 1 : ℝ) * totalWeight w Popt := by field_simp [ne_of_gt hkpos]
      linarith
    exact le_of_mul_le_mul_right hmul hkpos
  have hK : max 1 kInv = kInv := max_eq_right hk
  have hfold := fptas_outer_spec w c kInv (List.finRange n) (greedyPack w c)
    (isMaximalPacking_greedyPack w c)
  have hlbp : lbpFPTAS w c kInv = (List.finRange n).foldl (fptasOuterStep w c kInv)
      (greedyPack w c) := rfl
  rw [hlbp]; dsimp only at hfold
  have hres_le_c : totalWeight w ((List.finRange n).foldl (fptasOuterStep w c kInv)
      (greedyPack w c)) ≤ c := hfold.2.1.trans (isMaximalPacking_greedyPack w c).1
  by_cases hPun : Popt = Finset.univ
  · have hle := hfold.2.1.trans (le_of_eq (congrArg (totalWeight w)
      ((greedyPack_eq_univ_of_sum_le w (hPun ▸ hPopt.1)).trans hPun.symm)))
    exact (Nat.mul_le_mul_left kInv hle).trans (Nat.mul_le_mul_right _ (Nat.le_succ kInv))
  · obtain ⟨k₀, hk₀_not, hk₀_sub, hPopt_eq, hPwt, hQlt, hT_ge⟩ := optPack_decomp hPopt hPun
    set σ := (sortEquiv true w).symm; set Qopt := Popt.image σ.symm
    set pref := (prefixFin k₀).image (sortInv true w); set wk₀ := w (sortInv true w k₀)
    have hQlt' : c < totalWeight w Popt + wk₀ := hQlt
    by_cases hsmall : (kInv + 1) * wk₀ ≤ c
    · have h1 := Nat.mul_le_mul_left kInv hres_le_c
      have h2 : (kInv + 1) * c < (kInv + 1) * (totalWeight w Popt + wk₀) :=
        Nat.mul_lt_mul_of_pos_left hQlt' (by omega)
      rw [mul_add, show (kInv + 1) * c = kInv * c + c by ring] at h2; omega
    · have hlt_c : c < (max 1 kInv + 1) * wk₀ := by rw [hK]; omega
      have hpref_le : totalWeight w pref ≤ c := by have := hPopt.1; omega
      set K := max 1 kInv; set Wmax := 8 * (K + 1) * K * K
      set scale := max 1 ((wk₀ - 1) / (4 * K * K)); set w' : Fin n → ℕ := fun i ↦ w i / scale
      set T := (Qopt ∩ suffixFin k₀).image σ; have hK1 : 1 ≤ K := le_max_left 1 kInv
      obtain ⟨hscale_pos, hsc_wmax, hsc_cas⟩ :=
        fptas_scale_bounds (s := scale) hK1 (hw _) hlt_c rfl
      have hsuff_eq : (Finset.univ.filter fun r : Fin n ↦ n - (n - 1 - k₀.1) ≤ r.1).image
          (sortInv true w) = (suffixFin k₀).image σ := by
        congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_suffixFin, Fin.lt_def]; omega
      have hT_sub : T ⊆ (suffixFin k₀).image σ :=
        Finset.image_subset_image Finset.inter_subset_right
      have hT_le_c : totalWeight w T ≤ c := by have := hPopt.1; omega
      have hsum_div : scale * totalWeight w' T ≤ totalWeight w T := by
        rw [totalWeight_def, totalWeight_def, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ Nat.mul_div_le (w i) scale
      have hTw'_le : totalWeight w' T ≤ Wmax := hsc_wmax _ (hsum_div.trans hT_le_c)
      have hmin := fptasDP_spec true w' w (sortInv true w) σ.injective Wmax (n - 1 - k₀.1)
        (by omega) (totalWeight w' T) hTw'_le
      have hmax := fptasDP_spec false w' w (sortInv true w) σ.injective Wmax (n - 1 - k₀.1)
        (by omega) (totalWeight w' T) hTw'_le
      dsimp only at hmin hmax; rw [hsuff_eq] at hmin hmax
      rcases hcell_min : (fptasDP true w' w (sortInv true w) Wmax (n - 1 - k₀.1)).getD
          (totalWeight w' T) none with _ | Smin
      · rw [hcell_min] at hmin; exact absurd ⟨T, hT_sub, rfl⟩ hmin
      rcases hcell_max : (fptasDP false w' w (sortInv true w) Wmax (n - 1 - k₀.1)).getD
          (totalWeight w' T) none with _ | Smax
      · rw [hcell_max] at hmax; exact absurd ⟨T, hT_sub, rfl⟩ hmax
      rw [hcell_min] at hmin; rw [hcell_max] at hmax
      obtain ⟨hSmin_sub, hSmin_w', hSmin_opt⟩ := hmin
      obtain ⟨hSmax_sub, hSmax_w', hSmax_opt⟩ := hmax
      have hSmin_le_T : totalWeight w Smin ≤ totalWeight w T := by
        simpa [valLe] using hSmin_opt T hT_sub rfl
      have hT_le_Smax : totalWeight w T ≤ totalWeight w Smax := by
        simpa [valLe] using hSmax_opt T hT_sub rfl
      have hmem_getD : ∀ (isMin : Bool) (S : Finset (Fin n)),
          (fptasDP isMin w' w (sortInv true w) Wmax (n - 1 - k₀.1)).getD (totalWeight w' T) none =
            some S →
          some S ∈ fptasDP isMin w' w (sortInv true w) Wmax (n - 1 - k₀.1) := fun isMin S hg ↦ by
        have hlt_len : totalWeight w' T <
            (fptasDP isMin w' w (sortInv true w) Wmax (n - 1 - k₀.1)).length := by
          rw [fptasDP_length]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len, Option.getD_some] at hg
        rw [← hg]; exact List.getElem_mem hlt_len
      have hpack_sub : ∀ {S : Finset (Fin n)}, S ⊆ (suffixFin k₀).image σ →
          totalWeight w pref + totalWeight w S ≤ c →
          c < totalWeight w pref + wk₀ + totalWeight w S → IsMaximalPacking w c (pref ∪ S) := by
        intro S hSsub hle hgt
        have hRsub : S.image σ.symm ⊆ suffixFin k₀ := fun r hr ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp (hSsub hy); simpa using hr'
        have hS_im : (S.image σ.symm).image σ = S := by ext x; simp
        rw [← hS_im, show pref = (prefixFin k₀).image σ from rfl, ← Finset.image_union,
          isMaximalPacking_image_equiv]
        refine isMaximalPacking_prefixFin_union (sortEquiv_mono w) c k₀ hRsub ?_ ?_ <;>
          rw [prefixWeight_def, ← totalWeight_image_equiv, ← totalWeight_image_equiv, hS_im]
        exacts [hgt, hle]
      have hdisj : ∀ {S : Finset (Fin n)}, S ⊆ (suffixFin k₀).image σ → Disjoint pref S := by
        intro S hSsub; rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨r₂, hr₂, hr⟩ := Finset.mem_image.mp (hSsub hx2)
        have := σ.injective hr; subst this
        have := mem_prefixFin.mp hr₁; have := mem_suffixFin.mp hr₂; omega
      by_cases hSmin_max : c < totalWeight w pref + wk₀ + totalWeight w Smin
      · have hres := hfold.2.2 k₀ (List.mem_finRange k₀) hpref_le hlt_c true Smin
          (hmem_getD true Smin hcell_min)
          (hpack_sub hSmin_sub (by have := hPopt.1; omega) hSmin_max)
        rw [totalWeight_union_disjoint w (hdisj hSmin_sub)] at hres
        exact (Nat.mul_le_mul_left kInv (hres.trans (by omega))).trans
          (Nat.mul_le_mul_right _ (Nat.le_succ kInv))
      · have hwk_le_opt : wk₀ ≤ totalWeight w Popt := by
          have hTne : T.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hSmin_empty : Smin = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hSmin_sub hy)
              have hwy : wk₀ ≤ w (σ r) := sortEquiv_mono w (le_of_lt (mem_suffixFin.mp hr))
              have hle0 := weight_le_totalWeight_of_mem w' hy
              have hscale_le_wk : scale ≤ wk₀ :=
                max_le (hw _) ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
              have hw'y : 1 ≤ w' (σ r) := (Nat.le_div_iff_mul_le hscale_pos).mpr (by omega)
              rw [hSmin_w', hemp, totalWeight_empty] at hle0; omega
            rw [hSmin_empty, totalWeight_empty] at hSmin_max
            rw [hemp, totalWeight_empty] at hPwt; omega
          obtain ⟨y, hy⟩ := hTne; have h1 := hT_ge y hy
          have h2 := weight_le_totalWeight_of_mem w hy; have : w (σ k₀) = wk₀ := rfl; omega
        rcases hsc_cas with hsc1 | ⟨hq_le, hq_hi⟩
        · have hSmax_eq : totalWeight w Smax = totalWeight w T := by
            simpa [totalWeight_def, w', hsc1] using hSmax_w'
          have hres := hfold.2.2 k₀ (List.mem_finRange k₀) hpref_le hlt_c false Smax
            (hmem_getD false Smax hcell_max)
            (hpack_sub hSmax_sub (by have := hPopt.1; omega) (by omega))
          rw [totalWeight_union_disjoint w (hdisj hSmax_sub), hSmax_eq] at hres
          exact (Nat.mul_le_mul_left kInv (hres.trans (by omega))).trans
            (Nat.mul_le_mul_right _ (Nat.le_succ kInv))
        · have hgap : totalWeight w Smax ≤ totalWeight w T + 2 * K * scale :=
            fptas_bucket_gap hK1 hscale_pos hq_le hq_hi hlt_c hT_le_c (fun y hy ↦ by
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hSmax_sub hy)
              exact sortEquiv_mono w (le_of_lt (mem_suffixFin.mp hr))) hSmax_w'
          have hbd : kInv * (2 * K * scale) ≤ totalWeight w Popt := by
            have h1 : kInv * (2 * K * scale) ≤ 4 * K * K * scale := by
              rw [show kInv * (2 * K * scale) = (2 * kInv * K) * scale by ring]
              refine Nat.mul_le_mul_right scale ?_
              rw [hK]; exact Nat.mul_le_mul_right kInv (by omega)
            omega
          by_cases hSmax_le : totalWeight w pref + totalWeight w Smax ≤ c
          · have hres := hfold.2.2 k₀ (List.mem_finRange k₀) hpref_le hlt_c false Smax
              (hmem_getD false Smax hcell_max) (hpack_sub hSmax_sub hSmax_le (by omega))
            rw [totalWeight_union_disjoint w (hdisj hSmax_sub)] at hres
            have h1 := Nat.mul_le_mul_left kInv (hres.trans (by omega :
              totalWeight w pref + totalWeight w Smax ≤ totalWeight w Popt + 2 * K * scale))
            rw [mul_add] at h1; rw [add_mul, one_mul]; omega
          · have h1 := Nat.mul_le_mul_left kInv
              (by omega : c ≤ totalWeight w Popt + 2 * K * scale)
            have h2 := Nat.mul_le_mul_left kInv hres_le_c
            rw [mul_add] at h1; rw [add_mul, one_mul]; omega

end ProportionalPackingApprox

end Optimization
