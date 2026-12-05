module

public import PaperLib.InformationTheory.Coding.GroupTesting.NestedProcedure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Pairwise Testing, Yao–Hwang Thresholds, and Malinovsky's Optimal Ordering Conjecture

The Generalized Pairwise Testing Algorithm (`PaperLib.InformationTheory.gpta`), Yao–Hwang pairwise
nested procedures (`PaperLib.InformationTheory.NestedTree.IsPairwiseNested`), monotone order
preservation versus two-unit order breaking, single-step expected-test recurrences
(`PaperLib.InformationTheory.expectedTests_gptaFinOn_first_two`), strict antitonicity of isolation
weights (`PaperLib.InformationTheory.isolationWeight`) on `[yaoHwangLower, yaoHwangUpper]`,
Malinovsky's optimal ordering conjecture
(`PaperLib.InformationTheory.MalinovskyOptimalOrderingConjecture`), unconditional `n ≤ 2` validity,
endpoint sharpness, and non-optimality of monotone orderings at `n = 4`.

## Main declarations

- `PaperLib.InformationTheory.gptaFinOn`, `PaperLib.InformationTheory.gptaFin`,
  `PaperLib.InformationTheory.gptaOn`, `PaperLib.InformationTheory.gpta`,
  `PaperLib.InformationTheory.NestedTree.IsPairwiseNestedOn`,
  `PaperLib.InformationTheory.NestedTree.IsPairwiseNested`,
  `PaperLib.InformationTheory.NestedTree.IsPairwiseNested.expectedTests_const_eq`.
- `PaperLib.InformationTheory.isOrderedNested_gpta`,
  `PaperLib.InformationTheory.gptaFin_eq_of_monotone`,
  `PaperLib.InformationTheory.expectedTests_gptaFinOn_singleton`,
  `PaperLib.InformationTheory.expectedTests_gptaFinOn_first_two`,
  `PaperLib.InformationTheory.expectedTests_gptaFinOn_first_two_of_le`,
  `PaperLib.InformationTheory.expectedTests_gptaFinOn_first_two_of_gt`,
  `PaperLib.InformationTheory.not_isOrderedNested_gpta_of_gt`.
- `PaperLib.InformationTheory.yaoHwangLower`, `PaperLib.InformationTheory.yaoHwangUpper`,
  `PaperLib.InformationTheory.isolationWeight`,
  `PaperLib.InformationTheory.strictAnti_isolationWeight`.
- `PaperLib.InformationTheory.MalinovskyOptimalOrderingConjectureAt`,
  `PaperLib.InformationTheory.MalinovskyOptimalOrderingConjecture`,
  `PaperLib.InformationTheory.malinovskyOptimalOrderingConjectureAt_iff_forall`,
  `PaperLib.InformationTheory.MalinovskyOptimalOrderingConjectureAt.exists_optimal_ordering`.
- `PaperLib.InformationTheory.expectedTests_gpta_le_of_card_le_two`,
  `PaperLib.InformationTheory.individualTestingTwo`,
  `PaperLib.InformationTheory.threePoolNestedThree`,
  `PaperLib.InformationTheory.expectedTests_gptaFin_three_const`,
  `PaperLib.InformationTheory.expectedTests_gptaFin_four_sub_swap`.
-/

public section
open scoped BigOperators
namespace PaperLib.InformationTheory
/-! ### 1. Generalized Pairwise Testing Algorithm and Pairwise Nested Family -/
private lemma card_sdiff_singleton_lt {α : Type*} [DecidableEq α] {B : Finset α} {x : α}
    (hx : x ∈ B) : (B \ {x}).card < B.card :=
  Finset.card_lt_card ⟨Finset.sdiff_subset, fun h ↦
    (Finset.mem_sdiff.mp (h hx)).2 (Finset.mem_singleton_self x)⟩

private lemma card_sdiff_pair_lt {α : Type*} [DecidableEq α] {B : Finset α} {x y : α}
    (hx : x ∈ B) : (B \ {x, y}).card < B.card :=
  Finset.card_lt_card ⟨Finset.sdiff_subset, fun h ↦
    (Finset.mem_sdiff.mp (h hx)).2 (Finset.mem_insert_self x {y})⟩

/-- Removing the minimum element of a finite set of size at least `2` leaves a nonempty set. -/
theorem sdiff_min_nonempty {α : Type*} [LinearOrder α] {B : Finset α} (hB : 2 ≤ B.card) :
    (B \ {B.min' (Finset.card_pos.mp (by omega))}).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
  intro hsub; have hcard := Finset.card_le_card hsub; simp at hcard; omega

private lemma min_first_two_props {n : ℕ} {B : Finset (Fin n)} (hB2 : 2 ≤ B.card) :
    let i₁ : Fin n := B.min' (Finset.card_pos.mp (by omega))
    let i₂ : Fin n := (B \ {i₁}).min' (sdiff_min_nonempty hB2)
    i₁ ∈ B ∧ i₂ ∈ B ∧ i₁ ≠ i₂ ∧ i₁ ≤ i₂ ∧ i₁ < i₂ ∧ ({i₁, i₂} : Finset (Fin n)) ⊆ B ∧
      (∀ k ∈ B, k = i₁ ∨ i₂ ≤ k) := by
  intro i₁ i₂; have hi₁ : i₁ ∈ B := Finset.min'_mem B _
  have hi₂_mem := Finset.mem_sdiff.mp (Finset.min'_mem (B \ {i₁}) (sdiff_min_nonempty hB2))
  have hne : i₁ ≠ i₂ := fun h ↦ hi₂_mem.2 (Finset.mem_singleton.mpr h.symm)
  have hle : i₁ ≤ i₂ := Finset.min'_le B i₂ hi₂_mem.1
  refine ⟨hi₁, hi₂_mem.1, hne, hle, lt_of_le_of_ne hle hne, fun x hx ↦ ?_, fun k hk ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx'; · exact hi₁
    · exact (Finset.mem_singleton.mp hx') ▸ hi₂_mem.1
  · by_cases hk1 : k = i₁; · exact Or.inl hk1
    · exact Or.inr (Finset.min'_le _ k (Finset.mem_sdiff.mpr ⟨hk, Finset.notMem_singleton.mpr hk1⟩))

/-- **Generalized Pairwise Testing Algorithm** on `B : Finset (Fin n)` under `p : Fin n → ℝ`:
terminates on `∅`, tests `B` directly when `B.card = 1`, and when `2 ≤ B.card` tests the two
smallest elements `{i₁, i₂}` of `B`, testing `{if p i₁ ≤ p i₂ then i₁ else i₂}` on `true`. -/
noncomputable def gptaFinOn {n : ℕ} (p : Fin n → ℝ) (B : Finset (Fin n)) : NestedTree (Fin n) :=
  if _h0 : B.card = 0 then .stop else if _h1 : B.card = 1 then .test B .stop .stop else
    let i₁ : Fin n := B.min' (Finset.card_pos.mp (by omega))
    let i₂ : Fin n := (B \ {i₁}).min' (sdiff_min_nonempty (by omega))
    let j : Fin n := if p i₁ ≤ p i₂ then i₁ else i₂
    .test {i₁, i₂} (.test {j} (gptaFinOn p (B \ {j})) (gptaFinOn p (B \ {i₁, i₂})))
      (gptaFinOn p (B \ {i₁, i₂}))
termination_by B.card
decreasing_by
  · have hi₁ : i₁ ∈ B := Finset.min'_mem B _
    have hi₂ : i₂ ∈ B := (Finset.mem_sdiff.mp (Finset.min'_mem (B \ {i₁}) _)).1
    exact card_sdiff_singleton_lt (by split_ifs <;> assumption)
  · exact card_sdiff_pair_lt (Finset.min'_mem B _)

/-- Definitional unfolding of `PaperLib.InformationTheory.gptaFinOn`. -/
theorem gptaFinOn_def {n : ℕ} (p : Fin n → ℝ) (B : Finset (Fin n)) :
    gptaFinOn p B = if _h0 : B.card = 0 then .stop
      else if _h1 : B.card = 1 then .test B .stop .stop else
        let i₁ : Fin n := B.min' (Finset.card_pos.mp (by omega))
        let i₂ : Fin n := (B \ {i₁}).min' (sdiff_min_nonempty (by omega))
        let j : Fin n := if p i₁ ≤ p i₂ then i₁ else i₂
        .test {i₁, i₂} (.test {j} (gptaFinOn p (B \ {j})) (gptaFinOn p (B \ {i₁, i₂})))
          (gptaFinOn p (B \ {i₁, i₂})) := by rw [gptaFinOn]

@[simp] theorem gptaFinOn_empty {n : ℕ} (p : Fin n → ℝ) : gptaFinOn p ∅ = .stop := by
  rw [gptaFinOn_def]; simp

/-- On a singleton unclassified set, `gptaFinOn` tests `B` and terminates on both outcomes. -/
theorem gptaFinOn_of_card_eq_one {n : ℕ} (p : Fin n → ℝ) {B : Finset (Fin n)}
    (hB : B.card = 1) : gptaFinOn p B = .test B .stop .stop := by rw [gptaFinOn_def]; simp [hB]

@[simp] theorem gptaFinOn_singleton {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    gptaFinOn p {i} = .test {i} .stop .stop :=
  gptaFinOn_of_card_eq_one p (Finset.card_singleton i)

/-- Step unfolding of `gptaFinOn p B` when `2 ≤ B.card`. -/
theorem gptaFinOn_of_two_le_card {n : ℕ} (p : Fin n → ℝ) {B : Finset (Fin n)} (hB : 2 ≤ B.card) :
    let i₁ : Fin n := B.min' (Finset.card_pos.mp (by omega))
    let i₂ : Fin n := (B \ {i₁}).min' (sdiff_min_nonempty hB)
    let j : Fin n := if p i₁ ≤ p i₂ then i₁ else i₂
    gptaFinOn p B = .test {i₁, i₂}
      (.test {j} (gptaFinOn p (B \ {j})) (gptaFinOn p (B \ {i₁, i₂})))
      (gptaFinOn p (B \ {i₁, i₂})) := by
  rw [gptaFinOn_def]; simp [show B.card ≠ 0 by omega, show B.card ≠ 1 by omega]

private lemma gptaFinOn_eq_of_first_two {n : ℕ} (p : Fin n → ℝ) {B : Finset (Fin n)}
    {i₁ i₂ : Fin n} (hi₁ : i₁ ∈ B) (hi₂ : i₂ ∈ B) (hlt : i₁ < i₂)
    (hfirst : ∀ k ∈ B, k = i₁ ∨ i₂ ≤ k) :
    let j : Fin n := if p i₁ ≤ p i₂ then i₁ else i₂
    gptaFinOn p B = .test {i₁, i₂}
      (.test {j} (gptaFinOn p (B \ {j})) (gptaFinOn p (B \ {i₁, i₂})))
      (gptaFinOn p (B \ {i₁, i₂})) := by
  have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ B := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'; · exact hi₁
    · exact (Finset.mem_singleton.mp hx') ▸ hi₂
  have hB2 : 2 ≤ B.card := by
    have hcard := Finset.card_le_card hsub; rwa [Finset.card_pair hlt.ne] at hcard
  have hstep := gptaFinOn_of_two_le_card p hB2; dsimp only at hstep ⊢
  set m₂ : Fin n := (B \ {B.min' (Finset.card_pos.mp (by omega))}).min' (sdiff_min_nonempty hB2)
  have hm₁ : ∀ h, B.min' h = i₁ := fun _ ↦ le_antisymm (Finset.min'_le B i₁ hi₁)
    (Finset.le_min' B _ _ fun k hk ↦ (hfirst k hk).elim (fun h ↦ h.ge) (hlt.le.trans ·))
  have hm₂ : m₂ = i₂ := by
    refine le_antisymm (Finset.min'_le _ i₂ ?_) (Finset.le_min' _ _ _ fun k hk ↦ ?_)
    · rw [hm₁]; exact Finset.mem_sdiff.mpr ⟨hi₂, Finset.notMem_singleton.mpr hlt.ne'⟩
    · rw [hm₁, Finset.mem_sdiff, Finset.mem_singleton] at hk
      exact (hfirst k hk.1).resolve_left hk.2
  rwa [hm₂, hm₁] at hstep

/-- **Generalized Pairwise Testing Algorithm** on the full population `Fin n` under `p`. -/
noncomputable def gptaFin {n : ℕ} (p : Fin n → ℝ) : NestedTree (Fin n) := gptaFinOn p Finset.univ

/-- Definitional unfolding of `PaperLib.InformationTheory.gptaFin`. -/
theorem gptaFin_def {n : ℕ} (p : Fin n → ℝ) : gptaFin p = gptaFinOn p Finset.univ := by rfl

/-- **Generalized Pairwise Testing Algorithm** on `B : Finset U` relative to `u : Fin n ≃ U`. -/
noncomputable def gptaOn {U : Type*} {n : ℕ} (u : Fin n ≃ U) (p : U → ℝ)
    (B : Finset U) : NestedTree U :=
  (gptaFinOn (p ∘ u) (B.map u.symm.toEmbedding)).map u.toEmbedding

/-- Definitional unfolding of `PaperLib.InformationTheory.gptaOn`. -/
theorem gptaOn_def {U : Type*} {n : ℕ} (u : Fin n ≃ U) (p : U → ℝ) (B : Finset U) :
    gptaOn u p B = (gptaFinOn (p ∘ u) (B.map u.symm.toEmbedding)).map u.toEmbedding := by rfl

/-- **Generalized Pairwise Testing Algorithm** on `U` ordered by `u : Fin n ≃ U` under `p`. -/
noncomputable def gpta {U : Type*} {n : ℕ} (u : Fin n ≃ U) (p : U → ℝ) : NestedTree U :=
  (gptaFin (p ∘ u)).map u.toEmbedding

/-- Definitional unfolding of `PaperLib.InformationTheory.gpta`. -/
theorem gpta_def {U : Type*} {n : ℕ} (u : Fin n ≃ U) (p : U → ℝ) :
    gpta u p = (gptaFin (p ∘ u)).map u.toEmbedding := by rfl

/-- On a finite population `U`, `gpta u p` agrees with `gptaOn u p Finset.univ`. -/
theorem gpta_eq_gptaOn_univ {U : Type*} [Fintype U] {n : ℕ} (u : Fin n ≃ U)
    (p : U → ℝ) : gpta u p = gptaOn u p Finset.univ := by
  rw [gpta_def, gptaFin_def, gptaOn_def,
    show (Finset.univ : Finset U).map u.symm.toEmbedding = Finset.univ by ext; simp]

/-- Expected test count of `gpta u p` on `U` equals that of `gptaFin (p ∘ u)` on `Fin n`. -/
theorem expectedTests_gpta {U : Type*} [Fintype U] {n : ℕ} (u : Fin n ≃ U) (p : U → ℝ) :
    (gpta u p).expectedTests p = (gptaFin (p ∘ u)).expectedTests (p ∘ u) :=
  NestedTree.expectedTests_map u p (gptaFin (p ∘ u))
namespace NestedTree
/-- Stagewise Yao–Hwang pairwise nested strategy on `B : Finset U`: stops on `∅`, tests `B` when
`B.card = 1`, and when `2 ≤ B.card` tests a pair `S ⊆ B` followed on `true` by `{u₀} ⊆ S`. -/
def IsPairwiseNestedOn {U : Type*} [DecidableEq U] (B : Finset U) : NestedTree U → Prop
  | .stop => B = ∅
  | .test S pos neg => (B.card = 1 ∧ S = B ∧ pos = .stop ∧ neg = .stop) ∨
      (2 ≤ B.card ∧ S ⊆ B ∧ S.card = 2 ∧ neg.IsPairwiseNestedOn (B \ S) ∧
        match pos with
        | .stop => False
        | .test I₁ pos₁ pos₀ => (∃ u₀ ∈ S, I₁ = {u₀} ∧ pos₁.IsPairwiseNestedOn (B \ {u₀})) ∧
            pos₀.IsPairwiseNestedOn (B \ S))

@[simp, grind =] theorem isPairwiseNestedOn_stop {U : Type*} [DecidableEq U] (B : Finset U) :
    (stop : NestedTree U).IsPairwiseNestedOn B ↔ B = ∅ := by exact Iff.rfl

@[simp, grind =] theorem isPairwiseNestedOn_test {U : Type*} [DecidableEq U] (B S : Finset U)
    (pos neg : NestedTree U) :
    (test S pos neg).IsPairwiseNestedOn B ↔ (B.card = 1 ∧ S = B ∧ pos = .stop ∧ neg = .stop) ∨
      (2 ≤ B.card ∧ S ⊆ B ∧ S.card = 2 ∧ neg.IsPairwiseNestedOn (B \ S) ∧ ∃ u₀ ∈ S, ∃ pos₁ pos₀,
        pos = .test {u₀} pos₁ pos₀ ∧ pos₁.IsPairwiseNestedOn (B \ {u₀}) ∧
          pos₀.IsPairwiseNestedOn (B \ S)) := by
  conv_lhs => rw [IsPairwiseNestedOn.eq_def]
  refine or_congr_right (and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  cases pos with
  | stop => simp
  | test I₁ pos₁ pos₀ =>
    refine ⟨fun ⟨⟨u₀, hu₀, hI, hp₁⟩, hp₀⟩ ↦ ⟨u₀, hu₀, pos₁, pos₀, hI ▸ rfl, hp₁, hp₀⟩, ?_⟩
    rintro ⟨u₀, hu₀, _, _, heq, hp₁, hp₀⟩
    obtain ⟨rfl, rfl, rfl⟩ := NestedTree.test.inj heq; exact ⟨⟨u₀, hu₀, rfl, hp₁⟩, hp₀⟩

/-- Definitional characterization of
`PaperLib.InformationTheory.NestedTree.IsPairwiseNestedOn`. -/
theorem isPairwiseNestedOn_def {U : Type*} [DecidableEq U] (B : Finset U) (t : NestedTree U) :
    t.IsPairwiseNestedOn B = match t with
      | .stop => B = ∅
      | .test S pos neg => (B.card = 1 ∧ S = B ∧ pos = .stop ∧ neg = .stop) ∨
        (2 ≤ B.card ∧ S ⊆ B ∧ S.card = 2 ∧ neg.IsPairwiseNestedOn (B \ S) ∧ ∃ u₀ ∈ S, ∃ pos₁ pos₀,
          pos = .test {u₀} pos₁ pos₀ ∧ pos₁.IsPairwiseNestedOn (B \ {u₀}) ∧
            pos₀.IsPairwiseNestedOn (B \ S)) := by
  cases t with | stop => rfl | test S pos neg => exact propext (isPairwiseNestedOn_test B S pos neg)

/-- Stagewise Yao–Hwang pairwise nested strategy on the full finite population `Finset.univ`. -/
def IsPairwiseNested {U : Type*} [Fintype U] [DecidableEq U] (t : NestedTree U) : Prop :=
  t.IsPairwiseNestedOn Finset.univ

/-- Definitional unfolding of `PaperLib.InformationTheory.NestedTree.IsPairwiseNested`. -/
theorem isPairwiseNested_def {U : Type*} [Fintype U] [DecidableEq U] (t : NestedTree U) :
    t.IsPairwiseNested = t.IsPairwiseNestedOn Finset.univ := by rfl

@[simp, grind =] theorem isPairwiseNested_iff {U : Type*} [Fintype U] [DecidableEq U]
    {t : NestedTree U} : t.IsPairwiseNested ↔ t.IsPairwiseNestedOn Finset.univ := by exact Iff.rfl

/-- Every stagewise pairwise nested strategy on `B` is a Sobel–Groll binomial nested strategy. -/
theorem IsPairwiseNestedOn.isBinomialNestedOn {U : Type*} [DecidableEq U] {B : Finset U}
    {t : NestedTree U} (ht : t.IsPairwiseNestedOn B) : t.IsBinomialNestedOn B := by
  have hrec : ∀ m : ℕ, ∀ B : Finset U, B.card = m → ∀ t : NestedTree U,
      t.IsPairwiseNestedOn B → t.IsBinomialNestedOn B := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hcard t ht; cases t with
      | stop => obtain rfl := (isPairwiseNestedOn_stop B).mp ht; simp
      | test S pos neg =>
        rcases (isPairwiseNestedOn_test B S pos neg).mp ht with
          ⟨hB1, rfl, rfl, rfl⟩ | ⟨_, hSB, hS2, hneg, u₀, hu₀, pos₁, pos₀, rfl, hpos₁, hpos₀⟩
        · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hB1; simp
        · obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
          have hltS : (B \ S).card < m := hcard ▸ Finset.card_lt_card ⟨Finset.sdiff_subset,
            fun h ↦ (Finset.mem_sdiff.mp (h (hSB hx))).2 hx⟩
          have hssub : ({u₀} : Finset U) ⊂ S := ⟨Finset.singleton_subset_iff.mpr hu₀, fun h ↦ by
            have hc := Finset.card_le_card h; simp [hS2] at hc⟩
          have hrem1 : (S \ {u₀}).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hu₀),
              Finset.card_singleton, hS2]
          rw [isBinomialNestedOn_test_of_two_le_card (by omega)]
          refine ⟨hSB, isContaminatedNestedOn_iff.mpr ⟨hSB, by omega, ?_⟩,
            ih _ hltS _ rfl neg hneg⟩
          rw [isContaminatedNestedAux_test]
          exact ⟨Finset.singleton_nonempty u₀, hssub,
            by simp [ih _ (hcard ▸ card_sdiff_singleton_lt (hSB hu₀)) _ rfl pos₁ hpos₁],
            by simp [hrem1, ih _ hltS _ rfl pos₀ hpos₀]⟩
  exact hrec B.card B rfl t ht

/-- Every stagewise pairwise nested strategy on `U` is a valid Sobel–Groll nested procedure. -/
theorem IsPairwiseNested.isBinomialNested {U : Type*} [Fintype U] [DecidableEq U]
    {t : NestedTree U} (ht : t.IsPairwiseNested) : t.IsBinomialNested := by
  rw [isBinomialNested_iff]
  exact ht.isBinomialNestedOn

private lemma map_sdiff_emb {U U' : Type*} [DecidableEq U] [DecidableEq U'] (e : U ↪ U')
    (A B : Finset U) : (A \ B).map e = A.map e \ B.map e := by
  ext x; simp only [Finset.mem_map, Finset.mem_sdiff]
  exact ⟨fun ⟨a, ⟨haA, haB⟩, hax⟩ ↦ ⟨⟨a, haA, hax⟩, fun ⟨b, hbB, hbx⟩ ↦
    haB (e.injective (hax.trans hbx.symm) ▸ hbB)⟩,
    fun ⟨⟨a, haA, hax⟩, hnot⟩ ↦ ⟨a, ⟨haA, fun haB ↦ hnot ⟨a, haB, hax⟩⟩, hax⟩⟩

/-- Embedding invariance of `PaperLib.InformationTheory.NestedTree.IsPairwiseNestedOn`. -/
@[simp] theorem isPairwiseNestedOn_map_iff {U U' : Type*} [DecidableEq U] [DecidableEq U']
    (e : U ↪ U') {B : Finset U} {t : NestedTree U} :
    (t.map e).IsPairwiseNestedOn (B.map e) ↔ t.IsPairwiseNestedOn B := by
  have hrec : ∀ m : ℕ, ∀ B : Finset U, B.card = m → ∀ t : NestedTree U,
      (t.map e).IsPairwiseNestedOn (B.map e) ↔ t.IsPairwiseNestedOn B := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hcard t; cases t with
      | stop => simp
      | test S pos neg =>
        simp only [map_test, isPairwiseNestedOn_test, Finset.card_map, Finset.map_inj]
        refine or_congr (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_) ?_
        · exact ⟨fun ⟨hp, hn⟩ ↦ ⟨map_injective e (by simpa using hp),
            map_injective e (by simpa using hn)⟩, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
        · refine and_congr_right fun _ ↦ ?_; rw [Finset.map_subset_map, ← map_sdiff_emb]
          refine and_congr_right fun hSB ↦ and_congr_right fun hS2 ↦ ?_
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
          have hltS : (B \ S).card < m := hcard ▸ Finset.card_lt_card ⟨Finset.sdiff_subset,
            fun h ↦ (Finset.mem_sdiff.mp (h (hSB hx))).2 hx⟩
          rw [ih _ hltS (B \ S) rfl neg]; refine and_congr_right fun _ ↦ ?_; cases pos with
          | stop => simp
          | test I₁ pos₁ pos₀ =>
            simp only [map_test, test.injEq]; constructor
            · rintro ⟨u', hu', _, _, ⟨hI₁, rfl, rfl⟩, hpos₁, hpos₀⟩
              obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu'
              obtain rfl : I₁ = {u₀} := Finset.map_inj.mp (by simpa using hI₁)
              rw [show B.map e \ {e u₀} = (B \ {u₀}).map e by rw [map_sdiff_emb]; simp] at hpos₁
              exact ⟨u₀, hu₀, pos₁, pos₀, ⟨rfl, rfl, rfl⟩,
                (ih _ (hcard ▸ card_sdiff_singleton_lt (hSB hu₀)) _ rfl pos₁).mp hpos₁,
                (ih _ hltS _ rfl pos₀).mp hpos₀⟩
            · rintro ⟨u₀, hu₀, _, _, ⟨rfl, rfl, rfl⟩, hpos₁, hpos₀⟩
              refine ⟨e u₀, Finset.mem_map_of_mem e hu₀, pos₁.map e, pos₀.map e,
                ⟨by simp, rfl, rfl⟩, ?_, (ih _ hltS _ rfl pos₀).mpr hpos₀⟩
              rw [show B.map e \ {e u₀} = (B \ {u₀}).map e by rw [map_sdiff_emb]; simp]
              exact (ih _ (hcard ▸ card_sdiff_singleton_lt (hSB hu₀)) _ rfl pos₁).mpr hpos₁
  exact hrec B.card B rfl t

/-- Bijection invariance of `PaperLib.InformationTheory.NestedTree.IsPairwiseNested` under
`e : U ≃ U'`. -/
theorem isPairwiseNested_map_equiv_iff {U U' : Type*} [Fintype U] [Fintype U']
    [DecidableEq U] [DecidableEq U'] (e : U ≃ U') {t : NestedTree U} :
    (t.map e.toEmbedding).IsPairwiseNested ↔ t.IsPairwiseNested := by
  rw [isPairwiseNested_iff, ← show (Finset.univ : Finset U).map e.toEmbedding = Finset.univ by
    ext; simp, isPairwiseNestedOn_map_iff, isPairwiseNested_iff]
end NestedTree
/-- `gptaFinOn p B` is a stagewise pairwise nested strategy on `B`. -/
theorem isPairwiseNestedOn_gptaFinOn {n : ℕ} (p : Fin n → ℝ) (B : Finset (Fin n)) :
    (gptaFinOn p B).IsPairwiseNestedOn B := by
  have hrec : ∀ m : ℕ, ∀ B : Finset (Fin n), B.card = m →
      (gptaFinOn p B).IsPairwiseNestedOn B := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hcard; rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
      · obtain rfl : B = ∅ := Finset.card_eq_zero.mp (by omega); simp
      · rw [gptaFinOn_of_card_eq_one p hcard, NestedTree.isPairwiseNestedOn_test]
        exact Or.inl ⟨hcard, rfl, rfl, rfl⟩
      · have hB2 : 2 ≤ B.card := by omega
        obtain ⟨hi₁, _, hne, _, _, hSB, _⟩ := min_first_two_props hB2
        have hstep := gptaFinOn_of_two_le_card p hB2
        dsimp only at hstep; rw [hstep, NestedTree.isPairwiseNestedOn_test]
        let i₁ : Fin n := B.min' (Finset.card_pos.mp (by omega))
        let i₂ : Fin n := (B \ {i₁}).min' (sdiff_min_nonempty hB2)
        let j : Fin n := if p i₁ ≤ p i₂ then i₁ else i₂
        have hjS : j ∈ ({i₁, i₂} : Finset (Fin n)) := by dsimp only [j]; split_ifs <;> simp
        exact Or.inr ⟨hB2, hSB, Finset.card_pair hne,
          ih _ (hcard ▸ card_sdiff_pair_lt hi₁) _ rfl, j, hjS, _, _, rfl,
          ih _ (hcard ▸ card_sdiff_singleton_lt (hSB hjS)) _ rfl,
          ih _ (hcard ▸ card_sdiff_pair_lt hi₁) _ rfl⟩
  exact hrec B.card B rfl

/-- `gptaFin p` is a stagewise pairwise nested strategy on `Fin n`. -/
theorem isPairwiseNested_gptaFin {n : ℕ} (p : Fin n → ℝ) : (gptaFin p).IsPairwiseNested :=
  isPairwiseNestedOn_gptaFinOn p Finset.univ

/-- `gptaOn u p B` is a stagewise pairwise nested strategy on `B`. -/
theorem isPairwiseNestedOn_gptaOn {U : Type*} [DecidableEq U] {n : ℕ} (u : Fin n ≃ U)
    (p : U → ℝ) (B : Finset U) : (gptaOn u p B).IsPairwiseNestedOn B := by
  rw [gptaOn_def]; convert (NestedTree.isPairwiseNestedOn_map_iff u.toEmbedding).mpr
    (isPairwiseNestedOn_gptaFinOn (p ∘ u) (B.map u.symm.toEmbedding)) using 1; ext; simp

/-- `gpta u p` is a stagewise pairwise nested strategy on `U`. -/
theorem isPairwiseNested_gpta {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ} (u : Fin n ≃ U)
    (p : U → ℝ) : (gpta u p).IsPairwiseNested :=
  (NestedTree.isPairwiseNested_map_equiv_iff u).mpr (isPairwiseNested_gptaFin (p ∘ u))

/-- `gptaFinOn p B` is a valid Sobel–Groll binomial nested strategy on `B`. -/
theorem isBinomialNestedOn_gptaFinOn {n : ℕ} (p : Fin n → ℝ) (B : Finset (Fin n)) :
    (gptaFinOn p B).IsBinomialNestedOn B := (isPairwiseNestedOn_gptaFinOn p B).isBinomialNestedOn

/-- `gptaFin p` is a valid Sobel–Groll nested procedure on `Fin n`. -/
theorem isBinomialNested_gptaFin {n : ℕ} (p : Fin n → ℝ) : (gptaFin p).IsBinomialNested :=
  (isPairwiseNested_gptaFin p).isBinomialNested

/-- `gpta u p` is a valid Sobel–Groll nested procedure on `U`. -/
theorem isBinomialNested_gpta {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ} (u : Fin n ≃ U)
    (p : U → ℝ) : (gpta u p).IsBinomialNested := (isPairwiseNested_gpta u p).isBinomialNested

private def homogeneousPairwiseCost (p₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => 2 - (1 - p₀) ^ 2 + p₀ * homogeneousPairwiseCost p₀ (m + 1) +
      (1 - p₀) * homogeneousPairwiseCost p₀ m

private lemma expectedTests_const_eq_homogeneousPairwiseCost {U : Type*} [Fintype U]
    [DecidableEq U] (p₀ : ℝ) :
    ∀ m : ℕ, ∀ B : Finset U, B.card = m → ∀ t : NestedTree U, t.IsPairwiseNestedOn B →
      t.expectedTests (fun _ ↦ p₀) = homogeneousPairwiseCost p₀ m := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B hcard t ht; cases t with
    | stop =>
      obtain rfl := (NestedTree.isPairwiseNestedOn_stop B).mp ht; subst hcard
      simp [homogeneousPairwiseCost]
    | test S pos neg =>
      rcases (NestedTree.isPairwiseNestedOn_test B S pos neg).mp ht with
        ⟨hB1, rfl, rfl, rfl⟩ | ⟨hB2, hSB, hS2, hneg, u₀, hu₀, pos₁, pos₀, rfl, hpos₁, hpos₀⟩
      · subst hcard; rw [hB1]; obtain ⟨u₀, rfl⟩ := Finset.card_eq_one.mp hB1
        rw [NestedTree.expectedTests_test_singleton (fun _ ↦ p₀) (Finset.mem_singleton_self u₀)
          (by simp) (by simp)]; simp [homogeneousPairwiseCost]
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS2
        obtain ⟨u₁, hne, hpair⟩ : ∃ u₁ : U, u₀ ≠ u₁ ∧ ({x, y} : Finset U) = {u₀, u₁} := by
          rcases Finset.mem_insert.mp hu₀ with rfl | hy; · exact ⟨y, hxy, rfl⟩
          · obtain rfl := Finset.mem_singleton.mp hy
            exact ⟨x, hxy.symm, Finset.pair_comm x u₀⟩
        have hcard1 : (B \ {u₀}).card = k + 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
            (Finset.singleton_subset_iff.mpr (hSB hu₀)), Finset.card_singleton, hcard]; omega
        have hcard2 : (B \ {x, y}).card = k := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSB, Finset.card_pair hxy, hcard]; omega
        have hpos_cont := ((NestedTree.isBinomialNestedOn_test_of_two_le_card
          (by rw [Finset.card_pair hxy])).mp ht.isBinomialNestedOn).2.1
        rw [NestedTree.expectedTests_test_group (fun _ ↦ p₀) hSB (by rw [Finset.card_pair hxy])
          hpos_cont hneg.isBinomialNestedOn,
          NestedTree.contaminatedMassTests_test_single_single (fun _ ↦ p₀) hne hpair hSB
            hpos₁.isBinomialNestedOn hpos₀.isBinomialNestedOn,
          ih (k + 1) (by omega) _ hcard1 pos₁ hpos₁, ih k (by omega) _ hcard2 pos₀ hpos₀,
          ih k (by omega) _ hcard2 neg hneg,
          show pureProb (fun _ : U ↦ p₀) {x, y} = (1 - p₀) ^ 2 by
            rw [pureProb_def, Finset.prod_pair hxy]; ring, homogeneousPairwiseCost]; ring

/-- **Homogeneous cost invariance of pairwise nested strategies**: under any constant defect
probability `p₀ : ℝ`, every stagewise pairwise nested strategy on `U` achieves the same expected
number of tests as `gptaFin` on `Fin (Fintype.card U)`. -/
theorem NestedTree.IsPairwiseNested.expectedTests_const_eq {U : Type*} [Fintype U] [DecidableEq U]
    {t : NestedTree U} (ht : t.IsPairwiseNested) (p₀ : ℝ) :
    t.expectedTests (fun _ ↦ p₀) =
      (gptaFin (fun _ : Fin (Fintype.card U) ↦ p₀)).expectedTests (fun _ ↦ p₀) := by
  rw [expectedTests_const_eq_homogeneousPairwiseCost p₀ (Fintype.card U) Finset.univ
      Finset.card_univ t ht,
    expectedTests_const_eq_homogeneousPairwiseCost p₀ (Fintype.card U) Finset.univ
      (Finset.card_fin _) _ (isPairwiseNested_gptaFin _)]

/-! ### 2. Order Preservation, Order Breaking, and Expected-Test Step Identities -/

/-- When `p : Fin n → ℝ` is monotone, `gptaFinOn p B` preserves the standard linear order on
`Fin n` at every binomial and contaminated step. -/
theorem isOrderedBinomialOn_gptaFinOn {n : ℕ} {p : Fin n → ℝ} (hp : Monotone p)
    (B : Finset (Fin n)) : (gptaFinOn p B).IsOrderedBinomialOn B := by
  have hrec : ∀ m : ℕ, ∀ B : Finset (Fin n), B.card = m →
      (gptaFinOn p B).IsOrderedBinomialOn B := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hcard; rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
      · obtain rfl : B = ∅ := Finset.card_eq_zero.mp (by omega); simp
      · rw [gptaFinOn_of_card_eq_one p hcard, NestedTree.isOrderedBinomialOn_test]
        exact ⟨Finset.card_pos.mp (by omega), Finset.Subset.rfl, isLeftmostPrefix_self B,
          by simp [hcard], by simp⟩
      · have hB2 : 2 ≤ B.card := by omega
        obtain ⟨i₁, i₂, hi₁, hi₂, hne, hle12, hlt12, hSB, hfirst⟩ :
            ∃ i₁ i₂ : Fin n, i₁ ∈ B ∧ i₂ ∈ B ∧ i₁ ≠ i₂ ∧ i₁ ≤ i₂ ∧ i₁ < i₂ ∧
              ({i₁, i₂} : Finset (Fin n)) ⊆ B ∧ (∀ k ∈ B, k = i₁ ∨ i₂ ≤ k) :=
          ⟨_, _, min_first_two_props hB2⟩
        have hprefS : IsLeftmostPrefix B {i₁, i₂} := isLeftmostPrefix_iff.mpr ⟨hSB,
          fun a ha b hb hab ↦ by
            rcases hfirst a ha with rfl | hi2_le_a; · simp
            · rcases Finset.mem_insert.mp hb with rfl | hb2
              · exact absurd (le_antisymm hle12 (hi2_le_a.trans hab)) hne
              · obtain rfl := Finset.mem_singleton.mp hb2; simp [le_antisymm hab hi2_le_a]⟩
        have hpref1 : IsLeftmostPrefix ({i₁, i₂} : Finset (Fin n)) {i₁} :=
          isLeftmostPrefix_iff.mpr ⟨by simp, fun a ha b hb hab ↦ by
            obtain rfl := Finset.mem_singleton.mp hb
            rcases Finset.mem_insert.mp ha with rfl | ha2; · simp
            · obtain rfl := Finset.mem_singleton.mp ha2
              exact absurd (le_antisymm hle12 hab) hne⟩
        have hssub : ({i₁} : Finset (Fin n)) ⊂ {i₁, i₂} :=
          ⟨by simp, fun h ↦ hne (Finset.mem_singleton.mp (h (by simp))).symm⟩
        have hrem1 : (({i₁, i₂} : Finset (Fin n)) \ {i₁}).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by simp), Finset.card_pair hne]; simp
        have hlt1 : (B \ {i₁}).card < m := hcard ▸ card_sdiff_singleton_lt hi₁
        have hlt2 : (B \ {i₁, i₂}).card < m := hcard ▸ card_sdiff_pair_lt hi₁
        have hstep := gptaFinOn_eq_of_first_two p hi₁ hi₂ hlt12 hfirst
        dsimp only at hstep; rw [ite_eq_left (hp hle12)] at hstep
        rw [hstep, NestedTree.isOrderedBinomialOn_test]
        refine ⟨by simp, hSB, hprefS, ?_, ih _ hlt2 _ rfl⟩
        rw [Finset.card_pair hne]; simp only [Nat.reduceEqDiff, ↓reduceIte,
          NestedTree.isOrderedContaminatedAux_test]
        exact ⟨Finset.singleton_nonempty i₁, hssub, hpref1,
          by simp [ih _ hlt1 _ rfl], by simp [hrem1, ih _ hlt2 _ rfl]⟩
  exact hrec B.card B rfl

/-- When `p : Fin n → ℝ` is monotone, `gptaFin p` is an ordered nested procedure on `Fin n`. -/
theorem isOrderedNestedFin_gptaFin {n : ℕ} {p : Fin n → ℝ} (hp : Monotone p) :
    (gptaFin p).IsOrderedNestedFin := by
  rw [NestedTree.isOrderedNestedFin_iff]
  exact isOrderedBinomialOn_gptaFinOn hp Finset.univ

/-- When `p ∘ u : Fin n → ℝ` is monotone, `gpta u p` is an ordered nested procedure preserving
`u`. -/
theorem isOrderedNested_gpta {U : Type*} [Fintype U] {n : ℕ} {u : Fin n ≃ U} {p : U → ℝ}
    (hp : Monotone (p ∘ u)) : (gpta u p).IsOrderedNested u :=
  (NestedTree.isOrderedNested_map_iff u).mpr (isOrderedNestedFin_gptaFin hp)

private lemma eq_pair_min_of_isLeftmostPrefix {n : ℕ} {B S : Finset (Fin n)} (hB : 2 ≤ B.card)
    (hS2 : S.card = 2) (hpref : IsLeftmostPrefix B S) :
    let i₁ : Fin n := B.min' (Finset.card_pos.mp (by omega))
    let i₂ : Fin n := (B \ {i₁}).min' (sdiff_min_nonempty hB)
    S = {i₁, i₂} := by
  intro i₁ i₂; obtain ⟨hi₁B, hi₂B, hne, _, _, _, _⟩ := min_first_two_props hB
  obtain ⟨s₀, hs₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hi₁S : i₁ ∈ S := (isLeftmostPrefix_iff.mp hpref).2 i₁ hi₁B s₀ hs₀
    (Finset.min'_le B s₀ ((isLeftmostPrefix_iff.mp hpref).1 hs₀))
  obtain ⟨s₁, hs₁⟩ : (S \ {i₁}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    intro hsub; have hc := Finset.card_le_card hsub; simp [hS2] at hc
  obtain ⟨hs₁S, hs₁ne⟩ := Finset.mem_sdiff.mp hs₁
  have hi₂S : i₂ ∈ S := (isLeftmostPrefix_iff.mp hpref).2 i₂ hi₂B s₁ hs₁S
    (Finset.min'_le _ s₁ (Finset.mem_sdiff.mpr ⟨(isLeftmostPrefix_iff.mp hpref).1 hs₁S, hs₁ne⟩))
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hS2, Finset.card_pair hne])).symm
  rcases Finset.mem_insert.mp hx with rfl | hx'; · exact hi₁S
  · exact (Finset.mem_singleton.mp hx') ▸ hi₂S

/-- `gptaFinOn (fun i ↦ (i.1 : ℝ)) B` is the unique strategy on `B : Finset (Fin n)` that is
simultaneously stagewise pairwise nested and ordered. -/
theorem isPairwiseNestedOn_and_isOrderedBinomialOn_iff {n : ℕ} {B : Finset (Fin n)}
    {t : NestedTree (Fin n)} :
    t.IsPairwiseNestedOn B ∧ t.IsOrderedBinomialOn B ↔
      t = gptaFinOn (fun i : Fin n ↦ (i.1 : ℝ)) B := by
  have hmono : Monotone (fun i : Fin n ↦ (i.1 : ℝ)) := fun _ _ h ↦ Nat.cast_le.mpr h
  refine ⟨?_, fun h ↦ h ▸ ⟨isPairwiseNestedOn_gptaFinOn _ B, isOrderedBinomialOn_gptaFinOn hmono B⟩⟩
  have hrec : ∀ m : ℕ, ∀ B : Finset (Fin n), B.card = m → ∀ t : NestedTree (Fin n),
      t.IsPairwiseNestedOn B → t.IsOrderedBinomialOn B →
        t = gptaFinOn (fun i : Fin n ↦ (i.1 : ℝ)) B := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hcard t hpair hord; cases t with
      | stop => obtain rfl := (NestedTree.isPairwiseNestedOn_stop B).mp hpair; simp
      | test S pos neg =>
        rcases (NestedTree.isPairwiseNestedOn_test B S pos neg).mp hpair with
          ⟨hB1, rfl, rfl, rfl⟩ | ⟨hB2, _, hS2, hneg_p, u₀, hu₀, pos₁, pos₀, rfl, hpos₁_p, hpos₀_p⟩
        · rw [gptaFinOn_of_card_eq_one _ hB1]
        · obtain ⟨_, _, hprefS, hpos_o, hneg_o⟩ :=
            (NestedTree.isOrderedBinomialOn_test B S _ neg).mp hord
          set i₁ : Fin n := B.min' (Finset.card_pos.mp (by omega))
          set i₂ : Fin n := (B \ {i₁}).min' (sdiff_min_nonempty hB2)
          have ⟨hi₁B, hi₂B, _, hle12, hlt12, _, hfirst⟩ :
              i₁ ∈ B ∧ i₂ ∈ B ∧ i₁ ≠ i₂ ∧ i₁ ≤ i₂ ∧ i₁ < i₂ ∧ ({i₁, i₂} : Finset (Fin n)) ⊆ B ∧
                (∀ k ∈ B, k = i₁ ∨ i₂ ≤ k) := min_first_two_props hB2
          have hSeq : S = {i₁, i₂} := eq_pair_min_of_isLeftmostPrefix hB2 hS2 hprefS
          simp only [hS2, Nat.reduceEqDiff, ↓reduceIte] at hpos_o
          obtain ⟨_, _, hpref1, hpos₁_o, hpos₀_o⟩ :=
            (NestedTree.isOrderedContaminatedAux_test B S {u₀} pos₁ pos₀).mp hpos_o
          have hrem1 : (S \ {u₀}).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hu₀),
              Finset.card_singleton, hS2]
          simp only [Finset.card_singleton, ↓reduceIte, hrem1] at hpos₁_o hpos₀_o
          have hu₀_eq : u₀ = i₁ := by
            have hle_u : i₁ ≤ u₀ := by
              rw [hSeq] at hu₀; rcases Finset.mem_insert.mp hu₀ with rfl | hu2; · exact le_rfl
              · exact (Finset.mem_singleton.mp hu2) ▸ hle12
            exact (Finset.mem_singleton.mp
              ((isLeftmostPrefix_iff.mp hpref1).2 i₁ (by rw [hSeq]; simp) u₀
                (by simp) hle_u)).symm
          subst hu₀_eq
          have hstep := gptaFinOn_eq_of_first_two (fun i : Fin n ↦ (i.1 : ℝ)) hi₁B hi₂B hlt12 hfirst
          dsimp only at hstep; rw [ite_eq_left (Nat.cast_le.mpr hle12)] at hstep; rw [hstep]
          rw [hSeq] at hneg_p hneg_o hpos₀_p hpos₀_o ⊢
          rw [ih _ (hcard ▸ card_sdiff_singleton_lt hi₁B) _ rfl pos₁ hpos₁_p hpos₁_o,
            ih _ (hcard ▸ card_sdiff_pair_lt hi₁B) _ rfl pos₀ hpos₀_p hpos₀_o,
            ih _ (hcard ▸ card_sdiff_pair_lt hi₁B) _ rfl neg hneg_p hneg_o]
  exact fun ⟨hp, ho⟩ ↦ hrec B.card B rfl t hp ho

/-- On `Fin n`, `gptaFin (fun i ↦ (i.1 : ℝ))` is the unique nested procedure that is both stagewise
pairwise nested and ordered. -/
theorem isPairwiseNested_and_isOrderedNestedFin_iff {n : ℕ} {t : NestedTree (Fin n)} :
    t.IsPairwiseNested ∧ t.IsOrderedNestedFin ↔ t = gptaFin (fun i : Fin n ↦ (i.1 : ℝ)) := by
  rw [NestedTree.isPairwiseNested_iff, NestedTree.isOrderedNestedFin_iff]
  exact isPairwiseNestedOn_and_isOrderedBinomialOn_iff

/-- When `p : Fin n → ℝ` is monotone, `gptaFinOn p B` coincides with
`gptaFinOn (fun i ↦ (i.1 : ℝ)) B`. -/
theorem gptaFinOn_eq_of_monotone {n : ℕ} {p : Fin n → ℝ} (hp : Monotone p) (B : Finset (Fin n)) :
    gptaFinOn p B = gptaFinOn (fun i : Fin n ↦ (i.1 : ℝ)) B :=
  isPairwiseNestedOn_and_isOrderedBinomialOn_iff.mp
    ⟨isPairwiseNestedOn_gptaFinOn p B, isOrderedBinomialOn_gptaFinOn hp B⟩

/-- When `p : Fin n → ℝ` is monotone, `gptaFin p` coincides with `gptaFin (fun i ↦ (i.1 : ℝ))`. -/
theorem gptaFin_eq_of_monotone {n : ℕ} {p : Fin n → ℝ} (hp : Monotone p) :
    gptaFin p = gptaFin (fun i : Fin n ↦ (i.1 : ℝ)) := gptaFinOn_eq_of_monotone hp Finset.univ

/-- Expected test count of `gptaFinOn p {i}` on a singleton unclassified set equals `1`. -/
theorem expectedTests_gptaFinOn_singleton {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    (gptaFinOn p {i}).expectedTests p = 1 := by
  rw [gptaFinOn_singleton, NestedTree.expectedTests_test_singleton p
    (Finset.mem_singleton_self i) (by simp) (by simp)]; simp

/-- One-step expected-test recurrence for `gptaFinOn p B` branching on the two smallest elements
`i₁ < i₂` of `B`. -/
theorem expectedTests_gptaFinOn_first_two {n : ℕ} (p : Fin n → ℝ)
    {B : Finset (Fin n)} {i₁ i₂ : Fin n} (hi₁ : i₁ ∈ B) (hi₂ : i₂ ∈ B) (hlt : i₁ < i₂)
    (hfirst : ∀ k ∈ B, k = i₁ ∨ i₂ ≤ k) :
    let j : Fin n := if p i₁ ≤ p i₂ then i₁ else i₂
    (gptaFinOn p B).expectedTests p =
      2 - (1 - p i₁) * (1 - p i₂) + p j * (gptaFinOn p (B \ {j})).expectedTests p +
        (1 - p j) * (gptaFinOn p (B \ {i₁, i₂})).expectedTests p := by
  have hSB : ({i₁, i₂} : Finset (Fin n)) ⊆ B := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'; · exact hi₁
    · exact (Finset.mem_singleton.mp hx') ▸ hi₂
  have hstep := gptaFinOn_eq_of_first_two p hi₁ hi₂ hlt hfirst; dsimp only at hstep ⊢
  have hbin := isBinomialNestedOn_gptaFinOn p B; rw [hstep] at hbin ⊢
  have hpos_cont := ((NestedTree.isBinomialNestedOn_test_of_two_le_card
    (by rw [Finset.card_pair hlt.ne])).mp hbin).2.1
  rw [NestedTree.expectedTests_test_group p hSB (by rw [Finset.card_pair hlt.ne]) hpos_cont
    (isBinomialNestedOn_gptaFinOn p _)]
  by_cases hp : p i₁ ≤ p i₂
  · simp only [ite_eq_left hp] at hpos_cont ⊢
    rw [NestedTree.contaminatedMassTests_test_single_single p hlt.ne rfl hSB
      (isBinomialNestedOn_gptaFinOn p _) (isBinomialNestedOn_gptaFinOn p _),
      pureProb_def, Finset.prod_pair hlt.ne]; ring
  · simp only [ite_eq_right hp] at hpos_cont ⊢
    rw [NestedTree.contaminatedMassTests_test_single_single p hlt.ne' (Finset.pair_comm i₁ i₂) hSB
      (isBinomialNestedOn_gptaFinOn p _) (isBinomialNestedOn_gptaFinOn p _),
      pureProb_def, Finset.prod_pair hlt.ne]; ring

/-- One-step expected-test recurrence for `gptaFinOn p B` on its two smallest elements `i₁ < i₂`
when `p i₁ ≤ p i₂`. -/
theorem expectedTests_gptaFinOn_first_two_of_le {n : ℕ} (p : Fin n → ℝ)
    {B : Finset (Fin n)} {i₁ i₂ : Fin n} (hi₁ : i₁ ∈ B) (hi₂ : i₂ ∈ B) (hlt : i₁ < i₂)
    (hfirst : ∀ k ∈ B, k = i₁ ∨ i₂ ≤ k) (hp : p i₁ ≤ p i₂) :
    (gptaFinOn p B).expectedTests p = 2 - (1 - p i₁) * (1 - p i₂) +
      p i₁ * (gptaFinOn p (B \ {i₁})).expectedTests p +
      (1 - p i₁) * (gptaFinOn p (B \ {i₁, i₂})).expectedTests p := by
  have h := expectedTests_gptaFinOn_first_two p hi₁ hi₂ hlt hfirst; dsimp only at h
  simpa only [ite_eq_left hp] using h

/-- One-step expected-test recurrence for `gptaFinOn p B` on its two smallest elements `i₁ < i₂`
when `p i₂ < p i₁`. -/
theorem expectedTests_gptaFinOn_first_two_of_gt {n : ℕ} (p : Fin n → ℝ)
    {B : Finset (Fin n)} {i₁ i₂ : Fin n} (hi₁ : i₁ ∈ B) (hi₂ : i₂ ∈ B) (hlt : i₁ < i₂)
    (hfirst : ∀ k ∈ B, k = i₁ ∨ i₂ ≤ k) (hp : p i₂ < p i₁) :
    (gptaFinOn p B).expectedTests p = 2 - (1 - p i₁) * (1 - p i₂) +
      p i₂ * (gptaFinOn p (B \ {i₂})).expectedTests p +
      (1 - p i₂) * (gptaFinOn p (B \ {i₁, i₂})).expectedTests p := by
  have h := expectedTests_gptaFinOn_first_two p hi₁ hi₂ hlt hfirst; dsimp only at h
  simpa only [ite_eq_right (not_le.mpr hp)] using h

/-- **Order breaking at `n = 2`**: when `p (u 1) < p (u 0)`, `gpta u p` tests `{u 1}` in its
contaminated step and therefore fails to preserve the unit ordering `u`. -/
theorem not_isOrderedNested_gpta_of_gt {U : Type*} [Fintype U] {u : Fin 2 ≃ U} {p : U → ℝ}
    (hp : p (u 1) < p (u 0)) : ¬ (gpta u p).IsOrderedNested u := by
  rw [gpta_def, NestedTree.isOrderedNested_map_iff, NestedTree.isOrderedNestedFin_iff, gptaFin_def]
  have hstep := gptaFinOn_eq_of_first_two (p ∘ u) (B := Finset.univ) (i₁ := 0) (i₂ := 1)
    (Finset.mem_univ _) (Finset.mem_univ _) (by decide) (by decide)
  dsimp only at hstep; rw [ite_eq_right (show ¬ (p ∘ u) 0 ≤ (p ∘ u) 1 from not_le.mpr hp)] at hstep
  rw [hstep, NestedTree.isOrderedBinomialOn_test]; rintro ⟨_, _, _, hcont, _⟩
  simp only [show ({0, 1} : Finset (Fin 2)).card = 2 by decide, Nat.reduceEqDiff, ↓reduceIte,
    NestedTree.isOrderedContaminatedAux_test] at hcont
  have h01 := (isLeftmostPrefix_iff.mp hcont.2.2.1).2 0 (by decide) 1 (by decide) (by decide)
  simp at h01

/-- Expected test count of `gpta u p` for `n = 2` when `p (u 0) ≤ p (u 1)`. -/
theorem expectedTests_gpta_two_of_le {U : Type*} [Fintype U] {u : Fin 2 ≃ U} {p : U → ℝ}
    (hp : p (u 0) ≤ p (u 1)) :
    (gpta u p).expectedTests p = 3 - (1 - p (u 0)) - (1 - p (u 0)) * (1 - p (u 1)) := by
  rw [expectedTests_gpta, gptaFin_def,
    expectedTests_gptaFinOn_first_two_of_le (p ∘ u) (Finset.mem_univ 0) (Finset.mem_univ 1)
      (by decide) (by decide) hp,
    show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide,
    show (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ by decide,
    expectedTests_gptaFinOn_singleton, gptaFinOn_empty, NestedTree.expectedTests_stop]
  simp only [Function.comp_apply]; ring

/-- Expected test count of `gpta u p` for `n = 2` when `p (u 1) < p (u 0)`. -/
theorem expectedTests_gpta_two_of_gt {U : Type*} [Fintype U] {u : Fin 2 ≃ U} {p : U → ℝ}
    (hp : p (u 1) < p (u 0)) :
    (gpta u p).expectedTests p = 3 - (1 - p (u 1)) - (1 - p (u 0)) * (1 - p (u 1)) := by
  rw [expectedTests_gpta, gptaFin_def,
    expectedTests_gptaFinOn_first_two_of_gt (p ∘ u) (Finset.mem_univ 0) (Finset.mem_univ 1)
      (by decide) (by decide) hp,
    show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide,
    show (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ by decide,
    expectedTests_gptaFinOn_singleton, gptaFinOn_empty, NestedTree.expectedTests_stop]
  simp only [Function.comp_apply]; ring

private lemma pair_first_eq_map_gptaFin {U : Type*} [DecidableEq U] (u : Fin 2 ≃ U) :
    NestedTree.test {u 0, u 1} (.test {u 0} (.test {u 1} .stop .stop) .stop) .stop =
      (gptaFin (fun i : Fin 2 ↦ (i.1 : ℝ))).map u.toEmbedding := by
  have hstep := gptaFinOn_eq_of_first_two (fun i : Fin 2 ↦ (i.1 : ℝ)) (B := Finset.univ)
    (i₁ := 0) (i₂ := 1) (Finset.mem_univ _) (Finset.mem_univ _) (by decide) (by decide)
  dsimp only at hstep
  rw [ite_eq_left (by norm_num : ((0 : Fin 2).1 : ℝ) ≤ (1 : Fin 2).1),
    show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide,
    show (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ by decide,
    gptaFinOn_singleton, gptaFinOn_empty] at hstep
  rw [gptaFin_def, hstep]; simp

/-- The order-preserving two-unit pair procedure testing `{u 0, u 1}` first and `{u 0}` on a
positive outcome satisfies `IsOrderedNested u`. -/
theorem isOrderedNested_pair_first {U : Type*} [Fintype U] [DecidableEq U] (u : Fin 2 ≃ U) :
    (NestedTree.test {u 0, u 1}
      (.test {u 0} (.test {u 1} .stop .stop) .stop) .stop).IsOrderedNested u := by
  rw [pair_first_eq_map_gptaFin, NestedTree.isOrderedNested_map_iff]
  exact isOrderedNestedFin_gptaFin fun _ _ h ↦ Nat.cast_le.mpr h

/-- Expected test count of the order-preserving two-unit pair procedure testing `{u 0}` in its
contaminated step equals `3 - (1 - p (u 0)) - (1 - p (u 0)) * (1 - p (u 1))`. -/
theorem expectedTests_pair_first {U : Type*} [Fintype U] [DecidableEq U] (u : Fin 2 ≃ U)
    (p : U → ℝ) :
    (NestedTree.test {u 0, u 1}
      (.test {u 0} (.test {u 1} .stop .stop) .stop) .stop).expectedTests p =
      3 - (1 - p (u 0)) - (1 - p (u 0)) * (1 - p (u 1)) := by
  have hs1 : ({0, 1} : Finset (Fin 2)) \ {0} = {1} := by decide
  have hbin := isBinomialNested_gptaFin (fun i : Fin 2 ↦ (i.1 : ℝ))
  have hstep := pair_first_eq_map_gptaFin (Equiv.refl (Fin 2))
  simp only [Equiv.refl_toEmbedding, Equiv.refl_apply, NestedTree.map_refl] at hstep
  rw [← hstep, NestedTree.isBinomialNested_iff,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide] at hbin
  have hcont := ((NestedTree.isBinomialNestedOn_test_of_two_le_card
    (by decide : 2 ≤ ({0, 1} : Finset (Fin 2)).card)).mp hbin).2.1
  rw [pair_first_eq_map_gptaFin, NestedTree.expectedTests_map, ← hstep,
    NestedTree.expectedTests_test_group (p ∘ u) Finset.Subset.rfl (by decide) hcont (by simp),
    NestedTree.contaminatedMassTests_test_single_single (p ∘ u) (by decide : (0 : Fin 2) ≠ 1) rfl
      Finset.Subset.rfl (by simp [hs1]) (by simp),
    NestedTree.expectedTests_test_singleton (p ∘ u) (B := {1}) (Finset.mem_singleton_self _)
      (by simp) (by simp), pureProb_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  simp only [NestedTree.expectedTests_stop, Function.comp_apply]; ring

/-- When `p (u 1) < p (u 0)`, the order-preserving pair procedure incurs `p (u 0) - p (u 1)` more
expected tests than `gpta u p`. -/
theorem expectedTests_pair_first_sub_gpta {U : Type*} [Fintype U] [DecidableEq U] {u : Fin 2 ≃ U}
    {p : U → ℝ} (hp : p (u 1) < p (u 0)) :
    (NestedTree.test {u 0, u 1}
      (.test {u 0} (.test {u 1} .stop .stop) .stop) .stop).expectedTests p -
        (gpta u p).expectedTests p = p (u 0) - p (u 1) := by
  rw [expectedTests_pair_first, expectedTests_gpta_two_of_gt hp]; ring

/-- When `p (u 1) < p (u 0)`, `gpta u p` has strictly smaller expected test count than the
order-preserving pair procedure. -/
theorem expectedTests_gpta_lt_pair_first {U : Type*} [Fintype U] [DecidableEq U] {u : Fin 2 ≃ U}
    {p : U → ℝ} (hp : p (u 1) < p (u 0)) :
    (gpta u p).expectedTests p <
      (NestedTree.test {u 0, u 1}
        (.test {u 0} (.test {u 1} .stop .stop) .stop) .stop).expectedTests p := by
  linarith [expectedTests_pair_first_sub_gpta hp]

/-! ### 3. Yao–Hwang Thresholds and Strict Antitonicity of Isolation Weights -/

/-- Lower endpoint `1 - 1 / √2` of the Yao–Hwang pairwise optimality interval. -/
noncomputable def yaoHwangLower : ℝ := 1 - 1 / Real.sqrt 2

/-- Definitional unfolding of `PaperLib.InformationTheory.yaoHwangLower`. -/
theorem yaoHwangLower_def : yaoHwangLower = 1 - 1 / Real.sqrt 2 := by rfl

/-- Upper endpoint `(3 - √5) / 2` of the Yao–Hwang pairwise optimality interval. -/
noncomputable def yaoHwangUpper : ℝ := (3 - Real.sqrt 5) / 2

/-- Definitional unfolding of `PaperLib.InformationTheory.yaoHwangUpper`. -/
theorem yaoHwangUpper_def : yaoHwangUpper = (3 - Real.sqrt 5) / 2 := by rfl

private lemma sqrt_bounds : (7 / 5 : ℝ) < Real.sqrt 2 ∧ (11 / 5 : ℝ) < Real.sqrt 5 ∧
    Real.sqrt 5 < 9 / 4 :=
  ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

/-- Strict positivity `0 < yaoHwangLower`. -/
theorem yaoHwangLower_pos : 0 < yaoHwangLower := by
  rw [yaoHwangLower_def]
  linarith [(div_lt_one (by positivity)).mpr (by linarith [sqrt_bounds.1] : 1 < √2)]

/-- Strict ordering `yaoHwangLower < yaoHwangUpper` of the Yao–Hwang interval endpoints. -/
theorem yaoHwangLower_lt_yaoHwangUpper : yaoHwangLower < yaoHwangUpper := by
  rw [yaoHwangLower_def, yaoHwangUpper_def]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [show 1 / Real.sqrt 2 = Real.sqrt 2 / 2 by
    rw [div_eq_div_iff hsqrt2_pos.ne' (by norm_num), one_mul, Real.mul_self_sqrt (by norm_num)]]
  linarith [sqrt_bounds.1, sqrt_bounds.2.2]

/-- Upper bound `yaoHwangUpper < 1 / 2`. -/
theorem yaoHwangUpper_lt_half : yaoHwangUpper < 1 / 2 := by
  rw [yaoHwangUpper_def]; linarith [sqrt_bounds.2.1]

/-- Strict upper bound `yaoHwangUpper < 1`. -/
theorem yaoHwangUpper_lt_one : yaoHwangUpper < 1 := yaoHwangUpper_lt_half.trans (by norm_num)

/-- Ordered contaminated-pool isolation weight
`w_j = (p_j * ∏_{r < j} (1 - p_r)) / (1 - ∏_r (1 - p_r))` of unit `j : Fin k`. -/
noncomputable def isolationWeight {k : ℕ} (p : Fin k → ℝ) (j : Fin k) : ℝ :=
  (p j * ∏ r ∈ Finset.univ.filter (· < j), (1 - p r)) / (1 - ∏ r : Fin k, (1 - p r))

/-- Definitional unfolding of `PaperLib.InformationTheory.isolationWeight`. -/
theorem isolationWeight_def {k : ℕ} (p : Fin k → ℝ) (j : Fin k) :
    isolationWeight p j =
      (p j * ∏ r ∈ Finset.univ.filter (· < j), (1 - p r)) / (1 - ∏ r : Fin k, (1 - p r)) := by
  rfl

/-- Telescoping identity `∑ j : Fin k, p_j * ∏_{r < j} (1 - p_r) = 1 - ∏_r (1 - p_r)`. -/
theorem sum_mul_prod_one_sub_lt {k : ℕ} (p : Fin k → ℝ) :
    (∑ j : Fin k, p j * ∏ r ∈ Finset.univ.filter (· < j), (1 - p r)) =
      1 - ∏ r : Fin k, (1 - p r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hcast : ∀ i : Fin k, (∏ r ∈ Finset.univ.filter (· < i.castSucc), (1 - p r)) =
        ∏ r ∈ Finset.univ.filter (· < i), (1 - p r.castSucc) := fun i ↦ by
      rw [show Finset.univ.filter (· < i.castSucc) =
          (Finset.univ.filter (· < i)).map Fin.castSuccEmb by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_castSuccEmb]; exact ⟨fun hr ↦ ⟨⟨r.1, lt_trans hr i.2⟩, hr, rfl⟩,
          fun ⟨_, hs, h⟩ ↦ h ▸ hs⟩, Finset.prod_map]; rfl
    have hlast : (∏ r ∈ Finset.univ.filter (· < Fin.last k), (1 - p r)) =
        ∏ r : Fin k, (1 - p r.castSucc) := by
      rw [show Finset.univ.filter (· < Fin.last k) =
          (Finset.univ : Finset (Fin k)).map Fin.castSuccEmb by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_castSuccEmb]; exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨s, h⟩ ↦ h ▸ s.2⟩,
        Finset.prod_map]; rfl
    simp_rw [hcast]; rw [ih (fun r ↦ p r.castSucc), hlast]; ring

/-- Whenever `1 - ∏ r, (1 - p r) ≠ 0`, the isolation weights `isolationWeight p` sum to `1`. -/
theorem sum_isolationWeight {k : ℕ} {p : Fin k → ℝ} (h : 1 - (∏ r : Fin k, (1 - p r)) ≠ 0) :
    ∑ j : Fin k, isolationWeight p j = 1 := by
  simp_rw [isolationWeight_def, div_eq_mul_inv, ← Finset.sum_mul, sum_mul_prod_one_sub_lt,
    mul_inv_cancel₀ h]

/-- For `1 ≤ k` and `p r ∈ [yaoHwangLower, yaoHwangUpper]`, `0 < 1 - ∏ r : Fin k, (1 - p r)`. -/
theorem one_sub_prod_one_sub_pos {k : ℕ} (hk : 1 ≤ k) {p : Fin k → ℝ}
    (hp : ∀ r : Fin k, p r ∈ Set.Icc yaoHwangLower yaoHwangUpper) :
    0 < 1 - ∏ r : Fin k, (1 - p r) := by
  have hprod : ∀ m : ℕ, 1 ≤ m → ∀ q : Fin m → ℝ,
      (∀ r, 0 < q r ∧ q r < 1) → (∏ r : Fin m, q r) < 1 := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      intro q hq; rcases m with _ | m; · simp [(hq 0).2]
      · rw [Fin.prod_univ_castSucc]
        have h1 := ih (by omega) (fun r ↦ q r.castSucc) (fun r ↦ hq r.castSucc)
        have _h1_pos : 0 < ∏ r : Fin (m + 1), q r.castSucc :=
          Finset.prod_pos fun r _ ↦ (hq r.castSucc).1
        nlinarith [(hq (Fin.last (m + 1))).1, (hq (Fin.last (m + 1))).2]
  linarith [hprod k hk (fun r ↦ 1 - p r) fun r ↦
    ⟨by linarith [(hp r).2, yaoHwangUpper_lt_one], by linarith [(hp r).1, yaoHwangLower_pos]⟩]

/-- Every isolation weight `isolationWeight p j` is strictly positive on the Yao–Hwang interval. -/
theorem isolationWeight_pos {k : ℕ} {p : Fin k → ℝ}
    (hp : ∀ r : Fin k, p r ∈ Set.Icc yaoHwangLower yaoHwangUpper) (j : Fin k) :
    0 < isolationWeight p j := by
  rw [isolationWeight_def]
  exact div_pos (mul_pos (lt_of_lt_of_le yaoHwangLower_pos (hp j).1)
    (Finset.prod_pos fun r _ ↦ by linarith [(hp r).2, yaoHwangUpper_lt_one]))
    (one_sub_prod_one_sub_pos (Nat.one_le_of_lt j.2) hp)

/-- **Strict antitonicity of isolation weights on the Yao–Hwang interval**: for every `k` and any
probability vector `p : Fin k → ℝ` with entries in `[yaoHwangLower, yaoHwangUpper]` (with no
monotonicity assumption on `p`), `isolationWeight p` is strictly decreasing (`StrictAnti`). -/
theorem strictAnti_isolationWeight {k : ℕ} {p : Fin k → ℝ}
    (hp : ∀ r : Fin k, p r ∈ Set.Icc yaoHwangLower yaoHwangUpper) :
    StrictAnti (isolationWeight p) := by
  have hstep : ∀ i : ℕ, (hi : i + 1 < k) →
      isolationWeight p ⟨i + 1, hi⟩ < isolationWeight p ⟨i, by omega⟩ := by
    intro i hi; let j₀ : Fin k := ⟨i, by omega⟩; let j₁ : Fin k := ⟨i + 1, hi⟩
    have hfilt : Finset.univ.filter (· < j₁) = insert j₀ (Finset.univ.filter (· < j₀)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff, j₀, j₁]; omega
    have hα : 0 < 1 - ∏ r : Fin k, (1 - p r) := one_sub_prod_one_sub_pos (by omega) hp
    have hP : 0 < ∏ r ∈ Finset.univ.filter (· < j₀), (1 - p r) :=
      Finset.prod_pos fun r _ ↦ by linarith [(hp r).2, yaoHwangUpper_lt_one]
    rw [isolationWeight_def, isolationWeight_def, hfilt,
      Finset.prod_insert (by simp : j₀ ∉ Finset.univ.filter (· < j₀)),
      div_lt_div_iff_of_pos_right hα, ← mul_assoc, mul_lt_mul_iff_left₀ hP]
    have hmul_le : p j₁ * (1 - p j₀) ≤ (3 - Real.sqrt 5) / 2 * (1 / Real.sqrt 2) :=
      mul_le_mul (yaoHwangUpper_def ▸ (hp j₁).2)
        (by have h0 := (hp j₀).1; rw [yaoHwangLower_def] at h0; linarith)
        (by linarith [(hp j₀).2, yaoHwangUpper_lt_one]) (by linarith [sqrt_bounds.2.2])
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hdiv : (3 - √5) / (2 * √2) < (2 * √2 - 2) / (2 * √2) := div_lt_div_of_pos_right
      (by linarith [sqrt_bounds.1, sqrt_bounds.2.1]) (by positivity)
    have hlhs : (3 - √5) / 2 * (1 / √2) = (3 - √5) / (2 * √2) := by ring
    have hrhs : (2 * √2 - 2) / (2 * √2) = 1 - 1 / √2 := by field_simp [hsqrt2_pos.ne']
    linarith [yaoHwangLower_def ▸ (hp j₀).1]
  intro a b hab
  have hnat : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d + 1 < k) →
      isolationWeight p ⟨i + d + 1, hi⟩ < isolationWeight p ⟨i, by omega⟩ := by
    intro d; induction d with
    | zero => intro i hi; exact hstep i hi
    | succ d ih => intro i hi; exact (hstep (i + d + 1) (by omega)).trans (ih i (by omega))
  have _hab_lt : a.1 < b.1 := hab
  simpa [show a.1 + (b.1 - a.1 - 1) + 1 = b.1 by omega] using
    hnat (b.1 - a.1 - 1) a.1 (by have _ := b.2; omega)

private lemma inv_golden_identities :
    1 - yaoHwangUpper = (√5 - 1) / 2 ∧ 0 < (√5 - 1) / 2 ∧
      (√5 - 1) / 2 + ((√5 - 1) / 2) ^ 2 = 1 ∧ (√5 - 1) / 2 < 1 / √2 := by
  refine ⟨by rw [yaoHwangUpper_def]; ring, by linarith [sqrt_bounds.2.1], ?_, ?_⟩
  · have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith
  · have hlt := yaoHwangLower_lt_yaoHwangUpper
    rw [yaoHwangLower_def, yaoHwangUpper_def] at hlt; linarith

/-! ### 4. Malinovsky's Optimal Ordering Conjecture -/

/-- **Malinovsky's Optimal Ordering Conjecture at population size `n`**: for every probability
vector `p : Fin n → ℝ` valued in `[yaoHwangLower, yaoHwangUpper]`, some permutation
`σ : Equiv.Perm (Fin n)` makes `gpta σ p` optimal among all Sobel–Groll nested procedures on
`Fin n`. -/
def MalinovskyOptimalOrderingConjectureAt (n : ℕ) : Prop :=
  ∀ p : Fin n → ℝ, (∀ i : Fin n, p i ∈ Set.Icc yaoHwangLower yaoHwangUpper) →
    ∃ σ : Equiv.Perm (Fin n), ∀ t : NestedTree (Fin n), t.IsBinomialNested →
      (gpta σ p).expectedTests p ≤ t.expectedTests p

/-- Definitional unfolding of
`PaperLib.InformationTheory.MalinovskyOptimalOrderingConjectureAt`. -/
theorem malinovskyOptimalOrderingConjectureAt_def (n : ℕ) :
    MalinovskyOptimalOrderingConjectureAt n =
      (∀ p : Fin n → ℝ, (∀ i : Fin n, p i ∈ Set.Icc yaoHwangLower yaoHwangUpper) →
        ∃ σ : Equiv.Perm (Fin n), ∀ t : NestedTree (Fin n), t.IsBinomialNested →
          (gpta σ p).expectedTests p ≤ t.expectedTests p) := by rfl

@[grind =] theorem malinovskyOptimalOrderingConjectureAt_iff {n : ℕ} :
    MalinovskyOptimalOrderingConjectureAt n ↔
      ∀ p : Fin n → ℝ, (∀ i : Fin n, p i ∈ Set.Icc yaoHwangLower yaoHwangUpper) →
        ∃ σ : Equiv.Perm (Fin n), ∀ t : NestedTree (Fin n), t.IsBinomialNested →
          (gpta σ p).expectedTests p ≤ t.expectedTests p := by exact Iff.rfl

/-- **Malinovsky's Optimal Ordering Conjecture**: `MalinovskyOptimalOrderingConjectureAt n` holds
for every `1 ≤ n`. -/
def MalinovskyOptimalOrderingConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → MalinovskyOptimalOrderingConjectureAt n

/-- Definitional unfolding of
`PaperLib.InformationTheory.MalinovskyOptimalOrderingConjecture`. -/
theorem malinovskyOptimalOrderingConjecture_def :
    MalinovskyOptimalOrderingConjecture =
      (∀ n : ℕ, 1 ≤ n → MalinovskyOptimalOrderingConjectureAt n) := by rfl

@[grind =] theorem malinovskyOptimalOrderingConjecture_iff :
    MalinovskyOptimalOrderingConjecture ↔
      ∀ n : ℕ, 1 ≤ n → MalinovskyOptimalOrderingConjectureAt n := by exact Iff.rfl

private lemma transfer_optimal_ordering_from_fin {n : ℕ}
    (hfin : MalinovskyOptimalOrderingConjectureAt n) {U : Type*} [Fintype U] [DecidableEq U]
    (hcard : Fintype.card U = n) (p : U → ℝ)
    (hp : ∀ x : U, p x ∈ Set.Icc yaoHwangLower yaoHwangUpper) :
    ∃ v : Fin n ≃ U, ∀ t : NestedTree U, t.IsBinomialNested →
      (gpta v p).expectedTests p ≤ t.expectedTests p := by
  let e : Fin n ≃ U := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨σ, hσ⟩ := (malinovskyOptimalOrderingConjectureAt_iff.mp hfin) (p ∘ e) (fun i ↦ hp (e i))
  refine ⟨σ.trans e, fun t ht ↦ ?_⟩
  have hcost_t : t.expectedTests p = (t.map e.symm.toEmbedding).expectedTests (p ∘ e) := by
    conv_lhs => rw [← NestedTree.map_symm_equiv e t]
    exact NestedTree.expectedTests_map e p (t.map e.symm.toEmbedding)
  rw [expectedTests_gpta, show p ∘ (σ.trans e) = (p ∘ e) ∘ σ from rfl,
    ← expectedTests_gpta, hcost_t]
  exact hσ _ ((NestedTree.isBinomialNested_map_equiv_iff e.symm).mpr ht)

/-- Universe-polymorphic equivalence between `MalinovskyOptimalOrderingConjectureAt n` and
optimality over all finite populations `U : Type u` of cardinality `n`. -/
theorem malinovskyOptimalOrderingConjectureAt_iff_forall.{u} (n : ℕ) :
    MalinovskyOptimalOrderingConjectureAt n ↔
      ∀ (U : Type u) [Fintype U] [DecidableEq U], Fintype.card U = n →
        ∀ p : U → ℝ, (∀ x : U, p x ∈ Set.Icc yaoHwangLower yaoHwangUpper) →
          ∃ v : Fin n ≃ U, ∀ t : NestedTree U, t.IsBinomialNested →
            (gpta v p).expectedTests p ≤ t.expectedTests p := by
  refine ⟨fun h _ _ _ hcard p hp ↦ transfer_optimal_ordering_from_fin h hcard p hp,
    fun h ↦ malinovskyOptimalOrderingConjectureAt_iff.mpr fun p hp ↦ ?_⟩
  obtain ⟨v, hv⟩ := h (ULift.{u} (Fin n)) (by simp) (p ∘ Equiv.ulift) fun x ↦ hp x.down
  refine ⟨v.trans Equiv.ulift, fun t ht ↦ ?_⟩
  have hcost_gpta : (gpta (v.trans Equiv.ulift) p).expectedTests p =
      (gpta v (p ∘ Equiv.ulift)).expectedTests (p ∘ Equiv.ulift) := by
    rw [expectedTests_gpta, expectedTests_gpta]; rfl
  have hcost_t : t.expectedTests p =
      (t.map Equiv.ulift.symm.toEmbedding).expectedTests (p ∘ Equiv.ulift) :=
    (NestedTree.expectedTests_map Equiv.ulift.symm (p ∘ Equiv.ulift) t).symm
  rw [hcost_gpta, hcost_t]
  exact hv _ ((NestedTree.isBinomialNested_map_equiv_iff Equiv.ulift.symm).mpr ht)

/-- Universe-polymorphic transfer of `MalinovskyOptimalOrderingConjectureAt n` to any finite type
`U : Type*` of cardinality `n`. -/
theorem MalinovskyOptimalOrderingConjectureAt.exists_optimal_ordering {n : ℕ}
    (h : MalinovskyOptimalOrderingConjectureAt n) {U : Type*} [Fintype U] [DecidableEq U]
    (hcard : Fintype.card U = n) (p : U → ℝ)
    (hp : ∀ x : U, p x ∈ Set.Icc yaoHwangLower yaoHwangUpper) :
    ∃ v : Fin n ≃ U, ∀ t : NestedTree U, t.IsBinomialNested →
      (gpta v p).expectedTests p ≤ t.expectedTests p :=
  transfer_optimal_ordering_from_fin h hcard p hp

/-! ### 5. Unconditional `n ≤ 2` Validity and Endpoint Sharpness -/

private lemma expectedTests_gptaFin_le_of_le_two {n : ℕ} (hn : n ≤ 2) {p : Fin n → ℝ}
    (hp : ∀ i : Fin n, p i ∈ Set.Icc 0 yaoHwangUpper) (hmono : Monotone p)
    {t : NestedTree (Fin n)} (ht : t.IsBinomialNested) :
    (gptaFin p).expectedTests p ≤ t.expectedTests p := by
  rw [NestedTree.isBinomialNested_iff] at ht; match n with
  | 0 =>
    have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := by decide
    rw [huniv, NestedTree.isBinomialNestedOn_empty_iff] at ht
    rw [ht, gptaFin_def, huniv, gptaFinOn_empty]
  | 1 =>
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [huniv, NestedTree.isBinomialNestedOn_singleton_iff] at ht
    rw [ht, gptaFin_def, huniv, gptaFinOn_singleton]
  | 2 =>
    have hgpta : (gptaFin p).expectedTests p = 3 - (1 - p 0) - (1 - p 0) * (1 - p 1) := by
      simpa [expectedTests_gpta] using expectedTests_gpta_two_of_le (u := Equiv.refl (Fin 2))
        (p := p) (hmono (by decide : (0 : Fin 2) ≤ 1))
    obtain ⟨hφ, hφ_pos, hφ_sq, _⟩ := inv_golden_identities
    have hmul : ((√5 - 1) / 2) ^ 2 ≤ (1 - p 0) * (1 - p 1) := by
      rw [sq]; exact mul_le_mul (by linarith [(hp 0).2, hφ]) (by linarith [(hp 1).2, hφ])
        hφ_pos.le (by linarith [(hp 0).2])
    have hle_two : 3 - (1 - p 0) - (1 - p 0) * (1 - p 1) ≤ 2 := by linarith [(hp 0).2, hφ]
    cases t with
    | stop => exfalso; exact absurd ((NestedTree.isBinomialNestedOn_stop _).mp ht) (by decide)
    | test S pos neg =>
      obtain ⟨hSne, hSsub, hpos, hneg⟩ := (NestedTree.isBinomialNestedOn_test _ _ _ _).mp ht
      have hScard_pos : 1 ≤ S.card := Finset.one_le_card.mpr hSne
      have hScard_le : S.card ≤ 2 := (Finset.card_le_card hSsub).trans (by decide)
      by_cases hS1 : S.card = 1
      · simp only [hS1, ↓reduceIte] at hpos; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
        obtain ⟨j, hsdiff⟩ : ∃ j : Fin 2, (Finset.univ : Finset (Fin 2)) \ {i} = {j} := by
          fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]
        rw [hsdiff, NestedTree.isBinomialNestedOn_singleton_iff] at hpos hneg
        rw [hpos, hneg, NestedTree.expectedTests_test_singleton p (Finset.mem_univ i)
          (by rw [hsdiff]; simp) (by rw [hsdiff]; simp), NestedTree.expectedTests_test_singleton p
            (Finset.mem_singleton_self j) (by simp) (by simp)]
        simp only [NestedTree.expectedTests_stop]; linarith
      · have hSu : S = Finset.univ :=
          Finset.eq_of_subset_of_card_le hSsub (by rw [show S.card = 2 by omega]; decide)
        subst hSu; simp only [Finset.sdiff_self, NestedTree.isBinomialNestedOn_empty_iff] at hneg
        subst hneg; simp only [hS1, ↓reduceIte] at hpos; cases pos with
        | stop => simp at hpos
        | test I₁ pos₁ pos₀ =>
          obtain ⟨hI₁ne, hI₁ssub, hp1, hp0⟩ :=
            (NestedTree.isContaminatedNestedAux_test _ _ _ _ _).mp hpos
          have hI₁1 : I₁.card = 1 := by
            have h1 := Finset.one_le_card.mpr hI₁ne
            have h2 : I₁.card < 2 := (Finset.card_lt_card hI₁ssub).trans_eq (by decide); omega
          obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hI₁1
          rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
          · simp only [Finset.card_singleton, ↓reduceIte, Finset.sdiff_self,
              show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide] at hp1 hp0
            rw [NestedTree.isBinomialNestedOn_singleton_iff.mp hp1,
              NestedTree.isBinomialNestedOn_empty_iff.mp hp0,
              show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
            have hcost := expectedTests_pair_first (Equiv.refl (Fin 2)) p
            simp only [Equiv.refl_apply] at hcost; linarith
          · simp only [Finset.card_singleton, ↓reduceIte, Finset.sdiff_self,
              show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide] at hp1 hp0
            rw [NestedTree.isBinomialNestedOn_singleton_iff.mp hp1,
              NestedTree.isBinomialNestedOn_empty_iff.mp hp0,
              show (Finset.univ : Finset (Fin 2)) = {1, 0} by decide]
            have hcost := expectedTests_pair_first (Equiv.swap (0 : Fin 2) 1) p
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hcost
            linarith [hmono (by decide : (0 : Fin 2) ≤ 1)]
  | _ + 3 => omega

/-- **Unconditional optimality of GPTA for `n ≤ 2`**: for any finite population `U` of size
`n ≤ 2`, any `p x ∈ [0, yaoHwangUpper]`, and any non-decreasing ordering `u : Fin n ≃ U`,
`gpta u p` minimizes expected tests across all Sobel–Groll nested procedures on `U`. -/
theorem expectedTests_gpta_le_of_card_le_two {U : Type*} [Fintype U] [DecidableEq U]
    {n : ℕ} (hn : n ≤ 2) {u : Fin n ≃ U} {p : U → ℝ} (hp : ∀ x : U, p x ∈ Set.Icc 0 yaoHwangUpper)
    (hmono : Monotone (p ∘ u)) {t : NestedTree U} (ht : t.IsBinomialNested) :
    (gpta u p).expectedTests p ≤ t.expectedTests p := by
  have hcost_t : t.expectedTests p = (t.map u.symm.toEmbedding).expectedTests (p ∘ u) := by
    conv_lhs => rw [← NestedTree.map_symm_equiv u t]
    exact NestedTree.expectedTests_map u p (t.map u.symm.toEmbedding)
  rw [expectedTests_gpta, hcost_t]; exact expectedTests_gptaFin_le_of_le_two hn (fun i ↦ hp (u i))
    hmono ((NestedTree.isBinomialNested_map_equiv_iff u.symm).mpr ht)

/-- Unconditional validity of `MalinovskyOptimalOrderingConjectureAt n` for all `n ≤ 2`. -/
theorem malinovskyOptimalOrderingConjectureAt_of_le_two {n : ℕ} (hn : n ≤ 2) :
    MalinovskyOptimalOrderingConjectureAt n := by
  rw [malinovskyOptimalOrderingConjectureAt_iff]
  exact fun p hp ↦ ⟨Tuple.sort p, fun _ ht ↦ expectedTests_gpta_le_of_card_le_two hn
    (fun i ↦ ⟨le_trans yaoHwangLower_pos.le (hp i).1, (hp i).2⟩) (Tuple.monotone_sort p) ht⟩

/-- Unconditional validity of `MalinovskyOptimalOrderingConjectureAt 0`. -/
theorem malinovskyOptimalOrderingConjectureAt_zero : MalinovskyOptimalOrderingConjectureAt 0 :=
  malinovskyOptimalOrderingConjectureAt_of_le_two (by omega)

/-- Unconditional validity of `MalinovskyOptimalOrderingConjectureAt 1`. -/
theorem malinovskyOptimalOrderingConjectureAt_one : MalinovskyOptimalOrderingConjectureAt 1 :=
  malinovskyOptimalOrderingConjectureAt_of_le_two (by omega)

/-- Unconditional validity of `MalinovskyOptimalOrderingConjectureAt 2`. -/
theorem malinovskyOptimalOrderingConjectureAt_two : MalinovskyOptimalOrderingConjectureAt 2 :=
  malinovskyOptimalOrderingConjectureAt_of_le_two (by omega)

/-- Two-unit individual-testing nested procedure testing `{0}` first and `{1}` on both outcomes. -/
def individualTestingTwo : NestedTree (Fin 2) :=
  .test {0} (.test {1} .stop .stop) (.test {1} .stop .stop)

/-- Definitional unfolding of `PaperLib.InformationTheory.individualTestingTwo`. -/
theorem individualTestingTwo_def :
    individualTestingTwo = .test {0} (.test {1} .stop .stop) (.test {1} .stop .stop) := by rfl

/-- `individualTestingTwo` is an ordered nested procedure on `Fin 2`. -/
theorem isOrderedNestedFin_individualTestingTwo : individualTestingTwo.IsOrderedNestedFin := by
  rw [NestedTree.isOrderedNestedFin_iff, individualTestingTwo_def,
    NestedTree.isOrderedBinomialOn_test]
  have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
    · simp only [Finset.card_singleton, ↓reduceIte, hsdiff, NestedTree.isOrderedBinomialOn_test,
        Finset.sdiff_self, NestedTree.isOrderedBinomialOn_stop]
      exact ⟨by decide, by decide, by decide, trivial, trivial⟩

/-- `individualTestingTwo` is a valid Sobel–Groll nested procedure on `Fin 2`. -/
theorem isBinomialNested_individualTestingTwo : individualTestingTwo.IsBinomialNested := by
  rw [NestedTree.isBinomialNested_iff]
  exact (NestedTree.isOrderedNestedFin_iff.mp
    isOrderedNestedFin_individualTestingTwo).isBinomialNestedOn

/-- `individualTestingTwo` is not a stagewise pairwise nested procedure. -/
theorem not_isPairwiseNested_individualTestingTwo : ¬ individualTestingTwo.IsPairwiseNested := by
  rw [NestedTree.isPairwiseNested_iff, individualTestingTwo_def, NestedTree.isPairwiseNestedOn_test]
  rintro (⟨h1, _⟩ | ⟨_, _, h2, _⟩); · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)

/-- `individualTestingTwo` always performs `2` tests in expectation for every `p : Fin 2 → ℝ`. -/
theorem expectedTests_individualTestingTwo (p : Fin 2 → ℝ) :
    individualTestingTwo.expectedTests p = 2 := by
  have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  rw [individualTestingTwo_def, NestedTree.expectedTests_test_singleton p (Finset.mem_univ 0)
    (by rw [hsdiff]; simp) (by rw [hsdiff]; simp),
    NestedTree.expectedTests_test_singleton p (Finset.mem_singleton_self (1 : Fin 2))
      (by simp) (by simp)]; simp; ring

/-- **Upper-endpoint sharpness on `Fin 2`**: for every `p₀ ∈ (yaoHwangUpper, 1]` and every ordering
`u : Fin 2 ≃ Fin 2`, `individualTestingTwo` strictly beats `gpta u (fun _ ↦ p₀)`. -/
theorem expectedTests_individualTestingTwo_lt_gpta {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioc yaoHwangUpper 1)
    (u : Fin 2 ≃ Fin 2) :
    individualTestingTwo.expectedTests (fun _ ↦ p₀) <
      (gpta u (fun _ ↦ p₀)).expectedTests (fun _ ↦ p₀) := by
  rw [expectedTests_individualTestingTwo,
    expectedTests_gpta_two_of_le (u := u) (p := fun _ ↦ p₀) le_rfl]
  obtain ⟨hφ, hφ_pos, hφ_sq, _⟩ := inv_golden_identities
  have hq_lt : 1 - p₀ < (√5 - 1) / 2 := by linarith [hp₀.1, hφ]
  have hsq : (1 - p₀) * (1 - p₀) < ((√5 - 1) / 2) ^ 2 := by
    rw [sq]; exact mul_lt_mul' hq_lt.le hq_lt (sub_nonneg.mpr hp₀.2) hφ_pos
  linarith

/-- Concrete witness `1 / 2 ∈ (yaoHwangUpper, 1]`. -/
theorem half_mem_Ioc_yaoHwangUpper_one : (1 / 2 : ℝ) ∈ Set.Ioc yaoHwangUpper 1 :=
  ⟨yaoHwangUpper_lt_half, by norm_num⟩

/-- At `p₀ = 1 / 2`, `gpta u (fun _ ↦ 1 / 2)` requires `9 / 4` expected tests on `Fin 2`. -/
theorem expectedTests_gpta_two_half (u : Fin 2 ≃ Fin 2) :
    (gpta u (fun _ : Fin 2 ↦ (1 / 2 : ℝ))).expectedTests (fun _ ↦ (1 / 2 : ℝ)) = 9 / 4 := by
  rw [expectedTests_gpta_two_of_le (u := u) (p := fun _ ↦ (1 / 2 : ℝ)) le_rfl]; norm_num

/-- **Upper-boundary tie on `Fin 2`**: at `p₀ = yaoHwangUpper`, `individualTestingTwo` and
`gptaFin` achieve the exact same expected test count `2`. -/
theorem expectedTests_individualTestingTwo_eq_gptaFin_yaoHwangUpper :
    individualTestingTwo.expectedTests (fun _ ↦ yaoHwangUpper) =
      (gptaFin (fun _ : Fin 2 ↦ yaoHwangUpper)).expectedTests (fun _ ↦ yaoHwangUpper) := by
  have hgpta := expectedTests_gpta_two_of_le (u := Equiv.refl (Fin 2))
    (p := fun _ : Fin 2 ↦ yaoHwangUpper) le_rfl
  rw [expectedTests_gpta] at hgpta; obtain ⟨hφ, _, hφ_sq, _⟩ := inv_golden_identities
  have hgpta' :
      (gptaFin (fun _ : Fin 2 ↦ yaoHwangUpper)).expectedTests (fun _ ↦ yaoHwangUpper) = _ := hgpta
  rw [expectedTests_individualTestingTwo, hgpta', hφ]; linarith [hφ_sq]

/-- Ordered three-unit `3`-pool nested procedure testing `{0, 1, 2}` at the root, `{0}` on `true`,
pairwise testing on `{1, 2}` if `{0}` is positive, and `{1}` in `{1, 2}` if `{0}` is negative. -/
def threePoolNestedThree : NestedTree (Fin 3) :=
  .test {0, 1, 2} (.test {0} (.test {1, 2} (.test {1} (.test {2} .stop .stop) .stop) .stop)
    (.test {1} (.test {2} .stop .stop) .stop)) .stop

/-- Definitional unfolding of `PaperLib.InformationTheory.threePoolNestedThree`. -/
theorem threePoolNestedThree_def : threePoolNestedThree = .test {0, 1, 2} (.test {0}
    (.test {1, 2} (.test {1} (.test {2} .stop .stop) .stop) .stop)
    (.test {1} (.test {2} .stop .stop) .stop)) .stop := by rfl

private lemma threePool_subtrees_ordered :
    (NestedTree.test {1} (.test {2} .stop .stop) .stop :
      NestedTree (Fin 3)).IsOrderedContaminatedAux {1, 2} {1, 2} ∧
    (NestedTree.test {1, 2} (.test {1} (.test {2} .stop .stop) .stop) .stop :
      NestedTree (Fin 3)).IsOrderedBinomialOn {1, 2} := by
  have hs1 : ({1, 2} : Finset (Fin 3)) \ {1} = {2} := by decide
  have hsing2 : (NestedTree.test {2} .stop .stop : NestedTree (Fin 3)).IsOrderedBinomialOn {2} := by
    rw [NestedTree.isOrderedBinomialOn_test]
    exact ⟨by decide, by decide, by decide, by simp, by simp⟩
  have hcont12 : (NestedTree.test {1} (.test {2} .stop .stop) .stop :
      NestedTree (Fin 3)).IsOrderedContaminatedAux {1, 2} {1, 2} := by
    rw [NestedTree.isOrderedContaminatedAux_test]
    exact ⟨by decide, by decide, by decide, by simp [hs1, hsing2], by simp [hs1]⟩
  refine ⟨hcont12, ?_⟩; rw [NestedTree.isOrderedBinomialOn_test]
  refine ⟨by decide, by decide, by decide, ?_, by simp⟩
  simp only [show ({1, 2} : Finset (Fin 3)).card = 2 by decide, Nat.reduceEqDiff, ↓reduceIte]
  exact hcont12

/-- `threePoolNestedThree` is an ordered nested procedure on `Fin 3`. -/
theorem isOrderedNestedFin_threePoolNestedThree : threePoolNestedThree.IsOrderedNestedFin := by
  rw [NestedTree.isOrderedNestedFin_iff, threePoolNestedThree_def,
    show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide, NestedTree.isOrderedBinomialOn_test]
  have hs0 : ({0, 1, 2} : Finset (Fin 3)) \ {0} = {1, 2} := by decide
  obtain ⟨hcont12, hbin12⟩ := threePool_subtrees_ordered
  refine ⟨by decide, by decide, by decide, ?_, by simp⟩
  simp only [show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide, Nat.reduceEqDiff, ↓reduceIte]
  rw [NestedTree.isOrderedContaminatedAux_test]
  refine ⟨by decide, by decide, by decide, by simp [hs0, hbin12], ?_⟩; rw [hs0]
  simp only [show ({1, 2} : Finset (Fin 3)).card = 2 by decide, Nat.reduceEqDiff, ↓reduceIte]
  exact hcont12

/-- `threePoolNestedThree` is a valid Sobel–Groll nested procedure on `Fin 3`. -/
theorem isBinomialNested_threePoolNestedThree : threePoolNestedThree.IsBinomialNested := by
  rw [NestedTree.isBinomialNested_iff]
  exact (NestedTree.isOrderedNestedFin_iff.mp
    isOrderedNestedFin_threePoolNestedThree).isBinomialNestedOn

/-- `threePoolNestedThree` is not a stagewise pairwise nested procedure. -/
theorem not_isPairwiseNested_threePoolNestedThree : ¬ threePoolNestedThree.IsPairwiseNested := by
  rw [NestedTree.isPairwiseNested_iff, threePoolNestedThree_def, NestedTree.isPairwiseNestedOn_test]
  rintro (⟨h1, _⟩ | ⟨_, _, h2, _⟩); · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)

/-- Homogeneous expected test count `5 - 2 q - q ^ 2 - q ^ 3` (`q = 1 - p₀`) of
`threePoolNestedThree`. -/
theorem expectedTests_threePoolNestedThree_const (p₀ : ℝ) :
    threePoolNestedThree.expectedTests (fun _ ↦ p₀) =
      5 - 2 * (1 - p₀) - (1 - p₀) ^ 2 - (1 - p₀) ^ 3 := by
  set p : Fin 3 → ℝ := fun _ ↦ p₀
  have hs0 : ({0, 1, 2} : Finset (Fin 3)) \ {0} = {1, 2} := by decide
  have hs1 : ({1, 2} : Finset (Fin 3)) \ {1} = {2} := by decide
  have hbin := isBinomialNested_threePoolNestedThree
  rw [NestedTree.isBinomialNested_iff,
    show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide, threePoolNestedThree_def] at hbin
  have hcont012 := ((NestedTree.isBinomialNestedOn_test_of_two_le_card
    (by decide : 2 ≤ ({0, 1, 2} : Finset (Fin 3)).card)).mp hbin).2.1
  obtain ⟨hcont12_ord, hbin12_ord⟩ := threePool_subtrees_ordered
  have hcont12 : (NestedTree.test {1} (.test {2} .stop .stop) .stop :
      NestedTree (Fin 3)).IsContaminatedNestedOn {1, 2} {1, 2} :=
    NestedTree.IsOrderedContaminatedOn.isContaminatedNestedOn
      (NestedTree.isOrderedContaminatedOn_iff.mpr ⟨Finset.Subset.rfl, by decide, hcont12_ord⟩)
  have hpure3 : pureProb p {0, 1, 2} = (1 - p₀) ^ 3 := by
    rw [pureProb_def, Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]; dsimp [p]; ring
  have hpure2 : pureProb p {1, 2} = (1 - p₀) ^ 2 := by
    rw [pureProb_def, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]; dsimp [p]; ring
  rw [threePoolNestedThree_def,
    NestedTree.expectedTests_test_group p Finset.Subset.rfl (by decide) hcont012 (by simp),
    NestedTree.contaminatedMassTests_test_single_multi p (by decide) (by decide) Finset.Subset.rfl
      (by simpa [hs0] using hbin12_ord.isBinomialNestedOn) (by simpa [hs0] using hcont12), hs0,
    NestedTree.expectedTests_test_group p (B := {1, 2}) Finset.Subset.rfl (by decide)
      hcont12 (by simp),
    NestedTree.contaminatedMassTests_test_single_single p (B := {1, 2})
      (by decide : (1 : Fin 3) ≠ 2) rfl Finset.Subset.rfl (by simp [hs1]) (by simp),
    NestedTree.expectedTests_test_singleton p (B := {2}) (Finset.mem_singleton_self _)
      (by simp) (by simp), hpure3, hpure2]; simp [p]; ring

/-- Homogeneous expected test count `5 - 3 q - q ^ 2 + q ^ 3` (`q = 1 - p₀`) of `gptaFin` on
`Fin 3`. -/
theorem expectedTests_gptaFin_three_const (p₀ : ℝ) :
    (gptaFin (fun _ : Fin 3 ↦ p₀)).expectedTests (fun _ ↦ p₀) =
      5 - 3 * (1 - p₀) - (1 - p₀) ^ 2 + (1 - p₀) ^ 3 := by
  set p : Fin 3 → ℝ := fun _ ↦ p₀
  have h012 := expectedTests_gptaFinOn_first_two_of_le p (B := Finset.univ) (i₁ := 0) (i₂ := 1)
    (Finset.mem_univ _) (Finset.mem_univ _) (by decide) (by decide) le_rfl
  have h12 := expectedTests_gptaFinOn_first_two_of_le p (B := {1, 2}) (i₁ := 1) (i₂ := 2)
    (by decide) (by decide) (by decide) (by decide) le_rfl
  simp only [show (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)) \ {0, 1} = {2} by decide,
    show ({1, 2} : Finset (Fin 3)) \ {1} = {2} by decide,
    show ({1, 2} : Finset (Fin 3)) \ {1, 2} = ∅ by decide,
    expectedTests_gptaFinOn_singleton, gptaFinOn_empty, NestedTree.expectedTests_stop] at h012 h12
  rw [gptaFin_def, h012, h12]; dsimp [p]; ring

/-- Homogeneous cost difference `(1 - p₀) * (1 - 2 * (1 - p₀) ^ 2)` on `Fin 3`. -/
theorem expectedTests_threePoolNestedThree_sub_gptaFin (p₀ : ℝ) :
    threePoolNestedThree.expectedTests (fun _ ↦ p₀) -
        (gptaFin (fun _ : Fin 3 ↦ p₀)).expectedTests (fun _ ↦ p₀) =
      (1 - p₀) * (1 - 2 * (1 - p₀) ^ 2) := by
  rw [expectedTests_threePoolNestedThree_const, expectedTests_gptaFin_three_const]; ring

/-- **Lower-endpoint sharpness on `Fin 3`**: for every `p₀ ∈ [0, yaoHwangLower)` and every ordering
`u : Fin 3 ≃ Fin 3`, `threePoolNestedThree` strictly beats `gpta u (fun _ ↦ p₀)`. -/
theorem expectedTests_threePoolNestedThree_lt_gpta {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ico 0 yaoHwangLower)
    (u : Fin 3 ≃ Fin 3) :
    threePoolNestedThree.expectedTests (fun _ ↦ p₀) <
      (gpta u (fun _ ↦ p₀)).expectedTests (fun _ ↦ p₀) := by
  rw [show (gpta u (fun _ ↦ p₀)).expectedTests (fun _ ↦ p₀) =
    (gptaFin (fun _ : Fin 3 ↦ p₀)).expectedTests (fun _ ↦ p₀) from expectedTests_gpta u _]
  have hdiff := expectedTests_threePoolNestedThree_sub_gptaFin p₀
  have hq_gt : 1 / √2 < 1 - p₀ := by have hlt := hp₀.2; rw [yaoHwangLower_def] at hlt; linarith
  have hsq2 : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hq2_gt : 1 / 2 < (1 - p₀) ^ 2 := by
    have hm := mul_lt_mul'' hq_gt hq_gt (by positivity) (by positivity); nlinarith [hsq2]
  linarith [mul_neg_of_pos_of_neg (lt_trans (by positivity) hq_gt) (by linarith :
    1 - 2 * (1 - p₀) ^ 2 < 0)]

/-- Concrete witness `1 / 4 ∈ [0, yaoHwangLower)`. -/
theorem quarter_mem_Ico_zero_yaoHwangLower : (1 / 4 : ℝ) ∈ Set.Ico 0 yaoHwangLower := by
  refine ⟨by norm_num, ?_⟩; rw [yaoHwangLower_def]
  have h43 : (4 / 3 : ℝ) < √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [(div_lt_div_iff₀ (by positivity : (0 : ℝ) < √2) (by norm_num : (0 : ℝ) < 4)).mpr
    (by linarith : 1 * 4 < 3 * √2)]

/-- At `p₀ = 1 / 4`, `gpta u (fun _ ↦ 1 / 4)` requires `167 / 64` expected tests on `Fin 3`. -/
theorem expectedTests_gpta_three_quarter (u : Fin 3 ≃ Fin 3) :
    (gpta u (fun _ : Fin 3 ↦ (1 / 4 : ℝ))).expectedTests (fun _ ↦ (1 / 4 : ℝ)) = 167 / 64 := by
  rw [expectedTests_gpta, show (fun _ : Fin 3 ↦ (1 / 4 : ℝ)) ∘ u = (fun _ ↦ (1 / 4 : ℝ)) from rfl,
    expectedTests_gptaFin_three_const]; norm_num

/-- At `p₀ = 1 / 4`, `threePoolNestedThree` requires `161 / 64` expected tests. -/
theorem expectedTests_threePoolNestedThree_quarter :
    threePoolNestedThree.expectedTests (fun _ ↦ (1 / 4 : ℝ)) = 161 / 64 := by
  rw [expectedTests_threePoolNestedThree_const]; norm_num

/-- **Lower-boundary tie on `Fin 3`**: at `p₀ = yaoHwangLower`, `threePoolNestedThree` and
`gptaFin` achieve the exact same expected test count. -/
theorem expectedTests_threePoolNestedThree_eq_gptaFin_yaoHwangLower :
    threePoolNestedThree.expectedTests (fun _ ↦ yaoHwangLower) =
      (gptaFin (fun _ : Fin 3 ↦ yaoHwangLower)).expectedTests (fun _ ↦ yaoHwangLower) := by
  have hdiff := expectedTests_threePoolNestedThree_sub_gptaFin yaoHwangLower
  have hsq : (1 - yaoHwangLower) ^ 2 = 1 / 2 := by
    rw [show 1 - yaoHwangLower = 1 / √2 by rw [yaoHwangLower_def]; ring, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
  rw [hsq] at hdiff; norm_num at hdiff; linarith

/-! ### 6. Non-Optimality of Monotone Orderings at `n = 4` -/

/-- **Non-optimality of monotone unit orderings at `n = 4`**: for `p_a < p_b`, swapping units `1`
and `2` of `![p_a, p_a, p_b, p_b]` into `![p_a, p_b, p_a, p_b]` reduces the expected test count of
`gpta` by `(1 - p_a) * (1 - p_b) * ((1 - p_a) - (1 - p_b))`. -/
theorem expectedTests_gptaFin_four_sub_swap {p_a p_b : ℝ} (h : p_a < p_b) :
    (gptaFin ![p_a, p_a, p_b, p_b]).expectedTests ![p_a, p_a, p_b, p_b] -
      (gpta (Equiv.swap (1 : Fin 4) 2) ![p_a, p_a, p_b, p_b]).expectedTests ![p_a, p_a, p_b, p_b] =
      (1 - p_a) * (1 - p_b) * ((1 - p_a) - (1 - p_b)) := by
  set pm : Fin 4 → ℝ := ![p_a, p_a, p_b, p_b]; set pa : Fin 4 → ℝ := ![p_a, p_b, p_a, p_b]
  have hpm : pm 0 = p_a ∧ pm 1 = p_a ∧ pm 2 = p_b ∧ pm 3 = p_b := ⟨rfl, rfl, rfl, rfl⟩
  have hpa : pa 0 = p_a ∧ pa 1 = p_b ∧ pa 2 = p_a ∧ pa 3 = p_b := ⟨rfl, rfl, rfl, rfl⟩
  have hswap : pm ∘ Equiv.swap (1 : Fin 4) 2 = pa := by ext i; fin_cases i <;> rfl
  have hm_univ := expectedTests_gptaFinOn_first_two_of_le pm (B := Finset.univ) (i₁ := 0) (i₂ := 1)
    (Finset.mem_univ _) (Finset.mem_univ _) (by decide) (by decide) (by rw [hpm.1, hpm.2.1])
  have hm_123 := expectedTests_gptaFinOn_first_two_of_le pm (B := {1, 2, 3}) (i₁ := 1) (i₂ := 2)
    (by decide) (by decide) (by decide) (by decide) (by rw [hpm.2.1, hpm.2.2.1]; exact h.le)
  have hm_23 := expectedTests_gptaFinOn_first_two_of_le pm (B := {2, 3}) (i₁ := 2) (i₂ := 3)
    (by decide) (by decide) (by decide) (by decide) (by rw [hpm.2.2.1, hpm.2.2.2])
  have ha_univ := expectedTests_gptaFinOn_first_two_of_le pa (B := Finset.univ) (i₁ := 0) (i₂ := 1)
    (Finset.mem_univ _) (Finset.mem_univ _) (by decide) (by decide)
    (hpa.1.symm ▸ hpa.2.1.symm ▸ h.le)
  have ha_123 := expectedTests_gptaFinOn_first_two_of_gt pa (B := {1, 2, 3}) (i₁ := 1) (i₂ := 2)
    (by decide) (by decide) (by decide) (by decide) (by rw [hpa.2.1, hpa.2.2.1]; exact h)
  have ha_13 := expectedTests_gptaFinOn_first_two_of_le pa (B := {1, 3}) (i₁ := 1) (i₂ := 3)
    (by decide) (by decide) (by decide) (by decide) (by rw [hpa.2.1, hpa.2.2.2])
  have ha_23 := expectedTests_gptaFinOn_first_two_of_le pa (B := {2, 3}) (i₁ := 2) (i₂ := 3)
    (by decide) (by decide) (by decide) (by decide) (by rw [hpa.2.2.1, hpa.2.2.2]; exact h.le)
  simp only [show (Finset.univ : Finset (Fin 4)) \ {0} = {1, 2, 3} by decide,
    show (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} by decide] at hm_univ ha_univ
  simp only [show ({1, 2, 3} : Finset (Fin 4)) \ {1} = {2, 3} by decide,
    show ({1, 2, 3} : Finset (Fin 4)) \ {2} = {1, 3} by decide,
    show ({1, 2, 3} : Finset (Fin 4)) \ {1, 2} = {3} by decide,
    expectedTests_gptaFinOn_singleton] at hm_123 ha_123
  simp only [show ({1, 3} : Finset (Fin 4)) \ {1} = {3} by decide,
    show ({1, 3} : Finset (Fin 4)) \ {1, 3} = ∅ by decide,
    show ({2, 3} : Finset (Fin 4)) \ {2} = {3} by decide,
    show ({2, 3} : Finset (Fin 4)) \ {2, 3} = ∅ by decide,
    expectedTests_gptaFinOn_singleton, gptaFinOn_empty, NestedTree.expectedTests_stop]
    at ha_13 hm_23 ha_23
  rw [expectedTests_gpta, hswap, gptaFin_def, gptaFin_def, hm_univ, hm_123, hm_23,
    ha_univ, ha_123, ha_13, ha_23, hpm.1, hpm.2.1, hpm.2.2.1, hpm.2.2.2,
    hpa.1, hpa.2.1, hpa.2.2.1, hpa.2.2.2]; ring

/-- Strict improvement of the alternating ordering over the monotone ordering at `n = 4` whenever
`p_a < p_b < 1`. -/
theorem expectedTests_gpta_swap_lt_gptaFin_four {p_a p_b : ℝ} (h : p_a < p_b) (hb : p_b < 1) :
    (gpta (Equiv.swap (1 : Fin 4) 2) ![p_a, p_a, p_b, p_b]).expectedTests ![p_a, p_a, p_b, p_b] <
      (gptaFin ![p_a, p_a, p_b, p_b]).expectedTests ![p_a, p_a, p_b, p_b] := by
  linarith [expectedTests_gptaFin_four_sub_swap h,
    show 0 < (1 - p_a) * (1 - p_b) * ((1 - p_a) - (1 - p_b)) from
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)]

/-- Concrete witness `3 / 10 ∈ (yaoHwangLower, yaoHwangUpper)`. -/
theorem three_tenths_mem_Ioo_yaoHwang : (3 / 10 : ℝ) ∈ Set.Ioo yaoHwangLower yaoHwangUpper := by
  refine ⟨?_, by rw [yaoHwangUpper_def]; linarith [sqrt_bounds.2.2]⟩; rw [yaoHwangLower_def]
  have h107 : √2 < 10 / 7 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [(div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by positivity : (0 : ℝ) < √2)).mpr
    (by linarith : 7 * √2 < 1 * 10)]

/-- Concrete witness `3 / 8 ∈ (yaoHwangLower, yaoHwangUpper)`. -/
theorem three_eighths_mem_Ioo_yaoHwang : (3 / 8 : ℝ) ∈ Set.Ioo yaoHwangLower yaoHwangUpper :=
  ⟨lt_trans three_tenths_mem_Ioo_yaoHwang.1 (by norm_num),
    by rw [yaoHwangUpper_def]; linarith [sqrt_bounds.2.2]⟩

/-- At `p_a = 3 / 10` and `p_b = 3 / 8` (both strictly inside the Yao–Hwang interval), the
alternating ordering reduces expected tests of `gpta` over the monotone ordering by `21 / 640`. -/
theorem expectedTests_gptaFin_four_three_tenths_three_eighths :
    (gptaFin ![(3 / 10 : ℝ), 3 / 10, 3 / 8, 3 / 8]).expectedTests
        ![(3 / 10 : ℝ), 3 / 10, 3 / 8, 3 / 8] -
      (gpta (Equiv.swap (1 : Fin 4) 2) ![(3 / 10 : ℝ), 3 / 10, 3 / 8, 3 / 8]).expectedTests
        ![(3 / 10 : ℝ), 3 / 10, 3 / 8, 3 / 8] = 21 / 640 := by
  rw [expectedTests_gptaFin_four_sub_swap (by norm_num : (3 / 10 : ℝ) < 3 / 8)]; norm_num
end PaperLib.InformationTheory
